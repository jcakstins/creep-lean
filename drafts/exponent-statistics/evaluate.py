"""Evaluates criteria P19 to P23 of plan.md and writes results.json.

python3 evaluate.py           all groups and variants (about twenty minutes on four processors)
python3 evaluate.py --quick   few random draws, to test the program
"""

import json
import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
from pathlib import Path

import heatstats as hs
import numpy as np
from groups import ferritic, rates, usable
from model import GAS, Group, degree, exact, fit, free
from scipy.stats import chi2

HERE = Path(__file__).parent
QUICK = "--quick" in sys.argv
DRAWS = 200 if QUICK else 5000
SAMPLES = 10 if QUICK else 200
PLANNED = ("as planned", "lives from 100 h", "one degree more", "from 12 tests")
LATER = ("with at least 0.1 % V",)  # added after the data were seen
LABELS = ("strength", "exponent at equal stress", "exponent at equal life")
NAMES = (
    "2.25Cr, life",
    "9Cr, life",
    "12Cr, life",
    "304 at 593 °C, rate",
    "2.25Cr-1Mo, rate",
    "modified 9Cr-1Mo, rate",
)


def data(name, variant):
    """Group, parameters and number of the composition."""
    fewest = 12 if variant == "from 12 tests" else None
    if variant in LATER:
        group, params, cluster = ferritic()[name]
        return subset(group, params, cluster, params["V"] >= 0.1)
    if "life" in name:
        kept = ferritic(100.0 if variant == "lives from 100 h" else 0.0, fewest or 8)
        return kept[name]
    return rates(fewest or 4)[name]


def subset(group, params, cluster, keep):
    """The same group with some of its heats."""
    of = keep[group.heat]
    small = Group(
        group.names[group.heat][of], group.stress[of], group.kelvin[of], group.y[of], group.degree
    )
    small.grade = group.grade[keep]
    return (
        small,
        usable({h: {k: v[h] for k, v in params.items()} for h in small.names}, small.names),
        cluster[keep],
    )


def models(group):
    """Fits with each choice of heat constants, independent and correlated.

    The likelihood has several maxima. Every fit begins at least squares and at each fit with one
    heat constant fewer, and the largest likelihood is kept.
    """
    every = "kmd" if group.single else "kmqd"
    out = {}
    for joint in (False, True):
        for size in range(1, len(every) + 1):
            for e in map("".join, combinations(every, size)):
                if joint and size == 1:
                    continue
                less = [e.replace(x, "") for x in e] if size > 1 else []
                less = [out.get(x + ", correlated", out[x]) if joint else out[x] for x in less]
                less += [out[e]] if joint else []
                tries = [fit(group, e, joint=joint, origin=o) for o in [None, *less]]
                best = min(tries, key=lambda f: f.minus2ll)
                out[e + ", correlated" if joint else e] = best
    return out


def repeated(group):
    """Scatter of ln life or ln rate between tests of one heat at one stress and temperature."""
    same = {}
    for key in zip(group.heat, group.stress, group.kelvin, group.y, strict=True):
        same.setdefault(key[:3], []).append(key[3])
    sets = [np.array(v) for v in same.values() if len(v) > 1]
    free_ = sum(len(v) - 1 for v in sets)
    return free_, float(
        np.sqrt(sum(((v - v.mean()) ** 2).sum() for v in sets) / free_)
    ) if sets else None


def exponents(result):
    """Exponent at each test, and how much of its variance other quantities determine.

    The logarithm of the exponent is regressed on a cubic polynomial of the life (or rate) of the
    model and temperature, and on one of stress and temperature, in both cases without the heat.
    """
    g, b = result.group, result.b[result.group.heat]
    u = (1 + b[:, 3]) * (g.x - b[:, 1])
    whole = -(g.basis(u, 1) @ result.beta) * (1 + b[:, 3])
    y = g.parts(result.beta, result.b)[0]
    target = np.log(np.maximum(whole, 0.2))

    def share(v):
        v = (v - v.mean()) / v.std()
        w = g.z / (g.z.std() or 1)
        terms = [v**i * w**j for i in range(4) for j in range(4 - i) if not (g.single and j)]
        full = np.array(terms).T
        rest = target - full @ np.linalg.lstsq(full, target, rcond=None)[0]
        return float(1 - rest.var() / target.var())

    return {
        "not positive": int((whole <= 0).sum()),
        "lowest": float(np.quantile(whole, 0.05)),
        "median": float(np.median(whole)),
        "highest": float(np.quantile(whole, 0.95)),
        "from life and temperature": share(y),
        "from stress and temperature": share(g.x),
    }


def curves(result):
    """Exponent and life of each heat at the most frequent temperature, within its own tests."""
    g = result.group
    values, count = np.unique(g.kelvin.round(), return_counts=True)
    kelvin = values[count.argmax()]
    z = (1 / kelvin - 1 / g.t0) / GAS
    out = []
    for h, r in enumerate(g.rows):
        x = g.x[r][np.abs(g.kelvin[r] - kelvin) < 1]
        if len(x) < 3 or np.ptp(x) < 0.1:
            continue
        k, m, q, d = result.b[h]
        grid = np.linspace(x.min(), x.max(), 9)
        u = (1 + d) * (grid - m)
        terms = [(i, j, c) for (i, j), c in zip(g.powers, result.beta, strict=True)]
        y = sum(c * u**i * z**j for i, j, c in terms) + k + q * z
        n = -(1 + d) * sum(c * i * u ** (i - 1) * z**j for i, j, c in terms if i)
        out.append(
            [[float(f"{v:.4g}") for v in row] for row in (np.exp(grid + g.x0), n, np.exp(y))]
        )
    return {"celsius": float(kelvin - 273.15), "heats": out}


def series(group):
    """Spread of ln strength between heats at two lives (or rates) that the same heats reach.

    Only series of one heat at one temperature that contain both lives are used, with linear
    interpolation between neighbouring tests. The mean of each temperature is subtracted.
    """
    short, long = (np.log(1e1), np.log(1e3)) if group.single else (np.log(300.0), np.log(1e4))
    found = {}
    for r in group.rows:
        for kelvin in np.unique(group.kelvin[r].round()):
            s = r[np.abs(group.kelvin[r] - kelvin) < 1]
            s = s[np.argsort(group.y[s])]
            if len(s) >= 3 and group.y[s[0]] <= short and group.y[s[-1]] >= long:
                pair = np.interp([short, long], group.y[s], group.x[s])
                found.setdefault(kelvin, []).append(pair)
    found = [np.array(v) for v in found.values() if len(v) >= 4]
    if not found:
        return None
    rest = np.concatenate([v - v.mean(0) for v in found])
    free = len(rest) - len(found)
    return {"series": len(rest), "spread": [float(x) for x in np.sqrt((rest**2).sum(0) / free)]}


def strength_spread(result):
    """Standard deviation between heats of ln strength at short, mean and long life."""
    g = result.group
    i, j = result.effects.index("m"), result.effects.index("d")
    cov = result.low @ result.low.T
    out = {}
    for label, part in (("short", 0.95), ("middle", 0.5), ("long", 0.05)):
        u = np.quantile(g.x - result.b[g.heat, 1], part)
        value = (
            np.exp(g.basis(np.array([u]))[0, : len(result.beta)] @ result.beta)
            if g.single
            else None
        )
        out[label] = {
            "reduced stress": float(np.exp(u)),
            "spread": float(np.sqrt(cov[i, i] - 2 * u * cov[i, j] + u**2 * cov[j, j])),
            "life": float(value) if value else None,
        }
    return out


def effects(group, fits, params, cluster, rng):
    """P21 and P22 for strength and exponents."""
    q = "" if group.single else "q"
    wanted = {
        "strength": ("m" + q + "d, correlated", "m"),
        "exponent at equal stress": ("k" + q + "d, correlated", "d"),
        "exponent at equal life": ("m" + q + "d, correlated", "d"),
        "strength, both factors": ("km" + q + "d", "m"),
        "exponent, both factors": ("km" + q + "d", "d"),
    }
    out, names = {}, list(params)
    for label, (model, effect) in wanted.items():
        value, error = free(fits[model], effect)
        spread = hs.spread_of(value, error)
        v, e, cols = hs.collapse(value, error, spread, params, cluster)
        t, slope, limit, p, power = hs.permutation(v, e, cols, rng, DRAWS)
        table = {}
        for i in np.argsort(-np.abs(t)):
            gain = 1 - np.sqrt(1 - hs.left_out(v, e, cols, int(i))[0])
            table[names[i]] = {
                "t": float(t[i]),
                "slope": float(slope[i]),
                "p": float(p[i]),
                "smaller error": float(gain),
                "established": bool(p[i] < 0.05 and gain >= 0.05),
            }
        best = {k: hs.left_out(v, e, cols, k) for k in ("linear", "nonlinear")}
        kinds = None
        if group.grade is not None:
            first = [np.flatnonzero(cluster == c)[0] for c in np.unique(cluster)]
            kinds = group.grade[first]
        out[label] = {
            "spread": spread,
            "limit": limit,
            "detectable": float(power),
            "parameters": table,
            "predicted": {k: b[0] for k, b in best.items()},
            "most": best["linear"][1],
            "grades": hs.between_grades(v, e, cols, kinds)
            if kinds is not None and len(set(kinds)) > 2
            else None,
            "values": [
                [float(x) for x in row] for row in zip(v, e, best["linear"][2], strict=True)
            ],
        }
    return out


def breakdown(result, params, cluster, rng):
    """Logistic regression: does the life of a heat fall below the common curve at low stress?"""
    g = result.group
    design, resp, jac = result.state
    rest = resp - design @ result.beta - (jac * result.b[g.heat]).sum(1)
    u = (1 + result.b[g.heat, 3]) * (g.x - result.b[g.heat, 1])
    outcome = np.zeros(len(g.names))
    for h, r in enumerate(g.rows):
        terms = [np.ones(len(r)), u[r]] + ([] if np.ptp(g.z[r]) == 0 else [g.z[r]])
        base = np.array(terms).T
        bend = u[r] ** 2 - base @ np.linalg.lstsq(base, u[r] ** 2, rcond=None)[0]
        size = (bend @ bend) ** 0.5
        outcome[h] = bend @ rest[r] / size / result.sigma < -1 if size > 1e-9 else 0
    ones = np.ones(len(g.names))
    keep = np.array([np.flatnonzero(cluster == c)[0] for c in np.unique(cluster)])
    cols = np.array(list(params.values())).T[keep]
    cols = (cols - cols.mean(0)) / cols.std(0)
    yes = np.array([outcome[cluster == c].max() for c in np.unique(cluster)])
    if not 2 <= yes.sum() <= len(yes) - 2:
        return {"heats": int(ones.sum()), "yes": int(yes.sum())}
    score, p, area = hs.classification(yes, cols, rng, DRAWS)
    i = int(np.argmax(np.abs(score)))
    return {
        "compositions": len(yes),
        "yes": int(yes.sum()),
        "largest": [list(params)[i], float(score[i]), float(p[i])],
        "area": area,
    }


def one(task):
    """All results of one group and variant."""
    name, variant = task
    rng = np.random.default_rng(20270101)
    group, params, cluster = data(name, variant)
    degree(group)
    if variant == "one degree more":
        group.degree += 1
    q = "" if group.single else "q"
    fits = models(group)
    null, full = fits["km" + q], fits["km" + q + "d"]
    cnull, cfull = fits["km" + q + ", correlated"], fits["km" + q + "d, correlated"]
    life = fits["m" + q + "d, correlated"]
    settled = {k: f for k, f in fits.items() if f.converged and "m" in k and "d" in k.split(",")[0]}
    chosen = min(settled, key=lambda k: settled[k].aicc)
    ratio = cnull.minus2ll - cfull.minus2ll
    extra = len(cfull.theta) - len(cnull.theta)
    out = {
        "heats": len(group.names),
        "compositions": len(set(cluster)),
        "tests": len(group.y),
        "degree": group.degree,
        "celsius": [float(group.kelvin.min() - 273.15), float(group.kelvin.max() - 273.15)],
        "stress": [float(group.stress.min()), float(group.stress.max())],
        "mean stress": float(np.exp(group.x0)),
        "mean celsius": float(group.t0 - 273.15),
        "repeated": repeated(group),
        "aicc": {k: float(f.aicc) for k, f in fits.items()},
        "sd": {k: {a: float(b) for a, b in f.sd.items()} for k, f in fits.items()},
        "scatter": {k: float(f.sigma) for k, f in fits.items()},
        "minus2ll": {k: float(f.minus2ll) for k, f in fits.items()},
        "exact": {
            k: exact(fits[k], rng) for k in ("km" + q + ", correlated", "km" + q + "d, correlated")
        },
        "converged": {k: bool(f.converged) for k, f in fits.items()},
        "model of the exponents": chosen,
        "exponents": exponents(settled[chosen]),
        "series": series(group),
        "spread of strength": strength_spread(life),
        "curves": curves(settled[chosen]) if variant == PLANNED[0] else None,
        "correlated": {
            "ratio": float(ratio),
            "p": float(chi2.sf(ratio, extra)),
            "constants": extra,
        },
    }
    if variant == "as planned":
        for key, a, b in (
            ("P20", null, full),
            ("no d at equal life", fits["m" + q], fits["m" + q + "d"]),
            ("no d at equal stress", fits["k" + q], fits["k" + q + "d"]),
        ):
            out[key] = dict(
                zip(("ratio", "limit", "p"), hs.bootstrap(a, b, rng, SAMPLES), strict=True)
            )
        out["range of d"] = [float(x) for x in hs.interval(full, "d")]
    if len(params) >= 2:
        out["effects"] = effects(group, fits, params, cluster, rng)
        out["parameters"] = {
            k: [float(v.min()), float(v.mean()), float(v.max()), float(v.std())]
            for k, v in params.items()
        }
        out["breakdown"] = breakdown(life, params, cluster, rng)
        table = np.corrcoef(np.array(list(params.values())))
        out["related"] = {
            a: {
                b: float(table[i, j])
                for j, b in enumerate(params)
                if i != j and abs(table[i, j]) > 0.7
            }
            for i, a in enumerate(params)
        }
        confirm(out, group, fits, params, q)
    return name, variant, out


def confirm(out, group, fits, params, q):
    """Enters each established parameter into the regression of the tests itself."""
    for label, effect, base in (
        ("strength", "m", "m" + q + "d"),
        ("exponent at equal stress", "d", "k" + q + "d"),
        ("exponent at equal life", "d", "m" + q + "d"),
    ):
        plain = fits[base + ", correlated"]
        for key, row in out["effects"][label]["parameters"].items():
            if not row["established"]:
                continue
            c = (params[key] - params[key].mean()) / params[key].std()
            tries = [
                fit(group, base, extra=[(effect, c)], joint=True, origin=o) for o in (None, plain)
            ]
            with_it = min(tries, key=lambda f: f.minus2ll)
            row["one step"] = {
                "slope": float(with_it.gamma[0]),
                "error": float(np.sqrt(with_it.covariance[-1, -1])),
                "ratio": float(plain.minus2ll - with_it.minus2ll),
            }


def independent(out):
    """P23: effects on the life that hold in all planned variants, in the data on the creep rate."""
    found = {}
    for group in ("2.25Cr, life", "9Cr, life"):
        other = "2.25Cr-1Mo, rate" if group[0] == "2" else "modified 9Cr-1Mo, rate"
        for label in LABELS:
            sets = [out[group][v]["effects"][label]["parameters"] for v in PLANNED]
            for key in sets[0]:
                if not all(key in s and s[key]["established"] for s in sets):
                    continue
                known = (
                    out[other][PLANNED[0]].get("effects", {}).get(label, {}).get("parameters", {})
                )
                name = {"Mo + W/2": "Mo"}.get(key, key)  # no W in the other data
                found.setdefault(group, {}).setdefault(label, {})[key] = {
                    "t of the life": sets[0][key]["t"],
                    "t of the rate": known[name]["t"] if name in known else None,
                }
    return found


def correlations():
    """Correlation coefficients between parameters of the 9Cr heats that vary together."""
    groups = {v: data("9Cr, life", v)[1] for v in (PLANNED[0], *LATER)}
    wanted = {
        PLANNED[0]: list(combinations(("V", "N", "Nb", "normalising temperature"), 2)),
        LATER[0]: [("W", "Si"), ("W", "Mo")],
    }
    out = {}
    for variant, pairs in wanted.items():
        params = groups[variant]
        for a, b in pairs:
            r = np.corrcoef(params[a], params[b])[0, 1]
            out.setdefault(variant, {})[f"{a}, {b}"] = float(r)
    return out


def main():
    """Runs all groups and variants in parallel."""
    tasks = list(product(NAMES, PLANNED)) + list(product(("9Cr, life", "12Cr, life"), LATER))
    out = {n: {} for n in NAMES}
    with ProcessPoolExecutor(4) as pool:
        for name, variant, result in pool.map(one, tasks):
            out[name][variant] = result
            print(name, variant, result["heats"], "heats", flush=True)
    out["other data"] = independent(out)
    out["correlations"] = correlations()
    text = json.dumps(out, indent=1, ensure_ascii=False)
    (HERE / "results.json").write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
