"""Evaluates criteria P19 to P23 of plan.md and the exact test, and writes results.json.

python3 evaluate.py             all parts, in two processes, some hours
python3 evaluate.py limits      one or more parts: fits, limits, exact, checks, values
python3 evaluate.py limits "9Cr, life"    the same for one or more groups
python3 evaluate.py --quick     few random draws, to test the program

fits     regression of each group and variant, effects of the parameters, prediction
limits   likelihood ratios of a free exponent (P20 and two others), their simulated limits and power
exact    exact test of one strength (Theorem 24 of StatisticalInference.lean) and its power
checks   how often the permutation tests declare an effect if the values depend on the grade only
values   Type 304 with the other possible values of three tests that could not be decided

results.json contains one entry for each group and variant. A part replaces its own results there.
Every task has a fixed seed and one thread, so that a second run gives the same file.
"""

import json
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path

import heatstats as hs
import numpy as np
from groups import ferritic, rates
from model import GAS, POWERS, degree, exact, fit, free

HERE = Path(__file__).parent
QUICK = "--quick" in sys.argv
DRAWS = 200 if QUICK else 5000  # permutations
SAMPLES = 9 if QUICK else 499  # simulated likelihood ratios
SCATTER = 99 if QUICK else 999  # simulated data of the exact test
REPEATS = 20 if QUICK else 400  # simulated groups of the checks and of the power
REFITS = 9 if QUICK else 199  # the same for the power of the likelihood ratios
SPREADS = (0.0, 0.15, 0.3, 0.5)  # standard deviation between heats of the exponent, for the power
SEED = 20270101
PLANNED = ("as planned", "lives from 100 h", "one degree more", "from 12 tests")
LABELS = ("strength", "exponent at equal stress", "exponent at equal life")
NAMES = (
    "2.25Cr, life",
    "9Cr, life",
    "12Cr, life",
    "304 at 593 °C, rate",
    "2.25Cr-1Mo, rate",
    "modified 9Cr-1Mo, rate",
)
# a parameter is examined if at least this part of its standard deviation lies within the grades
WITHIN = 0.5
WIDER = 0.25  # the same, for comparison
LEVEL = 0.05  # of the permutation tests
FAMILIES = 15  # five groups with effects, three quantities
GAIN = 0.05  # smallest decrease of the error of prediction
STRONGEST = 10.0  # largest ratio of the strengths of two heats in the exact test
NARROWER = 5.0  # the same, for comparison
FINE = 0.005  # finer step of the grid of ln strength, for comparison
FULL = [(i, j) for i in range(5) for j in range(3)]  # richest curve of the exact test
FACTORS = {  # has each unit a strength of its own, and a factor on time?
    "factor on time": (False, True),
    "factor on strength": (True, False),
    "both factors": (True, True),
}
TESTS = {  # heat constants without the free exponent. Only P20 was planned
    "P20": "km",
    "equal exponents at equal life": "m",
    "equal exponents at equal stress": "k",
}


def variants(name):
    """Variants of a group. The selection by life does not apply to creep rates."""
    return [v for v in PLANNED if "life" in name or v != "lives from 100 h"]


def data(name, variant):
    """Group, parameters and number of the composition."""
    fewest = 12 if variant == "from 12 tests" else None
    if "life" in name:
        kept = ferritic(100.0 if variant == "lives from 100 h" else 0.0, fewest or 8)
        return kept[name]
    return rates(fewest or 4, variant == "other values")[name]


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


def set_degree(group, variant):
    """Sets the degree of the common curve."""
    degree(group)
    if variant == "one degree more":
        group.degree += 1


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
    falling = g.basis(u, 2) @ result.beta > 0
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
        "decreasing": [int(falling.sum()), len(set(g.heat[falling]))],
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


def stresses(result):
    """Relative difference of the exponent divided by d, at equal stress, for each test.

    For a small d it is 1 + ln(σ/σ₀) n'/n, with the common exponent n and its slope n' (Theorem 4).
    """
    g = result.group
    n, slope = (g.basis(g.x, i) @ result.beta for i in (1, 2))
    factor = 1 + g.x * slope / n
    return [float(x) for x in np.quantile(factor, (0.05, 0.5, 0.95))] + [float((factor < 0).mean())]


def wanted(q):
    """Models and constants from which the strength and the exponents of the heats are taken."""
    return {
        "strength": ("m" + q + "d, correlated", "m"),
        "exponent at equal stress": ("k" + q + "d, correlated", "d"),
        "exponent at equal life": ("m" + q + "d, correlated", "d"),
    }


def effects(group, fits, params, cluster, rng):
    """P21 and P22 for strength and exponents."""
    out, names = {}, list(params)
    first = [np.flatnonzero(cluster == c)[0] for c in np.unique(cluster)]
    grade = np.zeros(len(first), int)
    if group.grade is not None:
        grade = np.unique(group.grade[first], return_inverse=True)[1]
    for label, (model, effect) in wanted("" if group.single else "q").items():
        value, error = free(fits[model], effect)
        spread = hs.spread_of(value, error)
        v, e, cols = hs.collapse(value, error, spread, params, cluster)
        t, slope, limit, p, _ = hs.permutation(v, e, cols, rng, DRAWS)
        best = {k: hs.left_out(v, e, cols, k) for k in ("linear", "nonlinear")}
        out[label] = {
            "spread": spread,
            "limit": limit,
            "parameters": {
                names[i]: {"t": float(t[i]), "slope": float(slope[i]), "p": float(p[i])}
                for i in np.argsort(-np.abs(t))
            },
            "within": within(v, e, cols, grade, names, rng),
            "predicted": {k: b[0] for k, b in best.items()},
            "most": best["linear"][1],
            "grades": hs.between_grades(v, e, cols, grade) if len(set(grade)) > 2 else None,
            "values": [
                [float(x) for x in row] for row in zip(v, e, best["linear"][2], strict=True)
            ],
        }
    return out


def within(value, error, cols, grade, names, rng):
    """Effects within the grades (Theorem 22), for one standard deviation within the grades."""
    part = (hs.centre(np.ones(len(grade)), grade) @ cols).std(0)
    out = {"grades": len(set(grade)), "spread": hs.spread_of(value, error, grade)}
    out["compositions"] = sum(int((grade == g).sum()) for g in set(grade) if (grade == g).sum() > 1)
    for least in (WITHIN, WIDER):
        kept = np.flatnonzero(part >= least)
        own = cols[:, kept] / part[kept]
        t, slope, limit, p, power = hs.permutation(value, error, own, rng, DRAWS, grade)
        gain = [hs.gain(value, error, c, grade) for c in own.T]
        found = {
            names[k]: {
                "t": float(t[i]),
                "slope": float(slope[i]),
                "p": float(p[i]),
                "smaller error": gain[i],
                "met": bool(p[i] <= LEVEL and gain[i] >= GAIN),
                "established": bool(p[i] <= LEVEL / FAMILIES and gain[i] >= GAIN),
            }
            for i, k in enumerate(kept)
        }
        if least == WITHIN:
            out |= {"limit": limit, "detectable": float(power), "parameters": found}
            out["part"] = {n: float(x) for n, x in zip(names, part, strict=True)}
        else:
            out["wider"] = {k: x["p"] for k, x in found.items()}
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


def one(name, variant):
    """All results of one group and variant."""
    rng = np.random.default_rng(SEED)
    group, params, cluster = data(name, variant)
    set_degree(group, variant)
    q = "" if group.single else "q"
    fits = models(group)
    life, stress = (fits[x + q + "d, correlated"] for x in "mk")
    settled = {k: f for k, f in fits.items() if f.converged and "m" in k and "d" in k.split(",")[0]}
    chosen = min(settled, key=lambda k: settled[k].aicc)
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
        "at other stresses": stresses(stress),
        "series": series(group),
        "spread of strength": strength_spread(life),
        "curves": curves(settled[chosen]) if variant == PLANNED[0] else None,
    }
    if len(params) >= 2:
        out["effects"] = effects(group, fits, params, cluster, rng)
        strong, steep = (np.array(out["effects"][x]["values"])[:, 0] for x in LABELS[:2])
        out["largest ratio of strengths"] = float(np.exp(np.ptp(strong)))
        out["strength and exponent at equal stress"] = float(np.corrcoef(strong, steep)[0, 1])
        out["parameters"] = {}  # range and mean of the heats, standard deviation of compositions
        for k, v in params.items():
            means = np.array([v[cluster == c].mean() for c in np.unique(cluster)])
            numbers = (v.min(), v.mean(), v.max(), means.std())
            out["parameters"][k] = [float(x) for x in numbers]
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
    return out


def confirm(out, group, fits, params, q):
    """Enters each parameter that meets the criteria into the regression of the tests itself.

    Each grade but one has a constant beside the parameter.
    """
    kinds = [] if group.grade is None else np.unique(group.grade)[1:]
    for label, (model, effect) in wanted(q).items():
        base = model.split(",")[0]
        found = out["effects"][label]["within"]
        chosen = [k for k, row in found["parameters"].items() if row["met"]]
        between = [(effect, (group.grade == k) * 1.0) for k in kinds]
        for key in chosen:
            sd = out["parameters"][key][3] * found["part"][key]
            extra = [*between, (effect, (params[key] - params[key].mean()) / sd)]
            less, more = (
                min(
                    (fit(group, base, extra=x, joint=True, origin=o) for o in (None, fits[model])),
                    key=lambda f: f.minus2ll,
                )
                for x in (between, extra)
            )
            found["parameters"][key]["one step"] = {
                "slope": float(more.gamma[-1]),
                "error": float(np.sqrt(more.covariance[-1, -1])),
                "ratio": float(less.minus2ll - more.minus2ll),
            }


def simulated(name, variant, key):
    """Likelihood ratio of a free exponent, its simulated limit, and the power if not rejected.

    The heat constants are correlated. The ratio with independent ones is given for comparison.
    """
    rng = np.random.default_rng([SEED, list(TESTS).index(key)])
    group = data(name, variant)[0]
    set_degree(group, variant)
    base, fits = TESTS[key] + ("" if group.single else "q"), models(group)
    null = fits[base + ", correlated" if len(base) > 1 else base]
    full = fits[base + "d, correlated"]
    found = hs.bootstrap(null, full, rng, SAMPLES)
    out = dict(zip(("ratio", "limit", "p"), map(float, found), strict=True))
    out["independent"] = float(fits[base].minus2ll - fits[base + "d"].minus2ll)
    out["sd"] = float(full.sd["d"])
    if out["p"] > 0.01:
        out["power"] = {}
        for spread in SPREADS:
            sets = (hs.draw(null, rng, spread, full.sigma) for _ in range(REFITS))
            over = [hs.ratio(null, full, *s) > out["limit"] for s in sets]
            out["power"][f"{spread:.2f}"] = float(np.mean(over))
    return {key: out}


def strict(name, variant):
    """Exact test of one strength: see exact_tests."""
    return {"one strength": exact_tests(name, variant)}


def exact_tests(name, variant):
    """Exact tests of one factor on time, one factor on strength, and both (Theorem 24).

    heat: one strength for each heat at all temperatures, and its own activation energy.
    heat and temperature: each heat has its own strength at each temperature, and the curve depends
    on the temperature in any way. The number of terms of the curve is that of the plan. Other forms
    are evaluated with the planned data, and so are the three temperatures with most tests, a finer
    grid, a smaller limit of the strength ratio, and the power.
    """
    rng = np.random.default_rng(SEED)
    group = data(name, variant)[0]
    degree(group)
    kelvin, heat = group.kelvin.round(), group.heat
    data_ = (group.y, group.x, (1 / group.kelvin - (1 / group.kelvin).mean()) * 1e4)
    noise = rng.standard_normal((SCATTER, len(group.y)))
    scatter = {
        "normal": noise,
        "t": rng.standard_t(4, noise.shape),
        "larger at low stress": noise * 2 ** (1 - np.argsort(np.argsort(group.x)) / len(group.x)),
    }
    high = max(i for i, _ in POWERS[group.degree])
    line = [[(i, 0) for i in range(n + 1)] for n in (high - 1, high, high + 1)]
    wide = {"planned": POWERS[group.degree], "fewer terms": POWERS[3], "more terms": FULL}
    narrow = dict(zip(("fewer terms", "planned", "more terms"), line, strict=True))
    out = {"degree": group.degree, "highest power": high}
    fits = models(group) if variant == PLANNED[0] else {}
    checks = {"finer grid": {"step": FINE}, "ratio up to 5": {"bound": np.log(NARROWER)}}
    both = np.unique(heat * 10000.0 + kelvin, return_inverse=True)[1]
    kinds = {"heat and temperature": (both, kelvin, narrow)}
    if not group.single:
        kinds["heat"] = (heat, 0 * heat, wide)
    for kind, (unit, family, forms) in kinds.items():
        energy = [(0, 1)] * (kind == "heat")
        for form, curve in forms.items():
            if variant != PLANNED[0] and form != "planned":
                continue
            sets = {form: np.full(len(heat), True)}
            if kind != "heat" and form == "planned" and "life" in name:
                values, count = np.unique(kelvin, return_counts=True)
                chosen = values[np.argsort(-count)[:3]] if variant == PLANNED[0] else []
                sets |= {f"{c - 273.15:.0f} °C": kelvin == c for c in sorted(chosen)}
            for place, keep in sets.items():
                found = out.setdefault(kind, {}).setdefault(place, {})
                part = [v[keep] for v in data_]
                number = np.unique(unit[keep], return_inverse=True)[1]
                drawn = {k: e[:, keep] for k, e in scatter.items()}
                for factor, (strength, time) in FACTORS.items():
                    terms = (curve, [(0, 0)] * time + energy)
                    test = partial(hs.pairs, part, number, family[keep], terms, strength)
                    found[factor] = test(drawn, np.log(STRONGEST))
                    if variant != PLANNED[0] or place != "planned":
                        continue
                    levels = {"power": found[factor]["scatter"]}
                    levels["power, scatter of the regression"] = largest(fits).sigma
                    for key, level in levels.items():
                        sets_ = alternatives(group, fits, (strength, time), level)
                        found[factor][key] = test(drawn, np.log(STRONGEST), other=sets_)["power"]
                    if not strength:
                        continue
                    for check, change in checks.items():
                        again = test(drawn, **{"bound": np.log(STRONGEST), **change})
                        out[kind].setdefault(check, {})[factor] = again
    return out


def largest(fits):
    """Fit with all constants of the heats, correlated."""
    return fits["kmqd, correlated" if "kmqd, correlated" in fits else "kmd, correlated"]


def alternatives(group, fits, factors, scatter):
    """Simulated values for the power of the exact test, for each spread of the exponents.

    The constants of the heats and the common curve are those of the regression with the description
    under test. factors: whether it has a factor on strength and one on time. The scatter is that
    about separate curves, as in the test, or the larger one about the common curve.
    """
    rng, (strength, time) = np.random.default_rng([SEED, 1]), factors
    base = "k" * time + "m" * strength + "q" * (not group.single)
    null = fits[base + ", correlated" if len(base) > 1 else base]
    return {
        f"{s:.2f}": np.array([hs.draw(null, rng, s, scatter)[0] for _ in range(REPEATS)])
        for s in SPREADS
    }


def false(name, _):
    """How often the two permutation tests declare an effect if the values depend on the grade only.

    part: part of the variance of the values that lies between the grades.
    """
    rng = np.random.default_rng(SEED)
    group, params, cluster = data(name, PLANNED[0])
    first = [np.flatnonzero(cluster == c)[0] for c in np.unique(cluster)]
    grade = np.unique(group.grade[first], return_inverse=True)[1]
    zero = np.zeros(len(group.names))
    _, error, cols = hs.collapse(zero, zero + 0.1, 0.0, params, cluster)
    part = (hs.centre(np.ones(len(grade)), grade) @ cols).std(0)
    out = {}
    for between in (0.0, 0.3, 0.5, 0.7):
        count = np.zeros(2)
        for _ in range(REPEATS):
            value = between**0.5 * rng.standard_normal(grade.max() + 1)[grade]
            value = value + (1 - between) ** 0.5 * rng.standard_normal(len(grade))
            tests = ((cols, None), (cols[:, part >= WITHIN], grade))
            p = [hs.permutation(value, error, c, rng, 499, g)[3].min() for c, g in tests]
            count += np.array(p) <= LEVEL
        out[f"{between:.1f}"] = [float(x) for x in count / REPEATS]
    return {"false declarations": out}


def undecided(name, _):
    """Likelihood ratios and associations with the other possible values of the undecided tests."""
    rng = np.random.default_rng(SEED)
    group, params, cluster = data(name, "other values")
    degree(group)
    fits = models(group)
    out = {"tests": len(group.y)}
    for key, base in TESTS.items():
        null = fits[base + ", correlated" if len(base) > 1 else base]
        out[key] = float(null.minus2ll - fits[base + "d, correlated"].minus2ll)
    found = effects(group, fits, params, cluster, rng)
    out["p"] = {x: {k: v["p"] for k, v in found[x]["within"]["parameters"].items()} for x in LABELS}
    return {"other values": out}


def independent(out):
    """P23: effects on the life that hold in all variants, in the data on the creep rate."""
    found = {}
    for group in ("2.25Cr, life", "9Cr, life"):
        other = "2.25Cr-1Mo, rate" if group[0] == "2" else "modified 9Cr-1Mo, rate"
        for label in LABELS:
            sets = [out[group][v]["effects"][label]["within"]["parameters"] for v in PLANNED]
            for key in sets[0]:
                if not all(s.get(key, {}).get("met") for s in sets):
                    continue
                known = out[other][PLANNED[0]].get("effects", {}).get(label, {})
                rate = known.get("parameters", {}).get(key)
                found[f"{group}, {label}, {key}"] = [sets[0][key]["t"], rate and rate["t"]]
    return found


def correlations():
    """Correlation coefficients between parameters that vary together."""
    wanted_ = {
        "9Cr, life": combinations(("V", "N", "Nb", "normalising temperature"), 2),
        "304 at 593 °C, rate": [("Nb", "tensile strength")],
    }
    out = {}
    for name, pairs in wanted_.items():
        params = data(name, PLANNED[0])[1]
        out[name] = {f"{a}, {b}": float(np.corrcoef(params[a], params[b])[0, 1]) for a, b in pairs}
    return out


def example():
    """Numbers of two illustrations in record.md, without any data.

    Two heats creep with the rate (stress/S)^12 + 10^-3 (stress/100 MPa)^2. S is constant. And: the
    decrease of the rupture stress for each decade of life with a constant exponent.
    """
    out = {"strengths": [150.0, 200.0], "high power": 12, "low power": 2, "rates": [1.0, 1e-3]}
    out["stress ratio"], out["exponents"] = [], []
    for rate in out["rates"]:
        stress, exponent = [], []
        for s in out["strengths"]:
            low, high = 1.0, 1000.0
            for _ in range(100):
                x = (low * high) ** 0.5
                parts = np.array([(x / s) ** 12, 1e-3 * (x / 100) ** 2])
                low, high = (x, high) if parts.sum() < rate else (low, x)
            stress.append(x)
            exponent.append(float(parts @ [12, 2] / parts.sum()))
        out["stress ratio"].append(stress[1] / stress[0])
        out["exponents"].append(exponent)
    out["constant exponents"] = [5, 10]
    out["decrease for each decade"] = [1 - 10 ** (-1 / n) for n in out["constant exponents"]]
    return out


SETTINGS = {  # of the evaluation, for the text
    "permutations": DRAWS,
    "simulated ratios": SAMPLES,
    "rank of the limit": max((SAMPLES + 1) // 100, 1),
    "simulated scatter": SCATTER,
    "simulated groups": REPEATS,
    "part within the grades": WITHIN,
    "wider part": WIDER,
    "level": LEVEL,
    "families": FAMILIES,
    "gain": GAIN,
    "largest ratio of strengths": STRONGEST,
    "smaller ratio of strengths": NARROWER,
    "step of the grid": hs.STEP,
    "finer step of the grid": FINE,
    "simulated groups, likelihood": REFITS,
    "spreads of the exponent": SPREADS,
    "terms": {"fewer terms": POWERS[3], "planned": POWERS[4], "more terms": FULL},
}
PARTS = {
    "fits": (one, [(n, v) for n in NAMES for v in variants(n)]),
    "limits": (
        simulated,
        [(n, PLANNED[0], k) for n in NAMES for k in TESTS]
        # the only group in which the ratio of P20 depends on the degree of the curve
        + [("304 at 593 °C, rate", PLANNED[2], "P20")],
    ),
    "exact": (strict, [(n, v) for n in NAMES for v in variants(n) if v != PLANNED[2]]),
    "checks": (false, [(n, PLANNED[0]) for n in ("9Cr, life", "12Cr, life")]),
    "values": (undecided, [("304 at 593 °C, rate", PLANNED[0])]),
}


def main():
    """Runs the chosen parts in two processes and replaces their results."""
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[key] = "1"  # read by NumPy when a new process starts
    path = HERE / "results.json"
    chosen = [p for p in PARTS if p in sys.argv[1:]] or list(PARTS)
    names = [n for n in NAMES if n in sys.argv[1:]] or NAMES
    old = (
        json.loads(path.read_text(encoding="utf-8"))
        if names != NAMES or len(chosen) < len(PARTS)
        else {}
    )
    out = {n: {v: old.get(n, {}).get(v, {}) for v in variants(n)} for n in NAMES}
    failed = []
    with ProcessPoolExecutor(2, mp_context=get_context("spawn")) as pool:
        tasks = [(p, t) for p in chosen for t in PARTS[p][1] if t[0] in names]
        running = [(p, t, pool.submit(PARTS[p][0], *t)) for p, t in tasks]
        for part, (name, variant, *rest), task in running:
            if task.exception():
                failed.append((part, name, variant, *rest))
                print(*failed[-1], "failed:", repr(task.exception()), flush=True)
                continue
            out[name][variant] |= task.result()
            save(path, out)
            print(part, name, variant, *rest, flush=True)
    if failed:
        sys.exit(f"{len(failed)} tasks without a result")
    out |= {"other data": independent(out), "correlations": correlations()}
    out |= {"example": example(), "settings": SETTINGS}
    save(path, out)


def save(path, out):
    """Writes the results, also those of a run that is not complete yet."""
    text = json.dumps(out, indent=1, ensure_ascii=False)
    path.write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
