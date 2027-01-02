"""Evaluates criteria P19 to P23 of plan.md and the other tests, and writes results.json.

python3 evaluate.py                 all parts, some hours
python3 evaluate.py likelihood      one or more parts, see PARTS
python3 evaluate.py exact "9Cr, life"    the same for one or more groups
python3 evaluate.py --quick         few random draws, to test the program

fits          regression of each group and variant, effects of the parameters, prediction
descriptions  tests of one factor on time, one on strength and both, with free constants
likelihood    the planned test P20, a likelihood ratio, with its simulated limit
selection     the tests for simulated lives of which the long ones are missing
exact         exact test of one strength (oneStrengthExact) and its power
checks        how often the permutation tests declare an effect if only the grade has one
values        Type 304 with the other possible values of three tests that could not be decided

results.json contains one entry for each group and variant. A part replaces its own results there.
Every task has a fixed seed and one thread, so that a second run gives the same file.
"""

import json
import os
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path

import descriptions as ds
import heatstats as hs
import numpy as np
import selection
from common.constants import GAS, KELVIN
from groups import NOT_CONTENTS
from mixed import Likelihood
from model import POWERS, degree, fit, free

from study import GRADES, NAMES, PLANNED, QUICK, SEED, data, models, set_degree, variants

HERE = Path(__file__).parent
DRAWS = 200 if QUICK else 5000  # permutations
REPEATS = ds.REPEATS  # simulated groups of the checks
LABELS = ("strength", "exponent at equal stress", "exponent at equal life")
# a parameter is examined if at least this part of its standard deviation lies within the grades
WITHIN = 0.5
WIDER = 0.25  # the same, for comparison
LEVEL = 0.05  # of the permutation tests
FAMILIES = 15  # five groups with effects, three quantities
GAIN = 0.05  # smallest decrease of the error of prediction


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
    return {"celsius": float(kelvin - KELVIN), "heats": out}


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

    For a small d it is 1 + ln(σ/σ₀) n'/n, with the common exponent n and its slope n'
    (equalStressSlope).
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
    contents = [i for i, n in enumerate(names) if n not in NOT_CONTENTS]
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
            "composition alone": hs.left_out(v, e, cols[:, contents], "linear")[0],
            "most": best["linear"][1],
            "grades": hs.between_grades(v, e, cols, grade) if len(set(grade)) > 2 else None,
            "values": [
                [float(x) for x in row] for row in zip(v, e, best["linear"][2], strict=True)
            ],
        }
    return out


def within(value, error, cols, grade, names, rng):
    """Effects within the grades (withinGrades), for one standard deviation within the grades."""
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


def quadrature(group, fits, q):
    """-2 ln L of the models from which results are taken, without the linear approximation.

    For each model: the value at the constants of the linear fit, the largest likelihood near them,
    and the standard deviations of the constants there. Models without m and d are linear.
    """
    out = {}
    for effects_ in dict.fromkeys(("m", "m" + q, "m" + q + "d", "k" + q + "d")):
        joint = len(effects_) > 1
        key = effects_ + ", correlated" * joint
        found, model = fits[key], Likelihood(group, effects_, joint)
        point = model.point(found.beta, found.sigma, found.low @ found.low.T, effects_)
        best = model.best(group.y, [point], polish=True)
        model.rule(31)
        out[key] = {
            "at the constants": float(model.value(point, group.y[model.order])[0]),
            "largest": best[0],
            "sd": np.sqrt(np.diag(model.covariance(best[1]))).tolist(),
        }
    return out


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
        "celsius": [float(group.kelvin.min() - KELVIN), float(group.kelvin.max() - KELVIN)],
        "stress": [float(group.stress.min()), float(group.stress.max())],
        "mean stress": float(np.exp(group.x0)),
        "mean celsius": float(group.t0 - KELVIN),
        "repeated": repeated(group),
        "aicc": {k: float(f.aicc) for k, f in fits.items()},
        "sd": {k: {a: float(b) for a, b in f.sd.items()} for k, f in fits.items()},
        "scatter": {k: float(f.sigma) for k, f in fits.items()},
        "minus2ll": {k: float(f.minus2ll) for k, f in fits.items()},
        "without linearisation": quadrature(group, fits, q),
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
    """Tests and associations with the other possible values of the undecided tests."""
    rng = np.random.default_rng(SEED)
    group, params, cluster = data(name, "other values")
    degree(group)
    out = {"tests": len(group.y)}
    for factor in ds.FACTORS:
        out[factor] = ds.settled(group, factor)[0].ratio(group.y)
    found = effects(group, models(group), params, cluster, rng)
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
    "simulated ratios": ds.SAMPLES,
    "rank of the limit": max((ds.SAMPLES + 1) // 100, 1),
    "simulated scatter": ds.SCATTER,
    "simulated groups": REPEATS,
    "part within the grades": WITHIN,
    "wider part": WIDER,
    "level": LEVEL,
    "families": FAMILIES,
    "gain": GAIN,
    "largest ratio of strengths": ds.STRONGEST,
    "smaller ratio of strengths": ds.NARROWER,
    "step of the grid": hs.STEP,
    "finer step of the grid": ds.FINE,
    "spreads of the exponent": ds.SPREADS,
    "terms": {"fewer terms": POWERS[3], "planned": POWERS[4], "more terms": ds.FULL},
}
EVERY = (*NAMES, *GRADES)
LIVES = [n for n in EVERY if "life" in n]
DEGREES = (PLANNED[0], PLANNED[2])


def treatment(name, variant):
    """Tempering temperatures of the heats of a group in °C, with their heats and tests."""
    group, *_ = data(name, variant)
    tests = Counter(group.heat.tolist())
    found = {}
    for i, celsius in enumerate(group.tempering):
        heats, count = found.get(round(celsius), (0, 0))
        found[round(celsius)] = heats + 1, count + tests[i]
    return {"tempering": [[c, *found[c]] for c in sorted(found)]}


PARTS = {  # the tasks are in the order of the time that they need, the longest first
    "likelihood": (
        ds.likelihood,
        [(n, PLANNED[0], j) for n in NAMES for j in (True, False)]
        # the only large group in which the result depends on the degree of the curve
        + [("304 at 593 °C, rate", PLANNED[2], j) for j in (True, False)],
    ),
    "exact": (ds.strict, [(n, v) for n in EVERY for v in variants(n) if v != PLANNED[2]]),
    "selection": (ds.selected, [(n, PLANNED[0], s) for n in LIVES for s in selection.SCENARIOS]),
    "descriptions": (
        ds.free_constants,
        [(n, v, f) for n in EVERY for v in DEGREES for f in ds.FACTORS]
        + [(n, v, "both factors") for n in NAMES for v in variants(n) if v not in DEGREES],
    ),
    "fits": (one, [(n, v) for n in EVERY for v in variants(n)]),
    "checks": (false, [(n, PLANNED[0]) for n in ("9Cr, life", "12Cr, life")]),
    "values": (undecided, [("304 at 593 °C, rate", PLANNED[0])]),
    "treatment": (treatment, [("Grade 91, life", PLANNED[0])]),
}


def merge(old, new):
    """Adds results to a nested dictionary."""
    for key, value in new.items():
        if isinstance(value, dict) and isinstance(old.get(key), dict):
            merge(old[key], value)
        else:
            old[key] = value


def main():
    """Runs the chosen parts, one task on each processor, and replaces their results."""
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[key] = "1"  # read by NumPy when a new process starts
    path = HERE / "results.json"
    chosen = [p for p in PARTS if p in sys.argv[1:]] or list(PARTS)
    names = [n for n in EVERY if n in sys.argv[1:]] or EVERY
    old = (
        json.loads(path.read_text(encoding="utf-8"))
        if names != EVERY or len(chosen) < len(PARTS)
        else {}
    )
    out = {n: {v: old.get(n, {}).get(v, {}) for v in variants(n)} for n in EVERY}
    failed = []
    with ProcessPoolExecutor(os.cpu_count(), mp_context=get_context("spawn")) as pool:
        tasks = [(p, t) for p in chosen for t in PARTS[p][1] if t[0] in names]
        running = [(p, t, pool.submit(PARTS[p][0], *t)) for p, t in tasks]
        for part, (name, variant, *rest), task in running:
            if task.exception():
                failed.append((part, name, variant, *rest))
                print(*failed[-1], "failed:", repr(task.exception()), flush=True)
                continue
            merge(out[name][variant], task.result())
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
