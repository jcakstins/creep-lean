"""Tests of the three descriptions of the differences between heats.

A heat differs from the average heat by a factor on time, by a factor on strength, or by both. Each
heat also has an activation energy of its own where the group has more than one temperature.

free constants   least squares with free constants for each heat, against the same with an exponent
                 of its own for each heat. The limits are simulated (simulatedLimit,
                 equalExponents)
likelihood       the planned test P20: both factors, with normally distributed constants
exact            exact test (oneStrengthExact) and its power
selection        the first and the last test for lives of which the long ones are missing
"""

from functools import partial

import heatstats as hs
import numpy as np
import selection
from common.constants import KELVIN
from mixed import Likelihood
from model import EFFECTS, POWERS, degree, fit
from separate import Test

from study import GRADES, PLANNED, QUICK, SEED, data, models, set_degree

SAMPLES = 9 if QUICK else 199  # simulated groups of the tests with free constants and of P20
RANDOM, ROUNDS = (2, 1) if QUICK else (24, 8)  # random first places of P20 for the data
SCATTER = 99 if QUICK else 999  # simulated data of the exact test
REPEATS = 20 if QUICK else 400  # simulated groups for the power of the exact test
SPREADS = (0.0, 0.15, 0.3, 0.5)  # standard deviation between heats of the exponent, for the power
SMALL = (0.05, 0.10)  # further ones for single grades
STRONGEST = 10.0  # largest ratio of the strengths of two heats
NARROWER = 5.0  # the same, for comparison
FINE = 0.005  # finer step of the grid of ln strength, for comparison
FULL = [(i, j) for i in range(5) for j in range(3)]  # richest curve of the exact test
FACTORS = {  # has each unit a strength of its own, and a factor on time?
    "factor on time": (False, True),
    "factor on strength": (True, False),
    "both factors": (True, True),
}


def effects(factor):
    """Constants of the heats in a description."""
    strength, time = FACTORS[factor]
    return "k" * time + "m" * strength + "q"


def settled(group, factor):
    """Test of a description with free constants, its best fits, and the generator that it used."""
    rng = np.random.default_rng([SEED, list(FACTORS).index(factor)])
    test = Test(group, effects(factor), rng)
    return test, test.settle(group.y, rng), rng


def free_constants(name, variant, factor):
    """Whether an exponent of its own for each heat describes the lives better than chance."""
    group = data(name, variant)[0]
    set_degree(group, variant)
    test, (null, full), rng = settled(group, factor)
    now, free = test.ratio(group.y), test.free(null)
    scatter, mean = np.sqrt(null[0] / free), test.mean(null, group.y)
    out = {"ratio": now, "sum of squares": [null[0], full[0]], "degrees of freedom": free}
    out |= {"scatter": scatter, "degree": group.degree, "constants": free - test.free(full)}
    shape = (SAMPLES, len(group.y))
    noise = {"normal": rng.standard_normal(shape)}
    if variant == PLANNED[0]:  # a t distribution with the same variance
        noise["t"] = rng.standard_t(4, shape) / np.sqrt(2)
    for kind, e in noise.items():
        drawn = np.array([test.ratio(mean + scatter * v) for v in e])
        limit, p = hs.tail(now, drawn)
        out[kind] = {"limit": limit, "p": p, "drawn": np.sort(drawn).round(2)}
    if out["normal"]["p"] > 0.01:
        out["power"] = {}
        for spread in SPREADS[1:] + SMALL * (name in GRADES):
            sets = [test.other_exponents(null, group.y, spread, rng) for _ in range(SAMPLES)]
            drawn = [test.ratio(v + scatter * rng.standard_normal(len(v))) for v in sets]
            out["power"][f"{spread:.2f}"] = np.mean(np.array(drawn) > out["normal"]["limit"])
    return {"free constants": {factor: plain(out)}}


def plain(value):
    """The same with the numbers of Python instead of those of NumPy."""
    if isinstance(value, dict):
        return {k: plain(v) for k, v in value.items()}
    if isinstance(value, list | tuple):
        return [plain(v) for v in value]
    return value.tolist() if isinstance(value, np.generic | np.ndarray) else value


def likelihood(name, variant, joint):
    """P20: likelihood ratio of a free exponent beside both factors, with normal constants."""
    rng = np.random.default_rng([SEED, 10 + joint])
    group = data(name, variant)[0]
    set_degree(group, variant)
    base = "km" if group.single else "kmq"
    small, large = (Likelihood(group, e, joint) for e in (base, base + "d"))
    test, found, _ = settled(group, "both factors")
    begin = [test.constants(f, group.y) for f in found]
    simple = fit(group, "m")
    steep = abs(np.median(group.basis(group.x, 1) @ simple.beta))
    places = [(simple.beta, cov) for cov in (chained(steep, s) for s in (0.05, 0.2, 0.8))]
    places += [(beta, scale * b.T @ b / len(b)) for beta, b in begin for scale in (1, 0.25, 0.04)]

    def at(model, beta, cov, sigma=simple.sigma, spread=0.1):
        index = [EFFECTS.index(e) for e in base + "d"]
        cov = cov + np.diag([0, 0, 0, spread**2])
        return model.point(beta, sigma, cov[np.ix_(index, index)], base + "d")

    def above(found):  # first places of the larger model: the fit of the smaller one, and near it
        beta, sigma, _ = small.split(found[1])
        return [at(large, beta, small.covariance(found[1]), sigma, s) for s in (0.0, 0.1)]

    def below(found):  # first place of the smaller model: the fit of the larger one without d
        beta, sigma, _ = large.split(found[1])
        return at(small, beta, large.covariance(found[1]), sigma)

    def both(y, first, second):
        """Fits of the two models. Each begins at the other one until neither improves."""
        null = small.best(y, first)
        full = large.best(y, [*above(null), *second])
        for _ in range(5):
            again = small.best(y, [below(full)])
            if again[0] > null[0] - 0.01:
                break
            null = again
            full = min(full, large.best(y, above(null)), key=lambda f: f[0])
        return null, full

    null, full = both(group.y, *([at(model, *p) for p in places] for model in (small, large)))
    for _ in range(ROUNDS):  # random first places, until they give no gain
        ends = [model.split(f[1])[:2] for model, f in ((small, null), (large, full))]
        more = [scattered(rng, *ends) for _ in range(RANDOM)]
        before = null[0] + full[0]
        first, second = ([model.point(*p, "kmqd") for p in more] for model in (small, large))
        null, full = both(group.y, [null[1], *first], [full[1], *second])
        if null[0] + full[0] > before - 0.01:
            break
    full = large.best(group.y, [full[1]], polish=True)

    def ratio(y):  # the same function for the observed and the simulated lives
        first = [null[1], at(small, *places[0]), at(small, *places[2])]
        first, second = both(y, first, [full[1]])
        return first[0] - second[0]

    now = ratio(group.y)
    beta, sigma, _ = small.split(null[1])
    cov = small.covariance(null[1])
    drawn = []
    for _ in range(SAMPLES):
        b = rng.multivariate_normal(np.zeros(4), cov, len(group.names), method="eigh")
        mean = group.parts(beta, b)[0]
        drawn.append(ratio(mean + sigma * rng.standard_normal(len(mean))))
    limit, p = hs.tail(now, np.array(drawn))
    out = {"ratio": now, "limit": limit, "p": p, "drawn": np.sort(drawn).round(2)}
    out |= {"degree": group.degree, "minus2ll": [null[0], full[0]]}
    out["sd"] = np.sqrt(np.diag(large.covariance(full[1])))
    return {"P20": {"correlated" if joint else "independent": plain(out)}}


def scattered(rng, one, other):
    """A random first place: a curve between two others, and random constants of the heats."""
    share = rng.uniform()
    beta = share * one[0] + (1 - share) * other[0]
    sigma = one[1] ** share * other[1] ** (1 - share)
    low, high = np.log([[0.05, 10.0, 0.03], [2.0, 120.0, 0.6]])  # standard deviations of m, q and d
    m, q, d = np.exp(rng.uniform(low, high))
    sd = np.array([m * np.exp(rng.uniform(0, np.log(8))), m, q, d])
    link = np.eye(4)
    link[0, 1] = link[1, 0] = -rng.uniform(0.3, 0.99)  # the effects of k and m on the life cancel
    return beta, sigma, link * np.outer(sd, sd)


def chained(steep, spread):
    """Covariance with a negative correlation of k and m, whose effects on the life then cancel."""
    sd = np.array([steep * spread, spread, 60.0, 0.0])
    link = np.eye(4)
    link[0, 1] = link[1, 0] = -0.9
    return link * np.outer(sd, sd)


def selected(name, variant, scenario):
    """The tests for simulated lives of which the long ones are missing. See selection.py."""
    rng = np.random.default_rng([SEED, 20 + selection.SCENARIOS.index(scenario)])
    group = data(name, variant)[0]
    set_degree(group, variant)
    top, out = selection.limits(group, scenario), {}
    terms = (group.y, group.x, (1 / group.kelvin - (1 / group.kelvin).mean()) * 1e4)
    noise = {"normal": rng.standard_normal((SCATTER, len(group.y)))}
    for factor, (strength, time) in FACTORS.items():
        test, (null, _), _ = settled(group, factor)
        mean, scatter = selection.constants(test, null, top)
        sets = selection.draw(mean, scatter, top, rng, SAMPLES)
        now, drawn = test.ratio(group.y), np.array([test.ratio(y) for y in sets])
        form = (POWERS[group.degree], [(0, 0)] * time + [(0, 1)])
        found = hs.pairs(
            terms,
            group.heat,
            0 * group.heat,
            form,
            strength,
            noise,
            np.log(STRONGEST),
            other={scenario: sets},
        )
        out[factor] = {"scatter": scatter, "ratio": now, "p": hs.tail(now, drawn)[1]}
        out[factor]["drawn"] = np.sort(drawn).round(2)
        out[factor]["exact"] = {k: found[k] for k in ("ratio", "normal", "power", "largest")}
    return {"selection": {scenario: plain(out)}}


def strict(name, variant):
    """Exact test of one strength: see exact_tests."""
    return {"one strength": exact_tests(name, variant)}


def exact_tests(name, variant):
    """Exact tests of one factor on time, one factor on strength, and both (oneStrengthExact).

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
                sets |= {f"{c - KELVIN:.0f} °C": kelvin == c for c in sorted(chosen)}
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
