"""Tests and predictions on the level of the heats: permutation, left-out data, sums of squares."""

import numpy as np
from model import EFFECTS, objective, products, variances
from scipy.optimize import minimize
from scipy.stats import norm

STEP = 0.02  # of the grid of ln strength in the exact test


def collapse(value, error, spread, params, cluster):
    """Weighted mean of an estimate per composition, and standardised means of the parameters."""
    weight = 1 / (error**2 + spread**2)
    out, err, cols = [], [], []
    table = np.array(list(params.values())).T
    for c in np.unique(cluster):
        i = cluster == c
        out.append(weight[i] @ value[i] / weight[i].sum())
        err.append(1 / np.sqrt((1 / error[i] ** 2).sum()))
        cols.append(table[i].mean(0))  # without weights, so that it does not depend on the values
    cols = np.array(cols)
    cols = (cols - cols.mean(0)) / cols.std(0)
    return np.array(out), np.array(err), cols


def centre(weight, grade):
    """Matrix that subtracts the weighted mean of the grade from the values of the compositions."""
    z = (grade[:, None] == np.unique(grade)) * 1.0
    return np.eye(len(grade)) - z @ ((z * weight[:, None]).T / (weight @ z)[:, None])


def spread_of(value, error, grade=None):
    """Standard deviation without the error of the estimates, by restricted maximum likelihood.

    Between all heats, or between the heats of one grade if the grades are given.
    """
    grade = np.zeros(len(value)) if grade is None else grade
    z = (grade[:, None] == np.unique(grade)) * 1.0

    def minus2(s):
        w = 1 / (error**2 + s**2)
        rest = centre(w, grade) @ value
        return -np.log(w).sum() + w @ rest**2 + np.log(w @ z).sum()

    grid = np.linspace(0, value.std() * 2 + 1e-9, 200)
    return float(grid[np.argmin([minus2(g) for g in grid])])


def tvalues(value, weight, cols, grade):
    """t value and slope of each parameter alone, within the grades. cols: (..., heats, params)."""
    inside = centre(weight, grade)
    c, y = inside @ cols, inside @ value
    down = np.einsum("h,...hp->...p", weight, c**2)
    slope = np.einsum("h,...hp->...p", weight * y, c) / down
    rest = np.einsum("h,...hp->...p", weight, (y[:, None] - c * slope[..., None, :]) ** 2)
    return slope / np.sqrt(rest / (len(y) - len(np.unique(grade)) - 1) / down), slope


def orders(grade, rng, draws):
    """Random permutations that leave every composition in its grade, all equally probable."""
    place, out = np.argsort(grade, kind="stable"), np.empty((draws, len(grade)), int)
    for row in out:
        row[place] = np.lexsort((rng.random(len(grade)), grade))
    return out


def permutation(value, error, cols, rng, draws=5000, grade=None):
    """t values, slopes, limit at 95 %, adjusted p values, and the detectable effect.

    The parameters are permuted within the grades, or between all compositions without grades. The
    p value compares with the largest t value of all parameters (Theorems 10 and 22).
    """
    grade = np.zeros(len(value), int) if grade is None else grade
    weight = 1 / (error**2 + spread_of(value, error, grade) ** 2)
    t, slope = tvalues(value, weight, cols, grade)
    largest = np.array(
        [
            np.abs(tvalues(value, weight, cols[i], grade)[0]).max(1)
            for i in np.array_split(orders(grade, rng, draws), max(draws // 500, 1))
        ]
    ).ravel()
    p = ((largest[:, None] >= np.abs(t)).sum(0) + 1) / (draws + 1)
    limit = float(np.quantile(largest, 0.95))
    ratio = (limit + norm.ppf(0.8)) / np.sqrt(len(value))  # to the scatter that remains
    power = ratio / np.sqrt(1 + ratio**2) * np.sqrt(len(value) / weight.sum())
    return t, slope, limit, p, power


def gain(value, error, col, grade):
    """Decrease of the error of prediction by one parameter, for compositions left out.

    Reference: the mean of the other compositions of the grade. Compositions alone in their grade
    are not predicted.
    """
    weight = 1 / (error**2 + spread_of(value, error, grade) ** 2)
    top = bottom = 0.0
    for i in range(len(value)):
        keep = np.arange(len(value)) != i
        peers = keep & (grade == grade[i])
        if not peers.any():
            continue
        slope = tvalues(value[keep], weight[keep], col[keep, None], grade[keep])[1][0]
        mean, middle = (weight[peers] @ v[peers] / weight[peers].sum() for v in (value, col))
        top += weight[i] * (value[i] - mean - slope * (col[i] - middle)) ** 2
        bottom += weight[i] * (value[i] - mean) ** 2
    return float(1 - np.sqrt(top / bottom))


def kernel(a, b, kind, scale):
    """Linear or squared exponential covariance of two sets of parameters."""
    if kind == "linear":
        return a @ b.T / a.shape[1]
    d = ((a[:, None] - b[None]) ** 2).mean(-1)
    return np.exp(-d / 2 / scale**2)


def predict(train, target, kind):
    """Mean of a Gaussian process at new parameters. Constants by largest likelihood."""
    cols, value, error = train

    def parts(theta):
        amp, noise, scale = np.exp(theta)
        cov = amp**2 * kernel(cols, cols, kind, scale) + np.diag(error**2 + noise**2)
        inv = np.linalg.inv(cov)
        mean = inv.sum(0) @ value / inv.sum()
        return amp, scale, inv, mean

    def minus2(theta):
        _, _, inv, mean = parts(theta)
        r = value - mean
        return -np.linalg.slogdet(inv)[1] + r @ inv @ r + np.log(inv.sum())

    s = np.log(value.std() + 1e-9)
    options = [
        (a, b, c)
        for a in (s, s - 2)
        for b in (s, s - 1)
        for c in ((0.0, 1.0) if kind != "linear" else (0.0,))
    ]
    bounds = [(s - 7, s + 3), (s - 7, s + 1), (-1.0, 3.0)]
    best = min(
        (minimize(minus2, o, method="L-BFGS-B", bounds=bounds) for o in options),
        key=lambda q: q.fun,
    )
    amp, scale, inv, mean = parts(best.x)
    return mean + amp**2 * kernel(target, cols, kind, scale) @ inv @ (value - mean)


def left_out(value, error, cols, method):
    """Fraction of the mean squared departure that is predicted for compositions left out.

    Returns this fraction, the largest one that the errors of the estimates permit, and the
    predictions. Zero: no better than the mean of the others. method: "linear" or "nonlinear".
    """
    spread = spread_of(value, error)
    weight = 1 / (error**2 + spread**2)
    top, bottom, noise, guesses = 0.0, 0.0, 0.0, []
    for i in range(len(value)):
        keep = np.arange(len(value)) != i
        w = weight[keep]
        mean = w @ value[keep] / w.sum()
        guess = predict((cols[keep], value[keep], error[keep]), cols[i : i + 1], method)[0]
        guesses.append(float(guess))
        top += weight[i] * (value[i] - guess) ** 2
        bottom += weight[i] * (value[i] - mean) ** 2
        noise += weight[i] * error[i] ** 2
    return float(1 - top / bottom), float(max(1 - noise / bottom, 0.0)), guesses


def between_grades(value, error, cols, grade):
    """Prediction from the other heats of the same grade, and for grades left out altogether.

    Both are fractions of the mean squared departure as in left_out. A heat whose grade has no other
    heat receives the mean of all others.
    """
    weight = 1 / (error**2 + spread_of(value, error) ** 2)
    n = np.arange(len(value))

    def mean(keep):
        return weight[keep] @ value[keep] / weight[keep].sum()

    alone, same, base, other = (np.zeros(len(value)) for _ in range(4))
    for i in n:
        peers, out = (grade == grade[i]) & (n != i), grade != grade[i]
        alone[i] = mean(n != i)
        same[i] = mean(peers) if peers.any() else alone[i]
        base[i] = mean(out)
        known = (cols[out], value[out], error[out])
        other[i] = predict(known, cols[i : i + 1], "linear")[0]

    def part(guess, reference):
        return float(1 - weight @ (value - guess) ** 2 / (weight @ (value - reference) ** 2))

    return {
        "grades": len(set(grade)),
        "other heats of the grade": part(same, alone),
        "grade left out": part(other, base),
    }


def bootstrap(null, full, rng, draws):
    """Likelihood ratio of a further heat constant, its limit at 1 %, and the p value.

    Data are simulated from the fit without the constant, with the model linear at that fit. With
    499 draws the limit is the fifth largest ratio, and the level is 5/500 (Theorem 12).
    """
    group = null.group
    design, _, jac = null.state
    first_null, first_full = null.theta, full.theta
    index = [EFFECTS.index(e) for e in null.effects]
    scale = np.array([null.sd[e] for e in null.effects])
    ratios = []
    for _ in range(draws):
        b = rng.standard_normal((len(group.names), len(index))) * scale
        y = design @ np.concatenate([null.beta, null.gamma])
        y = y + (jac[:, index] * b[group.heat]).sum(1) + null.sigma * rng.standard_normal(len(y))
        one = variances(group, design, y, jac, null.effects, first_null)[1]
        two = min(
            variances(group, design, y, jac, full.effects, first_full)[1],
            variances(group, design, y, jac, full.effects, np.append(first_null, -3.0))[1],
        )
        ratios.append(max(one - two, 0.0))
    now = null.minus2ll - full.minus2ll
    return now, *tail(now, np.array(ratios))


def tail(observed, drawn):
    """Limit that is exceeded with a probability of at most 1 %, and the p value."""
    count = max((len(drawn) + 1) // 100, 1)
    p = (np.sum(drawn >= observed) + 1) / (len(drawn) + 1)
    return float(np.sort(drawn)[-count]), float(p)


def rest(base, y):
    """Sum of squares that the best fit with the columns leaves. base: (..., tests, columns)."""
    u, size, _ = np.linalg.svd(base, full_matrices=False)
    found = np.einsum("...np,...n->...p", u, y) * (size > 1e-9 * size[..., :1])
    return (y**2).sum(-1) - (found**2).sum(-1)


def columns(x, z, terms):
    """Products of powers of x and z as columns."""
    return np.stack([x**i * z**j for i, j in terms], -1)


def least(line, bound):
    """Smallest value of a function of one unknown between -bound and bound: grid, then section."""
    grid = np.linspace(-bound, bound, 2 * int(np.ceil(bound / STEP)) + 1)
    value, step = line(grid), grid[1] - grid[0]
    place = np.flatnonzero(
        (value <= np.append(np.inf, value[:-1])) & (value <= np.append(value[1:], np.inf))
    )
    place = place[np.argsort(value[place])[:5]]
    low = np.maximum(grid[place] - step, -bound)
    high = np.minimum(grid[place] + step, bound)
    for _ in range(25):
        a, b = high - 0.618 * (high - low), low + 0.618 * (high - low)
        left = line(a) < line(b)
        low, high = np.where(left, low, a), np.where(left, b, high)
    return float(min(value.min(), line((low + high) / 2).min()))


def pairs(data, unit, family, form, strength, scatter, bound):
    """Exact test (Theorem 24) of few constants for each unit beside a curve common to two units.

    data: y, x = ln stress, z. unit: heat, or heat and temperature. Only units of one family are
    compared. form: terms of the curve, and terms with a constant of each unit. strength: whether
    each unit has a strength of its own. scatter: data drawn from each assumed distribution. bound:
    largest difference of ln strength between two units. Returns the ratio of the sums of squares,
    and the limit at 1 % and the p value for each distribution.
    """
    (y, x, z), (curve, single) = data, form
    tests = [np.flatnonzero(unit == k) for k in range(unit.max() + 1)]
    free = [len(i) - np.linalg.matrix_rank(columns(x[i], z[i], curve), rtol=1e-9) for i in tests]
    used = [k for k in range(len(tests)) if free[k] > 0]  # the others do not show any scatter
    group = np.array([family[tests[k][0]] for k in used])
    used = [k for k, f in zip(used, group, strict=True) if (group == f).sum() > 1]
    below = sum(rest(columns(x[tests[k]], z[tests[k]], curve), y[tests[k]]) for k in used)
    lower = {
        n: sum(rest(columns(x[tests[k]], z[tests[k]], curve)[None], e[:, tests[k]]) for k in used)
        for n, e in scatter.items()
    }
    above, upper, number = 0.0, dict.fromkeys(scatter, 0.0), 0
    for place, a in enumerate(used):
        same = [b for b in used if family[tests[b][0]] == family[tests[a][0]]]
        for b in (b for b in used[place + 1 :] if b in same):
            i = np.concatenate([tests[a], tests[b]])
            second = (np.arange(len(i)) >= len(tests[a])) * 1.0
            own = columns(x[i], z[i], single) if single else np.zeros((len(i), 0))
            own = np.hstack([own * (1 - second)[:, None], own * second[:, None]])

            def line(d, i=i, second=second, own=own):
                base = columns(x[i] - d[:, None] * second, z[i], curve)
                both = np.broadcast_to(own, (len(d), *own.shape))
                return rest(np.concatenate([base, both], -1), y[i])

            found = least(line, bound) if strength else float(line(np.zeros(1))[0])
            above += found / (len(same) - 1)
            low = np.hstack([columns(x[i], z[i], [p for p in curve if p[0] == 0]), own])
            for n, e in scatter.items():
                upper[n] += rest(low[None], e[:, i]) / (len(same) - 1)
            number += 1
    out = {"units": len(used), "pairs": number, "free": int(sum(free[k] for k in used))}
    if number == 0:
        return out
    out["ratio"] = float(above / below)
    out["scatter"] = float(np.sqrt(below / out["free"]))
    return out | {n: tail(out["ratio"], upper[n] / lower[n]) for n in scatter}


def interval(result, effect, points=40):
    """Range of a standard deviation between heats with 95 % of the likelihood (profile)."""
    sums = products(result.group, *result.state, result.effects)
    j = result.effects.index(effect) + 1
    theta = result.theta
    grid, inside = np.linspace(np.log(0.003), np.log(1.5), points), []
    free = [i for i in range(len(theta)) if i != j]

    def at(part, value):
        whole = theta.copy()
        whole[free], whole[j] = part, value
        return objective(whole, sums, result.effects, result.joint)

    for g in grid:
        low = minimize(at, theta[free], args=(g,), method="L-BFGS-B", bounds=[(-9, 6)] * len(free))
        if low.fun - result.minus2ll < 3.84:
            inside.append(np.exp(g))
    return (min(inside), max(inside)) if inside else (np.nan, np.nan)


def logistic(cols, outcome, penalty=1.0):
    """Constants of a logistic regression with a penalty on the squares of the slopes."""
    x = np.column_stack([np.ones(len(outcome)), cols])
    ridge = np.diag([1e-6] + [penalty] * cols.shape[1])
    c = np.zeros(x.shape[1])
    for _ in range(50):
        p = 1 / (1 + np.exp(-np.clip(x @ c, -30, 30)))
        step = np.linalg.solve(
            (x * (p * (1 - p))[:, None]).T @ x + ridge, x.T @ (outcome - p) - ridge @ c
        )
        c += np.clip(step, -3, 3)
        if np.abs(step).max() < 1e-8:
            break
    return c


def classification(outcome, cols, rng, draws=2000):
    """Yes-or-no outcome against the parameters: one at a time, and all for heats left out.

    One at a time: score statistic, p value adjusted for the number of parameters by permutation.
    All: area under the curve of the left-out probabilities of a logistic regression (0.5: none).
    """
    y = outcome - outcome.mean()
    score = y @ cols / np.sqrt(outcome.var() * (cols**2).sum(0))
    largest = np.array([np.abs(rng.permutation(y) @ cols).max() for _ in range(draws)])
    largest = largest / np.sqrt(outcome.var() * len(y))
    p = ((largest[:, None] >= np.abs(score)).sum(0) + 1) / (draws + 1)
    guess = np.zeros(len(y))
    for i in range(len(y)):
        keep = np.arange(len(y)) != i
        c = logistic(cols[keep], outcome[keep], penalty=cols.shape[1])
        guess[i] = (
            c[0] + cols[i] @ c[1:] - np.log(outcome[keep].mean() / (1 - outcome[keep].mean()))
        )
    yes, no = guess[outcome == 1], guess[outcome == 0]
    area = np.mean([(a > b) + 0.5 * (a == b) for a in yes for b in no])
    return score, p, float(area)
