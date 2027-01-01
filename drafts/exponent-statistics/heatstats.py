"""Tests and predictions on the level of the heats: permutation, left-out data, bootstrap."""

import numpy as np
from model import EFFECTS, objective, products, variances
from scipy.optimize import minimize
from scipy.stats import norm


def collapse(value, error, spread, params, cluster):
    """Weighted means per composition of an estimate and of the parameters, standardised."""
    weight = 1 / (error**2 + spread**2)
    kinds = np.unique(cluster)
    out, err, cols = [], [], []
    table = np.array(list(params.values())).T
    for c in kinds:
        i = cluster == c
        w = weight[i] / weight[i].sum()
        out.append(w @ value[i])
        err.append(1 / np.sqrt((1 / error[i] ** 2).sum()))
        cols.append(w @ table[i])
    cols = np.array(cols)
    cols = (cols - cols.mean(0)) / cols.std(0)
    return np.array(out), np.array(err), cols


def spread_of(value, error):
    """Standard deviation between heats without the error of the estimates, largest likelihood."""

    def minus2(s):
        v = error**2 + s[0] ** 2
        mean = (value / v).sum() / (1 / v).sum()
        return np.log(v).sum() + ((value - mean) ** 2 / v).sum() + np.log((1 / v).sum())

    top = value.std() * 2 + 1e-9
    grid = np.linspace(0, top, 200)
    return float(grid[np.argmin([minus2([g]) for g in grid])])


def tvalues(value, weight, cols):
    """t value and slope of each parameter alone, with an intercept. cols: (..., heats, params)."""
    total = weight.sum()
    centred = cols - np.tensordot(weight, cols, (0, -2))[..., None, :] / total
    y = value - weight @ value / total
    down = np.einsum("h,...hp->...p", weight, centred**2)
    slope = np.einsum("h,...hp->...p", weight * y, centred) / down
    rest = np.einsum("h,...hp->...p", weight, (y[:, None] - centred * slope[..., None, :]) ** 2)
    return slope / np.sqrt(rest / (len(y) - 2) / down), slope


def permutation(value, error, cols, rng, draws=5000):
    """t values, slopes, family-wise limit at 95 % and family-wise p value of each parameter."""
    weight = 1 / (error**2 + spread_of(value, error) ** 2)
    t, slope = tvalues(value, weight, cols)
    largest = np.array(
        [
            np.abs(tvalues(value, weight, cols[rng.permutation(len(value))])[0]).max()
            for _ in range(draws)
        ]
    )
    p = ((largest[:, None] >= np.abs(t)).sum(0) + 1) / (draws + 1)
    limit = float(np.quantile(largest, 0.95))
    ratio = (limit + norm.ppf(0.8)) / np.sqrt(len(value))  # to the scatter that remains
    power = ratio / np.sqrt(1 + ratio**2) * np.sqrt(len(value) / weight.sum())
    return t, slope, limit, p, power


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
    predictions. Zero: no better than the mean of the others. method: "linear", "nonlinear", or the
    column of a parameter.
    """
    spread = spread_of(value, error)
    weight = 1 / (error**2 + spread**2)
    top, bottom, noise, guesses = 0.0, 0.0, 0.0, []
    for i in range(len(value)):
        keep = np.arange(len(value)) != i
        w = weight[keep]
        mean = w @ value[keep] / w.sum()
        if isinstance(method, str):
            guess = predict((cols[keep], value[keep], error[keep]), cols[i : i + 1], method)[0]
        else:
            c = cols[keep, method]
            centre = w @ c / w.sum()
            slope = (w * (c - centre)) @ value[keep] / ((w * (c - centre) ** 2).sum())
            guess = mean + slope * (cols[i, method] - centre)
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


def bootstrap(null, full, rng, draws=200):
    """Likelihood ratio of a further heat constant, and its distribution without that constant.

    Data are simulated from the fit without the constant, with the model linear at that fit.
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
    return (
        now,
        float(np.quantile(ratios, 0.99)),
        float((np.sum(np.array(ratios) >= now) + 1) / (draws + 1)),
    )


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
