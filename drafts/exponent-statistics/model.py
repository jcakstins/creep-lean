"""Regression of creep life or creep rate for many heats with factors on time and on strength.

ln t = P(u, z) + k + q z + error,   u = (1 + d)(x - m),   x = ln stress, z = (1/T - 1/T0)/R

P is one polynomial for the group. k, m, q and d belong to the heat and are normally distributed
between heats with zero mean. The likelihood is that of Lindstrom and Bates: the model is linear in
the constants of the polynomial and is made linear in the heat constants at their estimates.
"""

import numpy as np
from scipy.optimize import minimize
from scipy.special import gammaln

GAS = 8.314462618e-3  # kJ/(mol K)
EFFECTS = "kmqd"
POWERS = {  # exponents of (u, z) by degree
    1: [(0, 0), (1, 0), (0, 1)],
    2: [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)],
    3: [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0), (2, 1)],
    4: [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0), (2, 1), (0, 2), (4, 0), (1, 2)],
    5: [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0), (2, 1), (0, 2), (4, 0), (1, 2), (3, 1)],
}


class Group:
    """Tests of one group of heats: stress in MPa, temperature in K, y = ln life or - ln rate."""

    def __init__(self, heat, stress, kelvin, y, degree=3):
        self.names, self.heat = np.unique(heat, return_inverse=True)
        self.stress, self.kelvin = np.asarray(stress, float), np.asarray(kelvin, float)
        self.y = np.asarray(y, float)
        self.x0, self.t0 = np.log(self.stress).mean(), 1 / (1 / self.kelvin).mean()
        self.x = np.log(self.stress) - self.x0
        self.z = (1 / self.kelvin - 1 / self.t0) / GAS
        self.single = np.ptp(self.kelvin) < 1
        self.degree = degree
        self.grade = None  # coarse grade of each heat
        self.rows = [np.flatnonzero(self.heat == h) for h in range(len(self.names))]

    @property
    def powers(self):
        """Terms of the polynomial. At one temperature only those without z."""
        return [p for p in POWERS[self.degree] if not (self.single and p[1])]

    def basis(self, u, du=0):
        """Terms of the polynomial, or their first or second derivative with respect to u."""
        out = []
        for a, b in self.powers:
            c = np.prod([a - i for i in range(du)]) if du else 1
            out.append(c * u ** max(a - du, 0) * self.z**b)
        return np.array(out).T

    def parts(self, beta, b):
        """Value of the model and its derivatives with respect to the heat constants."""
        k, m, q, d = b[self.heat].T
        u = (1 + d) * (self.x - m)
        base, slope = self.basis(u), self.basis(u, 1) @ beta
        jac = np.array([np.ones_like(u), -(1 + d) * slope, self.z, (self.x - m) * slope]).T
        return base @ beta + k + q * self.z, base, jac, slope * (1 + d)


class Fit:
    """Result of a fit: constants, heat constants, standard deviations and likelihood."""

    def __init__(self, group, effects, sd, sigma):
        self.group, self.effects, self.sd, self.sigma = group, effects, dict(sd), sigma
        self.beta, self.b = None, np.zeros((len(group.names), 4))
        self.minus2ll, self.converged, self.joint = np.inf, False, False
        self.gamma, self.theta, self.low = np.zeros(0), np.zeros(0), None

    @property
    def count(self):
        """Number of estimated constants."""
        return len(self.beta) + len(self.gamma) + len(self.theta)

    @property
    def aicc(self):
        """Information criterion, with the number of tests as sample size."""
        n, k = len(self.group.y), self.count
        return self.minus2ll + 2 * k + 2 * k * (k + 1) / (n - k - 1)


def start(group):
    """Least squares with one factor on time per heat, for the first values."""
    dummy = np.eye(len(group.names))[group.heat]
    full = np.hstack([group.basis(group.x), dummy[:, 1:]])
    c = np.linalg.lstsq(full, group.y, rcond=None)[0]
    beta = c[: len(group.powers)].copy()
    shift = np.concatenate([[0], c[len(group.powers) :]])
    beta[0] += shift.mean()
    return beta, shift - shift.mean()


def root(theta, effects, joint):
    """Matrix L for which L L^T is the covariance of the heat constants.

    theta: logarithm of the scatter of the tests, logarithms of the standard deviations and, if the
    constants may be correlated, the entries below the diagonal.
    """
    count = len(effects)
    sd = np.exp(theta[1 : 1 + count])
    low = np.eye(count)
    if joint:
        low[np.tril_indices(count, -1)] = theta[1 + count :]
        low /= np.linalg.norm(low, axis=1, keepdims=True)
    return sd[:, None] * low


def products(group, design, resp, jac, effects):
    """Sums of products over the tests of each heat. They do not depend on the covariance."""
    order = np.argsort(group.heat, kind="stable")
    first = np.flatnonzero(np.diff(group.heat[order], prepend=-1))
    j = jac[order][:, [EFFECTS.index(e) for e in effects]]
    a = np.column_stack([design, resp])[order]
    return (
        len(resp),
        np.add.reduceat(j[:, :, None] * j[:, None, :], first),
        np.add.reduceat(j[:, :, None] * a[:, None, :], first),
        a.T @ a,
    )


def blocks(sums, low, sigma):
    """Logarithm of the determinant and products weighted with the inverse covariance."""
    count, jj, ja, aa = sums
    inner = np.eye(len(low)) + low.T @ jj @ low / sigma**2
    chol = np.linalg.cholesky(inner)
    half = np.linalg.solve(chol, low.T @ ja / sigma**2)
    whole = aa / sigma**2 - np.einsum("hij,hik->jk", half, half)
    logdet = 2 * count * np.log(sigma) + 2 * np.log(np.einsum("hii->hi", chol)).sum()
    return logdet, whole[:-1, :-1], whole[:-1, -1], whole[-1, -1]


def objective(theta, sums, effects, joint=False):
    """Minus twice the logarithm of the likelihood, with the constants of the mean eliminated."""
    logdet, xx, xy, yy = blocks(sums, root(theta, effects, joint), np.exp(theta[0]))
    return logdet + yy - xy @ np.linalg.solve(xx, xy) + sums[0] * np.log(2 * np.pi)


def variances(group, design, resp, jac, effects, first, joint=False):
    """Standard deviations, and correlations if joint, of largest likelihood."""
    top = {"k": 3.0, "m": 1.0, "q": 6.0, "d": 1.0}
    bounds = [(-5.0, 3.0)] + [(-9.0, top[e]) for e in effects]
    bounds += [(-20.0, 20.0)] * (len(first) - len(bounds))
    low, high = np.array(bounds).T
    best = minimize(
        objective,
        np.clip(first, low + 0.1, high - 0.1),
        args=(products(group, design, resp, jac, effects), effects, joint),
        method="L-BFGS-B",
        bounds=bounds,
    )
    return best.x, best.fun


def posterior(group, resp, jac, low, sigma, effects):
    """Estimates of the heat constants."""
    index = [EFFECTS.index(e) for e in effects]
    out = np.zeros((len(group.names), 4))
    for h, r in enumerate(group.rows):
        g = jac[np.ix_(r, index)] @ low / sigma
        out[h, index] = low @ np.linalg.solve(g.T @ g + np.eye(len(index)), g.T @ resp[r] / sigma)
    return out


def embed(origin, effects, theta):
    """First values of the covariance from a fit with fewer heat constants."""
    theta = theta.copy()
    theta[0] = origin.theta[0]
    place = [effects.index(e) for e in origin.effects]
    for i, e in enumerate(effects):
        theta[1 + i] = np.log(origin.sd[e]) if e in origin.sd else np.log({"d": 0.05}.get(e, 0.02))
    if origin.joint and len(theta) > 1 + len(effects):
        low = np.zeros((len(effects), len(effects)))
        low[np.ix_(place, place)] = origin.low / np.diag(origin.low)[:, None]
        theta[1 + len(effects) :] = np.clip(low[np.tril_indices(len(effects), -1)], -19, 19)
    return theta


def exact(result, rng, draws=4000):
    """Minus twice the logarithm of the likelihood without linearisation, by importance sampling.

    The heat constants are b = L c. Samples of c are drawn from a t distribution with 6 degrees of
    freedom about the most probable value. Returns the value and its standard error.
    """
    g, index = result.group, [EFFECTS.index(e) for e in result.effects]
    count, total, error = len(index), 0.0, 0.0

    def residual(c, r, derivative=False):
        b = np.zeros((len(c), 4))
        b[:, index] = c @ result.low.T
        u = (1 + b[:, 3:4]) * (g.x[r] - b[:, 1:2])
        value, slope = np.zeros_like(u), np.zeros_like(u)
        for (i, j), k in zip(g.powers, result.beta, strict=True):
            value += k * u**i * g.z[r] ** j
            slope += k * i * u ** max(i - 1, 0) * g.z[r] ** j
        rest = (g.y[r] - value - b[:, 0:1] - b[:, 2:3] * g.z[r]) / result.sigma
        if not derivative:
            return rest
        jac = np.array(
            [np.ones(len(r)), -(1 + b[0, 3]) * slope[0], g.z[r], (g.x[r] - b[0, 1]) * slope[0]]
        ).T
        return rest[0], jac[:, index] @ result.low / result.sigma

    for h, r in enumerate(g.rows):
        c = np.linalg.lstsq(result.low + 1e-9 * np.eye(count), result.b[h, index], rcond=None)[0]
        c = np.clip(c, -4, 4)
        best = np.inf
        for _ in range(40):
            rest, jac = residual(c[None], r, derivative=True)
            hess = jac.T @ jac + np.eye(count)
            step, size = np.linalg.solve(hess, jac.T @ rest - c), 1.0
            now = rest @ rest + c @ c
            while size > 1e-3:
                new = c + size * step
                if (residual(new[None], r)[0] ** 2).sum() + new @ new < now:
                    break
                size /= 2
            c, done = c + size * step if size > 1e-3 else c, abs(best - now) < 1e-9
            best = now
            if done:
                break
        _, jac = residual(c[None], r, derivative=True)
        chol = np.linalg.cholesky(np.linalg.inv(jac.T @ jac + np.eye(count))) * 1.2
        normal = rng.standard_normal((draws, count))
        heavy = np.sqrt(6 / rng.chisquare(6, draws))
        x = c + (normal * heavy[:, None]) @ chol.T
        square = (normal**2).sum(1) * heavy**2
        logq = (
            gammaln((6 + count) / 2)
            - gammaln(3)
            - count / 2 * np.log(6 * np.pi)
            - np.log(np.diag(chol)).sum()
            - (6 + count) / 2 * np.log1p(square / 6)
        )
        logp = -0.5 * ((residual(x, r) ** 2).sum(1) + (x**2).sum(1))
        logp -= 0.5 * (len(r) + count) * np.log(2 * np.pi) + len(r) * np.log(result.sigma)
        w = logp - logq
        top = w.max()
        ratio = np.exp(w - top)
        total += -2 * (top + np.log(ratio.mean()))
        error += 4 * ratio.var() / ratio.mean() ** 2 / draws
    return float(total), float(np.sqrt(error))


def fit(group, effects, extra=None, joint=False, rounds=60, origin=None):
    """Fits the model with the given heat constants. extra: columns c of covariates as a list of
    (effect, values per heat); their constants follow those of the polynomial. minus2ll is infinite
    if the steps diverge."""
    beta, shift = start(group)
    slope = np.median(group.basis(group.x, 1) @ beta)
    sd = {"k": max(shift.std(), 0.05), "m": max(shift.std() / abs(slope), 0.01)}
    sd |= {"q": 10.0, "d": 0.05}
    result = Fit(group, effects, {e: sd[e] for e in effects}, 0.4)
    b = np.zeros((len(group.names), 4))
    if "k" in effects:
        b[:, 0] = shift
    elif "m" in effects:
        b[:, 1] = shift / slope
    theta = np.log([0.4, *(sd[e] for e in effects)])
    if joint:
        theta = np.append(theta, np.zeros(len(effects) * (len(effects) - 1) // 2))
    if origin is not None:  # begins at a fit with fewer heat constants
        beta, b = origin.beta.copy(), origin.b.copy()
        theta = embed(origin, effects, theta)
    extra, gamma, last = extra or [], np.zeros(len(extra or [])), np.inf
    fixed, before = np.zeros_like(b), b
    for turn in range(rounds):
        value, base, jac, _ = group.parts(beta, b + fixed)
        design = [base] + [(jac[:, EFFECTS.index(e)] * c[group.heat])[:, None] for e, c in extra]
        design = np.hstack(design)
        whole = np.concatenate([beta, gamma])
        resp = group.y - value + design @ whole + (jac * b[group.heat]).sum(1)
        try:
            theta, now = variances(group, design, resp, jac, effects, theta, joint)
            sigma, low = np.exp(theta[0]), root(theta, effects, joint)
            _, xx, xy, _ = blocks(products(group, design, resp, jac, effects), low, sigma)
            whole = np.linalg.solve(xx, xy)
        except np.linalg.LinAlgError:  # the steps diverge from these first values: no fit
            return result
        b = posterior(group, resp - design @ whole, jac, low, sigma, effects)
        if turn > 15:  # smaller steps where the full step does not settle
            b, whole = (b + before) / 2, (whole + np.concatenate([beta, gamma])) / 2
        beta, gamma, before = whole[: len(beta)], whole[len(beta) :], b
        fixed = np.zeros_like(b)
        for (e, c), g in zip(extra, gamma, strict=True):
            fixed[:, EFFECTS.index(e)] += g * c
        result.converged = abs(now - last) < 1e-3
        last = now
        if result.converged:
            break
    sd = dict(zip(effects, np.exp(theta[1 : 1 + len(effects)]), strict=True))
    result.beta, result.b, result.minus2ll, result.sigma, result.sd = beta, b, last, sigma, sd
    result.theta, result.low, result.joint = theta, low, joint
    result.gamma, result.covariance = gamma, np.linalg.inv(xx)
    result.state = (design, resp, jac)
    return result


def degree(group, effects="m"):
    """Degree of the polynomial with the lowest AICc."""
    best = {}
    for k in (1, 2, 3, 4):
        group.degree = k
        best[k] = fit(group, effects).aicc
    group.degree = min(best, key=best.get)
    return best


def free(result, effect):
    """Estimate of one heat constant without drawing it towards zero, and its standard error.

    The other heat constants keep their distribution between heats, and the polynomial is that of
    the fit. The estimate is a departure from the mean of the group.
    """
    design, resp, jac = result.state
    group, j = result.group, EFFECTS.index(effect)
    rest = resp - design @ np.concatenate([result.beta, result.gamma])
    others = [i for i, e in enumerate(result.effects) if e != effect]
    index = [EFFECTS.index(result.effects[i]) for i in others]
    value, error = np.zeros(len(group.names)), np.zeros(len(group.names))
    for h, r in enumerate(group.rows):
        g = jac[np.ix_(r, index)] @ result.low[others]
        cov = result.sigma**2 * np.eye(len(r)) + g @ g.T
        w = np.linalg.solve(cov, jac[r, j])
        info = w @ jac[r, j]
        value[h], error[h] = (w @ rest[r]) / info, info**-0.5
    return value, error
