"""Lives of which the long ones are missing: a simulation of their influence on the tests.

The source of the lives contains ruptured tests only. A test that was stopped before rupture is
missing, and the time at which it was stopped is not known. Here every life is taken as observed
only because it is below a time c. Two assumptions for c are compared:

heat      c is the longest life of the heat
series    c is the longest life of the heat at the temperature. The longest test of every series is
          then at its limit, which is an extreme case

The constants of the description under test are those of largest likelihood for lives below c. New
lives are drawn under the condition that they are below c.
"""

import numpy as np
from scipy.optimize import minimize
from scipy.special import log_ndtr, ndtr, ndtri
from separate import WIDEST

SCENARIOS = ("heat", "series")
FAR = 4.0  # largest change of ln life by k or q against the fit without selection


def limits(group, scenario):
    """ln of the time below which each life was observed."""
    unit = group.heat * 1e5 + (group.kelvin.round() if scenario == "series" else 0)
    number = np.unique(unit, return_inverse=True)[1]
    longest = np.full(number.max() + 1, -np.inf)
    np.maximum.at(longest, number, group.y)
    return longest[number]


def constants(test, fit, top):
    """ln life of each test and the scatter, of largest likelihood for lives below top.

    test, fit: the description and its least squares, where the search begins.
    """
    problem, group = test.problem, test.group
    y, top, heat = group.y[problem.order], top[problem.order], problem.heat
    _, beta, m, _d = fit
    value = problem.basis(problem.x - m[heat]) @ beta
    line = [c for c in problem.fixed if np.any(c)]
    factor = [problem.total(c * (y - value)) for c in line]
    wide = [np.sqrt(problem.total(c**2 > 0).astype(float)) for c in line]
    scatter = np.sqrt(fit[0] / test.free(fit))
    sizes = [np.abs(beta) + 0.1, np.full(len(m), 0.1), *wide]
    parts = np.cumsum([len(beta), len(m)] + [len(m)] * len(line))
    scale = np.concatenate(sizes)
    first = np.concatenate([beta, m, *factor]) / scale

    def mean(p):
        beta, m, *factor = np.split(p * scale, parts[:-1])
        u = problem.x - m[heat]
        value = problem.basis(u) @ beta + sum(
            c * f[heat] for c, f in zip(line, factor, strict=True)
        )
        return value, u, beta

    def height(p):
        value, u, beta = mean(p[:-1])
        sigma = np.exp(p[-1])
        rest, room = (y - value) / sigma, (top - value) / sigma
        seen = log_ndtr(room)
        hazard = np.exp(-(room**2) / 2 - seen) / np.sqrt(2 * np.pi)
        pull = (rest + hazard) / sigma  # derivative of ln L with respect to the mean
        slope = problem.basis(u, derivative=True) @ beta
        grad = [problem.basis(u).T @ pull, problem.total(-slope * pull)]
        grad += [problem.total(c * pull) for c in line]
        by_sigma = (rest**2 - 1 + hazard * room).sum()
        total = (rest**2 / 2 + np.log(sigma) + seen).sum()
        return total, -np.append(np.concatenate(grad) * scale, by_sigma)

    free = [(None, None)] * len(beta)
    near = [(-WIDEST / 0.1, WIDEST / 0.1)] * (len(m) if test.null else 0)
    near += [(v, v) for v in (m / 0.1 if not test.null else [])]
    for f, w in zip(factor, wide, strict=True):
        near += [(v - FAR, v + FAR) for v in f / w]
    point, bounds = np.append(first, np.log(scatter)), free + near + [(-4.0, 2.0)]
    for _ in range(5):  # the steps can end early
        options = {"maxiter": 2000, "maxfun": 10000, "maxcor": 30}
        found = minimize(height, point, jac=True, method="L-BFGS-B", bounds=bounds, options=options)
        point = found.x
    out = np.empty(len(y))
    out[problem.order] = mean(point[:-1])[0]
    return out, float(np.exp(point[-1]))


def draw(mean, scatter, top, rng, sets):
    """Simulated ln lives (sets, tests), each under the condition that it is below top."""
    share = ndtr((top - mean) / scatter)
    return mean + scatter * ndtri(np.maximum(share * rng.random((sets, len(mean))), 1e-300))
