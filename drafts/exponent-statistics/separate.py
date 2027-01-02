"""Least squares with free constants for each heat, without a distribution of the constants.

ln t = P((1 + d)(x - m), z) + k + q z + error. P is the polynomial of model.py and the same for all
heats. k, m, q and d of each heat are free numbers. The sum of squares is smallest for the constants
that are searched here. k, q and the other heats do not enter the search: k and q are eliminated
exactly, and a step for m and d of all heats at once has the cost of one small system for each heat.

The constants are not unique (a shift of all m changes only P), and the sum of squares is.
"""

import numpy as np

WIDEST = np.log(10) / 2  # largest |m|. The strengths of two heats differ by a factor of at most 10
LOW, HIGH = -0.9, 4.0  # limits of d


class Problem:
    """The tests of a group, ordered by heat, with the constants k and q of each heat eliminated."""

    def __init__(self, group, own):
        """own: the constants of the heats that are factors on the life, "k", "q" or "kq"."""
        order = np.argsort(group.heat, kind="stable")
        self.order, self.heat = order, group.heat[order]
        self.first = np.flatnonzero(np.diff(self.heat, prepend=-1))
        self.x, self.z, self.powers = group.x[order], group.z[order], group.powers
        self.fixed = self.directions(own)

    def directions(self, own):
        """Orthonormal columns for k and q within each heat. A column without content is zero."""
        columns = []
        for c in [np.ones_like(self.x)] * ("k" in own) + [self.z] * ("q" in own):
            size = self.total(c**2)
            for _ in range(2):  # the second pass removes rounding errors
                for other in columns:
                    c = c - other * self.total(other * c)[self.heat]
            left = self.total(c**2)
            keep = left > 1e-12 * size
            columns.append(c * np.where(keep, 1 / np.sqrt(np.where(keep, left, 1)), 0)[self.heat])
        return columns

    def total(self, values):
        """Sum over the tests of each heat, along the first axis."""
        return np.add.reduceat(values, self.first, axis=0)

    def rest(self, values):
        """What k and q of each heat leave of the values, along the first axis."""
        shape = (-1,) + (1,) * (values.ndim - 1)
        for c in self.fixed:
            c = c.reshape(shape)
            values = values - c * self.total(c * values)[self.heat]
        return values

    def basis(self, u, derivative=False):
        """Terms of the polynomial, or their derivatives with respect to u."""
        if derivative:
            return np.stack([a * u ** max(a - 1, 0) * self.z**b for a, b in self.powers], 1)
        return np.stack([u**a * self.z**b for a, b in self.powers], 1)


def polynomial(problem, y, u):
    """Constants of P with the smallest sum of squares, and what is left."""
    base = problem.rest(problem.basis(u))
    beta = np.linalg.lstsq(base, problem.rest(y), rcond=1e-10)[0]
    left = problem.rest(y) - base @ beta
    return beta, left, float(left @ left)


def search(problem, y, effects, m, d, steps=200):
    """Smallest sum of squares near the first values m and d. effects: "", "m", "d" or "md".

    Steps of Levenberg and Marquardt for P, m and d. Returns the sum of squares, P, m and d.
    """
    m, d, heat = m.copy(), d.copy(), problem.heat
    beta, left, now = polynomial(problem, y, (1 + d[heat]) * (problem.x - m[heat]))
    if not effects:
        return now, beta, m, d
    damping, small = 1e-3, 0
    for _ in range(steps):
        u = (1 + d[heat]) * (problem.x - m[heat])
        slope = problem.basis(u, derivative=True) @ beta
        columns = {"m": -(1 + d[heat]) * slope, "d": (problem.x - m[heat]) * slope}
        jac = problem.rest(np.stack([columns[e] for e in effects], 1))
        base = problem.rest(problem.basis(u))
        jj = problem.total(jac[:, :, None] * jac[:, None, :])
        jb = problem.total(jac[:, :, None] * base[:, None, :])
        jr = problem.total(jac * left[:, None])
        bb, br = base.T @ base, base.T @ left
        scale = np.einsum("hii->hi", jj).copy() + 1e-12 * (1 + jj.max())
        while damping < 1e8:
            block = jj + damping * scale[:, :, None] * np.eye(len(effects))
            solved = np.linalg.solve(block, np.concatenate([jb, jr[:, :, None]], 2))
            inner = (
                bb
                + damping * np.diag(np.diag(bb))
                - np.einsum("hij,hik->jk", jb, solved[:, :, :-1])
            )
            step = np.linalg.solve(inner, br - np.einsum("hij,hi->j", jb, solved[:, :, -1]))
            moves = solved[:, :, -1] - solved[:, :, :-1] @ step
            new_m, new_d = m.copy(), d.copy()
            for i, e in enumerate(effects):
                if e == "m":
                    new_m = np.clip(m + moves[:, i], -WIDEST, WIDEST)
                else:
                    new_d = np.clip(d + moves[:, i], LOW, HIGH)
            # the best polynomial for the new constants of the heats
            found = polynomial(problem, y, (1 + new_d[heat]) * (problem.x - new_m[heat]))
            if found[2] < now:
                break
            damping *= 5
        else:
            break
        small = small + 1 if now - found[2] < 1e-7 * now else 0
        (beta, left, now), m, d = found, new_m, new_d
        damping = max(damping / 5, 1e-9)
        if small == 3:
            break
    return now, beta, m, d


def jump(problem, y, beta, effects):
    """Best m and d of each heat on a grid, for a given polynomial."""
    places_m = np.linspace(-WIDEST, WIDEST, 47) if "m" in effects else np.zeros(1)
    places_d = np.linspace(-0.6, 1.2, 13) if "d" in effects else np.zeros(1)
    m, d = (v.ravel() for v in np.meshgrid(places_m, places_d, indexing="ij"))
    u = (1 + d) * (problem.x[:, None] - m)
    value, power = np.zeros_like(u), np.ones_like(u)
    for a in range(max(a for a, _ in problem.powers) + 1):
        factor = sum(
            c * problem.z**j for (i, j), c in zip(problem.powers, beta, strict=True) if i == a
        )
        value += power * np.reshape(factor, (-1, 1))
        power = power * u
    best = problem.total(problem.rest(y[:, None] - value) ** 2).argmin(1)
    return m[best], d[best]


def improve(problem, y, effects, fit, rounds=6):
    """Repeats the search from the best place of each heat until the sum of squares stays."""
    for _ in range(rounds):
        again = search(problem, y, effects, *jump(problem, y, fit[1], effects))
        if again[0] > fit[0] * (1 - 1e-6):
            return fit
        fit = again
    return fit


class Test:
    """Whether a free exponent of each heat describes the lives better than chance allows.

    null: the constants of the heats in the description under test, for example "kmq". The search
    begins at fixed places, so that the ratio is the same function of the lives for the observed
    and for the simulated lives (simulatedLimit).
    """

    def __init__(self, group, null, rng, starts=6):
        own = "".join(e for e in "kq" if e in null and not (e == "q" and group.single))
        self.group, self.problem = group, Problem(group, own)
        self.null = "m" * ("m" in null)
        self.count = len(group.names)
        self.starts, self.exponents = self.drawn(rng, starts)
        self.places = []  # further first values of m and d together

    def drawn(self, rng, number):
        """First values of m and of d, drawn once."""
        wide = np.geomspace(0.05, 0.8, number)[:, None]
        m = wide * rng.standard_normal((number, self.count)) * bool(self.null)
        return list(m), list(rng.normal(0, 0.15, (number, self.count)))

    def first(self, y):
        """First values of m: those of a factor on the life, none, and the fixed ones."""
        zero = np.zeros(self.count)
        if not self.null:
            return [zero]
        base = self.problem.basis(self.problem.x)
        dummy = np.eye(self.count)[self.problem.heat][:, 1:]
        c = np.linalg.lstsq(np.hstack([base, dummy]), y, rcond=None)[0]
        slope = np.median(self.problem.basis(self.problem.x, derivative=True) @ c[: base.shape[1]])
        factor = np.append(0, c[base.shape[1] :])
        return [np.clip(-(factor - factor.mean()) / slope, -1, 1), zero, *self.starts]

    def best(self, y, effects, places, kept):
        """Smallest sum of squares from several places. The best ones are improved."""
        found = sorted((search(self.problem, y, effects, *p) for p in places), key=lambda f: f[0])
        if effects:
            found = [improve(self.problem, y, effects, f) for f in found[:kept]]
        return sorted(found, key=lambda f: f[0])

    def fits(self, y, kept=3):
        """Best fits without and with a free exponent: (sum of squares, P, m, d) of each.

        y: ln life in the order of the group.
        """
        y, zero = y[self.problem.order], np.zeros(self.count)
        null = self.best(y, self.null, [(m, zero) for m in self.first(y)], kept)
        places = [(null[0][2], d) for d in (zero, *self.exponents)] + self.places
        places += [(f[2], zero) for f in null[1:]]
        return null[0], self.best(y, self.null + "d", places, kept)[0]

    def settle(self, y, rng, rounds=12):
        """A thorough search. Its constants become further first values for all later fits.

        Each round has new first values. The search ends after three rounds without a gain.
        """
        fixed, best, idle = (self.starts, self.exponents), [(np.inf,), (np.inf,)], 0
        for turn in range(rounds):
            self.starts, self.exponents = self.drawn(rng, 8) if turn else fixed
            if turn and self.null:
                self.starts.append(best[0][2])
            self.places = [f[2:] for f in best[1:] if len(f) > 1]
            found = self.fits(y, kept=8)
            better = [f[0] < b[0] * (1 - 1e-5) for f, b in zip(found, best, strict=True)]
            best = [f if new else b for f, b, new in zip(found, best, better, strict=True)]
            idle = 0 if any(better) else idle + 1
            if idle == 3:
                break
        self.starts, self.exponents = fixed
        self.starts = [*self.starts, best[0][2]] if self.null else self.starts
        self.places = [best[1][2:]]
        return best

    def ratio(self, y):
        """n ln(sum of squares without / with a free exponent of each heat)."""
        null, full = self.fits(y)
        return len(y) * np.log(null[0] / full[0])

    def constants(self, fit, y):
        """P and the constants k, m, q, d of the heats, close to those of a fit, with the mean 0."""
        p, heat = self.problem, self.problem.heat
        y, m = y[p.order], fit[2] - fit[2].mean()
        d = (1 + fit[3]) / (1 + fit[3]).mean() - 1
        base = p.basis((1 + d[heat]) * (p.x - m[heat]))
        beta = polynomial(p, y, (1 + d[heat]) * (p.x - m[heat]))[0]
        b = np.stack([0 * m, m, 0 * m, d], 1)
        for h, r in enumerate(np.split(np.arange(len(y)), p.first[1:])):
            line = np.stack([np.ones(len(r)), p.z[r]], 1)[:, : 1 + (not self.group.single)]
            b[h, [0, 2][: line.shape[1]]] = np.linalg.lstsq(
                line, y[r] - base[r] @ beta, rcond=None
            )[0]
        for column, term in ((0, (0, 0)), (2, (0, 1))):
            if term in p.powers:
                beta[p.powers.index(term)] += b[:, column].mean()
                b[:, column] -= b[:, column].mean()
        return beta, b

    def mean(self, fit, y):
        """ln life that a fit gives for each test, in the order of the group."""
        _, beta, m, d = fit
        p, heat = self.problem, self.problem.heat
        y = y[p.order]
        value = p.basis((1 + d[heat]) * (p.x - m[heat])) @ beta
        value = y - p.rest(y - value)  # with k and q of each heat
        out = np.empty_like(value)
        out[p.order] = value
        return out

    def other_exponents(self, fit, y, spread, rng):
        """ln life of each test for the constants of a fit and exponents that differ between heats.

        1 + d is log-normal with the mean 1 and the standard deviation spread. Beyond the reduced
        stresses of the data, where P is not known, its tangent is used.
        """
        _, beta, m, d = fit
        p, heat, width = self.problem, self.problem.heat, np.log1p(spread**2)
        known = (1 + d[heat]) * (p.x - m[heat])
        new = np.exp(width**0.5 * rng.standard_normal(self.count) - width / 2)
        u = new[heat] * known
        near = np.clip(u, known.min(), known.max())
        value = (p.basis(near) + (u - near)[:, None] * p.basis(near, derivative=True)) @ beta
        factor = y[p.order] - p.basis(known) @ beta  # k and q of each heat
        value = value + factor - p.rest(factor)
        out = np.empty_like(value)
        out[p.order] = value
        return out

    def free(self, fit):
        """Number of tests less the number of constants that the fit determines."""
        _, beta, m, d = fit
        p, heat = self.problem, self.problem.heat
        u = (1 + d[heat]) * (p.x - m[heat])
        slope = p.basis(u, derivative=True) @ beta
        hot = np.eye(self.count)[heat]
        columns = [p.basis(u), *(hot * c[:, None] for c in p.fixed)]
        if self.null:
            columns.append(hot * (-(1 + d[heat]) * slope)[:, None])
        if np.any(d):
            columns.append(hot * ((p.x - m[heat]) * slope)[:, None])
        return len(u) - np.linalg.matrix_rank(np.hstack(columns), rtol=1e-8)
