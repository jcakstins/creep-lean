"""Likelihood of the regression with normally distributed constants of the heats, by quadrature.

ln t = P((1 + d)(x - m), z) + k + q z + error, as in model.py, where the model is made linear in m
and d. Here k and q are integrated exactly and m and d with Gauss and Hermite's rule about the most
probable value of each heat. This value is searched from several places of a grid, because a curve
of a high degree can fit the few tests of a heat in more than one way. The largest likelihood is
searched from several places too.

A point of the search is one vector: P in an orthogonal basis, ln of the scatter, and the entries of
a lower triangular matrix L. L L^T is the covariance of the constants in the order m, d, k, q.
"""

import numpy as np
from model import EFFECTS
from scipy.optimize import minimize

ORDER = "mdkq"  # those in which the life is not linear come first
REACH, PLACES, STARTS = 6.0, 25, 4  # grid for the most probable values, in standard deviations
SIZE = {"m": 0.2, "d": 0.2, "k": 2.0, "q": 50.0}  # of each constant, so that all unknowns are alike


class Likelihood:
    """-2 ln L of one group for a choice of heat constants."""

    def __init__(self, group, effects, joint, nodes=None):
        self.group, self.joint = group, joint
        self.effects = "".join(e for e in ORDER if e in effects)
        self.bent = sum(e in "md" for e in self.effects)  # number of m and d
        self.size = len(self.effects)
        order = np.argsort(group.heat, kind="stable")
        self.order, self.heat = order, group.heat[order]
        self.first = np.flatnonzero(np.diff(self.heat, prepend=-1))
        self.number = np.diff(np.append(self.first, len(order)))
        self.x, self.z, self.powers = group.x[order], group.z[order], group.powers
        line = {"k": np.ones_like(self.x), "q": self.z}
        self.line = np.stack([line[e] for e in self.effects[self.bent :]] or [0 * self.x], 1)
        self.line = self.line[:, : self.size - self.bent]
        self.gram = self.total(self.line[:, :, None] * self.line[:, None, :])
        base = np.stack([self.x**a * self.z**b for a, b in self.powers], 1)
        self.turn = np.linalg.inv(np.linalg.qr(base)[1]) * np.sqrt(len(self.x))
        low = np.tril_indices(self.size)
        self.place = low if joint else (np.arange(self.size),) * 2
        self.scale = np.array([SIZE[self.effects[i]] for i in self.place[0]])
        self.rule(nodes or (31 if self.bent < 2 else 15))

    def rule(self, nodes):
        """Places and logarithms of the weights for the integral over the unit normal variables."""
        place, weight = np.polynomial.hermite_e.hermegauss(nodes)
        weight = np.log(weight) + place**2 / 2
        grid = np.meshgrid(*[place] * self.bent, indexing="ij")
        self.nodes = np.stack([g.ravel() for g in grid], 0) if self.bent else np.zeros((0, 1))
        grid = np.meshgrid(*[weight] * self.bent, indexing="ij")
        self.weights = sum(g.ravel() for g in grid) if self.bent else np.zeros(1)

    def total(self, values):
        """Sum over the tests of each heat, along the first axis."""
        return np.add.reduceat(values, self.first, axis=0)

    def split(self, point):
        """Constants of P, scatter and L."""
        count = len(self.powers)
        low = np.zeros((self.size, self.size))
        low[self.place] = point[count + 1 :] * self.scale
        return self.turn @ point[:count], np.exp(point[count]), low

    def point(self, beta, sigma, cov, effects):
        """The vector for given constants. cov: covariance in the order of effects."""
        index = [effects.index(e) if e in effects else -1 for e in self.effects]
        whole = np.array([[cov[i, j] if min(i, j) >= 0 else 0.0 for j in index] for i in index])
        whole += np.diag([2.5e-3 if i < 0 else 1e-10 for i in index])  # 0.05 for a new constant
        low = np.linalg.cholesky(whole) if self.joint else np.sqrt(np.diag(np.diag(whole)))
        entries = low[self.place] / self.scale
        return np.concatenate([np.linalg.solve(self.turn, beta), [np.log(sigma)], entries])

    def curve(self, beta, m, d, slope=True):
        """P and its derivative with respect to u for the tests (first axis)."""
        u = (1 + d) * (self.x[:, None] - m)
        value, bend, top = np.zeros_like(u), np.zeros_like(u), max(a for a, _ in self.powers)
        for a in range(top, -1, -1):  # Horner's rule
            bend = bend * u + value
            part = [c * self.z**j for (i, j), c in zip(self.powers, beta, strict=True) if i == a]
            value = value * u + np.reshape(sum(part, 0 * self.z), (-1, 1))
        return u, value, bend if slope else None

    def constants(self, low, c):
        """m and d of each heat (heats, places) and the mean of k and q, for unit variables c."""
        part = np.einsum("ij,jhn->ihn", low[: self.bent, : self.bent], c)
        m = part[self.effects.index("m")] if "m" in self.effects else np.zeros(c.shape[1:])
        d = part[self.effects.index("d")] if "d" in self.effects else np.zeros(c.shape[1:])
        return m, np.maximum(d, -0.95), np.einsum("ij,jhn->ihn", low[self.bent :, : self.bent], c)

    def state(self, y, beta, sigma, low, c):
        """Residuals at the places c, and what the exact integral over k and q needs."""
        heat = self.heat
        m, d, mean = self.constants(low, c)
        u, value, bend = self.curve(beta, m[heat], d[heat])
        rest = y[:, None] - value - np.einsum("ti,itn->tn", self.line, mean[:, heat])
        last = low[self.bent :, self.bent :]
        inner = np.eye(len(last)) + last.T @ self.gram @ last / sigma**2
        moment = self.total(self.line[:, :, None] * rest[:, None, :])  # heats, k q, places
        half = np.einsum("ij,hin->hjn", last, moment) / sigma**2
        solved = np.linalg.solve(inner, half) if len(last) else half
        even = (rest - np.einsum("ti,ij,tjn->tn", self.line, last, solved[heat])) / sigma**2
        return m, d, u, bend, rest, inner, even

    def height(self, y, beta, sigma, low, c):
        """-2 ln of the density at c (unit variable, heat, place), but for a constant."""
        *_, rest, _, even = self.state(y, beta, sigma, low, c)
        return self.total(rest * even) + (c**2).sum(0)

    def starts(self, y, beta, sigma, low):
        """The lowest places of a grid that are lower than their neighbours, for each heat."""
        line = np.linspace(-REACH, REACH, PLACES)
        grid = np.stack([g.ravel() for g in np.meshgrid(*[line] * self.bent, indexing="ij")], 0)
        c = np.repeat(grid[:, None, :], len(self.first), 1)
        value = self.height(y, beta, sigma, low, c).reshape(-1, *[PLACES] * self.bent)
        lowest = np.ones_like(value, bool)
        for axis in range(1, self.bent + 1):
            step = np.diff(value, axis=axis)
            edge = np.ones_like(np.take(step, [0], axis), bool)
            lowest &= np.concatenate([step > 0, edge], axis)  # below the next one
            lowest &= np.concatenate([edge, step <= 0], axis)  # not above the one before
        order = np.argsort(np.where(lowest, value, np.inf).reshape(len(value), -1), 1)
        own = lowest.sum(tuple(range(1, self.bent + 1)))[:, None] > np.arange(STARTS)
        order = np.where(own, order[:, :STARTS], order[:, :1])  # fewer places: the lowest again
        return [grid[:, order[:, i]][:, :, None] for i in range(STARTS)]

    def middle(self, y, beta, sigma, low):
        """Most probable unit variables of each heat, searched from several places."""
        best = None
        for start in self.starts(y, beta, sigma, low):
            c = self.centre(y, beta, sigma, low, start)[0]
            value = self.height(y, beta, sigma, low, c)[:, 0]
            if best is None:
                best, now = c, value
            best = np.where((value < now)[None, :, None], c, best)
            now = np.minimum(now, value)
        return best

    def centre(self, y, beta, sigma, low, c, steps=25):
        """Most probable unit variables near c and the root of their covariance, for each heat."""
        bent = self.bent

        def height(c):
            return self.height(y, beta, sigma, low, c)[:, 0]

        now = height(c)
        for _ in range(steps):
            m, d, _, bend, _rest, inner, even = self.state(y, beta, sigma, low, c)
            jac = self.jacobian(low, m, d, bend)
            last = low[bent:, bent:]
            across = np.einsum("ti,tj->tij", self.line @ last, jac)
            across = self.total(across)
            hess = self.total(jac[:, :, None] * jac[:, None, :]) / sigma**2 + np.eye(bent)
            if len(last):
                hess -= np.einsum("hia,hij->haj", across, np.linalg.solve(inner, across)) / sigma**4
            grad = self.total(jac * even) - c[:, :, 0].T
            step, size = np.linalg.solve(hess, grad[:, :, None])[:, :, 0].T, np.ones(len(now))
            for _ in range(12):
                new = c + (size * step)[:, :, None]
                value = height(new)
                worse = value > now + 1e-12
                if not worse.any():
                    break
                size = np.where(worse, size / 3, size)
            change = np.where(value <= now, now - value, 0)
            c = np.where((value <= now)[None, :, None], new, c)
            now = np.minimum(now, value)
            if change.max() < 1e-8:
                break
        return c, np.linalg.cholesky(np.linalg.inv(hess))

    def jacobian(self, low, m, d, bend):
        """Derivatives of ln life with respect to the unit variables of m and d."""
        heat, bent = self.heat, self.bent
        part = {"m": -(1 + d[heat]) * bend, "d": (self.x[:, None] - m[heat]) * bend}
        own = np.stack([part[e][:, 0] for e in self.effects[:bent]], 1)
        return own @ low[:bent, :bent] + self.line @ low[bent:, :bent]

    def value(self, point, y, memory=None):
        """-2 ln L and its gradient. memory keeps the most probable values of the last call."""
        count, bent, heat = len(self.powers), self.bent, self.heat
        beta, sigma, low = self.split(point)
        heats = len(self.first)
        c, log = np.zeros((0, heats, 1)), np.zeros((heats, 1))
        if bent:
            memory = {} if memory is None else memory
            start = memory["c"] if "c" in memory else self.middle(y, beta, sigma, low)
            middle, root = self.centre(y, beta, sigma, low, start)
            memory["c"] = middle
            c = middle + np.einsum("hij,jn->ihn", root, self.nodes)
            log = self.weights + np.log(np.einsum("hii->hi", root)).sum(1)[:, None]
            log = log - 0.5 * (c**2).sum(0) - bent / 2 * np.log(2 * np.pi)
        m, d, u, bend, rest, inner, even = self.state(y, beta, sigma, low, c)
        size = np.linalg.slogdet(inner)[1] + 2 * self.number * np.log(sigma)
        log = log - 0.5 * (self.total(rest * even) + size[:, None])
        top = log.max(1, keepdims=True)
        share = np.exp(log - top)
        whole = share.sum(1, keepdims=True)
        share /= whole
        answer = -2 * (top + np.log(whole)).sum() + len(y) * np.log(2 * np.pi)
        # gradient of ln L: the mean over the places, each with its share
        weighted = even * share[heat]
        by_beta, power = np.zeros(count), np.ones_like(u)
        sums = {}
        for a in range(max(a for a, _ in self.powers) + 1):
            sums[a] = (weighted * power).sum(1)
            power = power * u
        for i, (a, b) in enumerate(self.powers):
            by_beta[i] = sums[a] @ self.z**b
        part = {"m": -(1 + d[heat]) * bend, "d": (self.x[:, None] - m[heat]) * bend}
        by_low = np.zeros((self.size, self.size))
        for j in range(bent):
            for i, e in enumerate(self.effects[:bent]):
                by_low[i, j] = (weighted * part[e] * c[j][heat]).sum()
            by_low[bent:, j] = self.line.T @ (weighted * c[j][heat]).sum(1)
        last = low[bent:, bent:]
        if len(last):
            pull = self.total(self.line[:, :, None] * even[:, None, :])
            stiff = self.gram / sigma**2
            stiff = stiff - stiff @ last @ np.linalg.solve(inner, last.T @ stiff)
            spread = np.einsum("hin,hjn,hn->ij", pull, pull, share) - stiff.sum(0)
            by_low[bent:, bent:] = spread @ last
        trace = self.number - len(last) + np.trace(np.linalg.inv(inner), axis1=1, axis2=2)
        by_sigma = sigma**2 * (weighted * even).sum() - trace.sum()
        gradient = np.concatenate(
            [self.turn.T @ by_beta, [by_sigma], by_low[self.place] * self.scale]
        )
        return answer, -2 * gradient

    def search(self, y, point, rounds=12):
        """Largest likelihood near a first point. y: in the order of the group.

        Within a step, the most probable values are searched from those of the last accepted point,
        so that the function does not change. A heat can then stay at a value that is no longer its
        most probable one. Each round therefore begins with a new search of these values, and the
        results of the rounds are compared after it. The rounds end if there is no gain.
        """
        y, count, best = y[self.order], len(self.powers), (np.inf, point)
        bounds = [(None, None)] * count + [(-4.0, 3.0)] + [(-30.0, 30.0)] * (len(point) - count - 1)
        options = {"maxiter": 300, "maxcor": 30, "ftol": 1e-10, "gtol": 1e-4}
        for _ in range(rounds):
            accepted, last = {}, {}
            now = float(self.value(point, y, accepted)[0])
            best = min(best, (now, point), key=lambda f: f[0])

            def value(place, accepted=accepted, last=last):
                last.update(accepted)
                return self.value(place, y, last)

            def keep(_, accepted=accepted, last=last):  # the last place is the accepted one
                accepted.update(last)

            found = minimize(
                value, point, (), "L-BFGS-B", True, bounds=bounds, callback=keep, options=options
            )
            if not found.fun < now - 0.01:
                break
            point = found.x
        return best

    def best(self, y, points, polish=False, fine=(31, 61)):
        """The largest likelihood from several first points: -2 ln L and its point.

        The values are compared with the finest rule, because the search can find a place at which
        the integral of a heat with two probable values is not exact. The first points are compared
        too, so that no search ends above its start. polish: search with a finer rule too.
        """
        rule = self.nodes, self.weights
        if polish:
            self.rule(fine[0])
        found = [*points, *(self.search(y, p)[1] for p in points)]
        self.rule(fine[1])
        found = min(
            ((float(self.value(p, y[self.order])[0]), p) for p in found), key=lambda f: f[0]
        )
        self.nodes, self.weights = rule
        return found

    def covariance(self, point):
        """Covariance of the constants, in the order of EFFECTS."""
        low = self.split(point)[2]
        out = np.zeros((4, 4))
        place = [EFFECTS.index(e) for e in self.effects]
        out[np.ix_(place, place)] = low @ low.T
        return out
