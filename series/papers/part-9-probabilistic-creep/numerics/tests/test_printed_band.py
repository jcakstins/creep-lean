"""Tests of the results on bands of creep laws, written from the printed text alone.

The author of these tests had seen neither the Lean statements nor the other tests."""

import itertools
import math
from fractions import Fraction

import numpy as np

NODES, WEIGHTS = np.polynomial.legendre.leggauss(400)


class Body:
    """A finite element model: volumes, elastic constants, compatibility matrix, loads, thermal
    strain."""

    def __init__(self, rng):
        self.points = int(rng.integers(1, 4))
        self.size = int(rng.choice([1, 2, 3, 6]))
        n = self.points * self.size
        self.phi = rng.uniform(0.05, 3.0, self.points)
        free = int(rng.integers(0, n + 1))  # 0: fully held, n: statically determinate
        self.B = rng.normal(size=(n, free))
        blocks = np.zeros((n, n))
        for i in range(self.points):
            a = rng.normal(size=(self.size, self.size))
            s = slice(i * self.size, (i + 1) * self.size)
            blocks[s, s] = a @ a.T + 0.1 * np.eye(self.size)
        self.C = blocks * 10 ** rng.uniform(-1, 1)
        self.V = np.repeat(self.phi, self.size)
        self.T = 10 ** rng.uniform(-1, 1)
        self.t = 0.5 * self.T * (NODES + 1)
        self.dt = 0.5 * self.T * WEIGHTS
        self.K = self.B.T @ (self.V[:, None] * self.C) @ self.B
        # loads and thermal strains in time, with a jump
        self.load = rng.normal(size=(3, free)) * 5
        self.heat = rng.normal(size=(3, n))
        self.jump = rng.uniform(0, self.T)
        self.w = rng.choice([0.0, 1.0, 2.5], self.points)
        self.q = 10 ** rng.uniform(-1, 1)

    def inputs(self, t):
        u = np.stack([np.ones_like(t), np.sin(3 * t / self.T), (t > self.jump) * 1.0], 1)
        return u @ self.load, u @ self.heat

    def stress(self, t, c):
        """Equilibrium with the loads, compatible total strain = elastic + thermal + creep."""
        F, th = self.inputs(t)
        free = th + c
        rhs = F + free @ (self.V[:, None] * self.C).T @ self.B
        if self.B.shape[1]:
            u = np.linalg.solve(self.K, rhs.T).T
            eps = u @ self.B.T
        else:
            eps = np.zeros_like(c)
        return (eps - free) @ self.C.T

    def history(self, rng, start, size):
        """Creep strain, its rate and the damage rate of a material: any history, as no law is
        prescribed."""
        n = self.points * self.size
        p = rng.normal(size=(4, n)) * size
        if not start:
            p[0] = 0
        s = self.t / self.T
        c = np.stack([s**k for k in range(4)], 1) @ p
        r = np.stack([0 * s, 1 + 0 * s, 2 * s, 3 * s**2], 1) @ p / self.T
        d = np.abs(rng.normal(size=self.points)) * (1 + rng.uniform(0, 1) * np.sin(5 * s))[:, None]
        return c, r, d

    def damage(self, d):
        return float(self.dt @ (d @ (self.phi * self.w)))

    def gap(self, trial, cast):
        """The left-hand side of eq. (gap) along the history of a cast, at each time and point."""
        (ch, rh, _), (c, r, d) = trial, cast
        x = (self.stress(self.t, ch) - self.stress(self.t, c)) * (r - rh)
        return x.reshape(len(self.t), self.points, self.size).sum(2) + self.q * d * self.w

    def start_energy(self, trial):
        """Elastic energy of the residual stress of the creep strain at the start, without load."""
        c0 = np.array([self.start(trial)])
        zero = self.load, self.heat
        self.load, self.heat = 0 * self.load, 0 * self.heat
        s = self.stress(np.zeros(1), c0)[0]
        self.load, self.heat = zero
        return 0.5 * float(np.sum(self.V * s * np.linalg.solve(self.C, s)))

    def start(self, trial):
        return trial[3]

    def trial(self, rng):
        n = self.points * self.size
        p = rng.normal(size=(4, n)) * 10 ** rng.uniform(-2, 0.5)
        if rng.random() < 0.3:
            p[0] = 0
        s = self.t / self.T
        c = np.stack([s**k for k in range(4)], 1) @ p
        r = np.stack([0 * s, 1 + 0 * s, 2 * s, 3 * s**2], 1) @ p / self.T
        return c, r, None, p[0]

    def bound(self, trial, casts, energy=True):
        """Omega for the band that consists of the combinations of the given casts (tightest
        band)."""
        g = np.max([self.gap(trial[:3], x) for x in casts], axis=0)
        total = float(self.dt @ (g @ self.phi))
        return (total + (self.start_energy(trial) if energy else 0.0)) / self.q


def tol(*x):
    return 1e-7 * (1 + sum(abs(v) for v in x))


def ranks(rng, k):
    """Scores with ties, not positive and very large ones."""
    kind = rng.integers(3)
    if kind == 0:
        return rng.integers(0, 3, k).astype(float)
    if kind == 1:
        return rng.normal(size=k) * 10 ** rng.uniform(-3, 6)
    return rng.permutation(k).astype(float)


def highest(values, j):
    return sorted(values, reverse=True)[j - 1]


def family(rng, count):
    return [(b := Body(rng), b.trial(rng)) for _ in range(count)]


def test_component_i():
    """Draws 400 bodies (1 to 3 points, 1 to 6 components, any support), loads with a jump, trials
    with a start."""
    rng = np.random.default_rng(17)
    tight = 0
    for _ in range(400):
        b = Body(rng)
        trial = b.trial(rng)
        casts = [b.history(rng, False, 10 ** rng.uniform(-2, 1)) for _ in range(rng.integers(1, 4))]
        omega = b.bound(trial, casts)
        for x in casts:
            assert b.damage(x[2]) <= omega + tol(omega)
        # with the band of one cast: Omega = damage + W(T)/q exactly
        x = casts[0]
        one = b.bound(trial, [x])
        end = np.array([b.T])
        ct = trial[0]
        n = b.points * b.size
        # W at the end from the difference of creep strains alone
        pc = np.linalg.lstsq(
            np.stack([(b.t / b.T) ** k for k in range(4)], 1), ct - x[0], rcond=None
        )[0].sum(0)
        z = b.load, b.heat
        b.load, b.heat = 0 * b.load, 0 * b.heat
        s = b.stress(end, pc[None])[0]
        b.load, b.heat = z
        w = 0.5 * float(np.sum(b.V * s * np.linalg.solve(b.C, s)))
        assert abs(one - b.damage(x[2]) - w / b.q) <= 1e-5 * (1 + abs(one) + w / b.q), n
        tight += w / b.q < 1e-9 * (1 + abs(one))
    assert tight  # some bounds are attained


def exceed(bodies, casts_of, score_of, who, width):
    """Does a component made of history `who` exceed Omega_c(width)? The band: histories with score
    <= width."""
    for (b, trial), casts in zip(bodies, casts_of, strict=True):
        band = [x for x, s in zip(casts, score_of, strict=True) if s <= width]
        done, omega = b.damage(casts[who][2]), b.bound(trial, band)
        if done > omega + 1e-9 * (1 + abs(done) + abs(omega)):
            return True
    return False


def scaled(rng, bodies, scores, power):
    """Histories of each cast in each component: a higher score has a higher damage rate."""
    order = {s: r for r, s in enumerate(sorted(set(scores)))}
    out = []
    for b, _ in bodies:
        row = []
        for s in scores:
            c, r, d = b.history(rng, False, 10 ** rng.uniform(-2, 0))
            row.append((c, r, d * power ** order[s]))
        out.append(row)
    return out


def test_component_ii():
    """Draws m, all j, scores with ties, 1 to 3 components; every order of the casts is equally
    likely."""
    rng = np.random.default_rng(18)
    reached = 0
    for _ in range(60):
        m = int(rng.integers(1, 5))
        scores = ranks(rng, m + 1)
        bodies = family(rng, rng.integers(1, 4))
        casts = scaled(rng, bodies, scores, 10 ** rng.uniform(0, 4))
        cache = {}
        for j in range(1, m + 1):
            hits = 0
            for last in range(
                m + 1
            ):  # the order of the first m does not matter for the j-th highest
                rest = [scores[i] for i in range(m + 1) if i != last]
                key = (last, highest(rest, j))
                if key not in cache:
                    cache[key] = exceed(bodies, casts, scores, last, key[1])
                hits += cache[key]
            assert Fraction(hits, m + 1) <= Fraction(j, m + 1)
            reached += hits == j
    assert reached > 20


def test_component_iii():
    """Draws m, p; the components are made of the last p casts, a different one at each point."""
    rng = np.random.default_rng(19)
    reached = 0
    for _ in range(60):
        m, p = int(rng.integers(1, 4)), int(rng.integers(1, 4))
        scores = ranks(rng, m + p)
        bodies = family(rng, rng.integers(1, 3))
        order = {s: r for r, s in enumerate(sorted(set(scores)))}
        power = 10 ** rng.uniform(0, 4)
        hits = total = 0
        for new in itertools.combinations(range(m + p), p):
            width = max(scores[i] for i in range(m + p) if i not in new)
            bad = False
            for b, trial in bodies:
                made = rng.choice(new, b.points)  # the cast at each point
                c, r, d = b.history(rng, False, 10 ** rng.uniform(-2, 0))
                d = d * np.array([power ** order[scores[i]] for i in made])
                # points whose cast is in the band contribute their own combination; others: only
                # smaller ones
                inside = np.array([scores[i] <= width for i in made])
                other = b.history(rng, False, 10 ** rng.uniform(-2, 0))
                g = b.gap(trial[:3], other)
                own = b.gap(trial[:3], (c, r, d))
                g = np.where(inside, np.maximum(g, own), g)
                omega = (float(b.dt @ (g @ b.phi)) + b.start_energy(trial)) / b.q
                bad |= b.damage(d) > omega + tol(omega)
            hits += bad
            total += 1
        assert Fraction(hits, total) <= Fraction(p, m + p)
        reached += Fraction(hits, total) == Fraction(p, m + p)
    assert reached > 10


def test_component_iv():
    """Draws a finite population with unequal shares, m, and epsilon at 0, 1, at every share and
    between."""
    rng = np.random.default_rng(20)
    closest = 0.0
    for _ in range(60):
        kinds, m = int(rng.integers(1, 6)), int(rng.integers(1, 5))
        share = [Fraction(int(v), 1) for v in rng.integers(1, 30, kinds)]
        share = [v / sum(share) for v in share]
        scores = ranks(rng, kinds)
        bodies = family(rng, rng.integers(1, 3))
        casts = scaled(rng, bodies, scores, 10 ** rng.uniform(0, 4))
        cache = {}
        law = {}
        for draw in itertools.product(range(kinds), repeat=m):
            width = max(scores[i] for i in draw)
            if width not in cache:
                cache[width] = sum(
                    (share[k] for k in range(kinds) if exceed(bodies, casts, scores, k, width)),
                    Fraction(0),
                )
            law[cache[width]] = law.get(cache[width], 0) + math.prod(share[i] for i in draw)
        for eps in {Fraction(0), Fraction(1), Fraction(int(rng.integers(0, 101)), 100)} | {
            max(Fraction(0), v - Fraction(1, 10**6)) for v in law
        }:
            prob = sum((pr for v, pr in law.items() if v > eps), Fraction(0))
            assert prob <= (1 - eps) ** m
            if 0 < eps < 1:
                closest = max(closest, float(prob / (1 - eps) ** m))
    assert closest > 0.99


def test_unpaired():
    """Draws m, n, i, j, two scores of each cast with ties, and any coupling of the two rankings."""
    rng = np.random.default_rng(21)
    reached = 0
    for _ in range(80):
        m, n = int(rng.integers(1, 4)), int(rng.integers(1, 4))
        a, b2 = ranks(rng, m + 1), ranks(rng, n + 1)
        bodies = family(rng, rng.integers(1, 3))
        ra = {s: r for r, s in enumerate(sorted(set(a)))}
        rb = {s: r for r, s in enumerate(sorted(set(b2)))}
        power = 10 ** rng.uniform(0, 3)
        casts = []
        for body, _ in bodies:
            row = {}
            for u in range(m + 1):
                for v in range(n + 1):
                    c, r, d = body.history(rng, False, 10 ** rng.uniform(-2, 0))
                    row[u, v] = c, r, d * power ** (ra[a[u]] + rb[b2[v]])
            casts.append(row)
        # which score of its own list the untested cast has: uniform margins, any coupling (shift of
        # ranks)
        cells = (m + 1) * (n + 1)
        left = np.repeat(np.argsort(a), n + 1)
        right = np.repeat(np.argsort(b2), m + 1)
        for shift in range(cells):
            pairs = list(zip(left, np.roll(right, shift), strict=True))
            if rng.random() < 0.3:
                pairs = list(zip(left, rng.permutation(right), strict=True))
            i, j = int(rng.integers(1, m + 1)), int(rng.integers(1, n + 1))
            hits = 0
            for u, v in pairs:
                l1 = highest([a[k] for k in range(m + 1) if k != u], i)
                l2 = highest([b2[k] for k in range(n + 1) if k != v], j)
                for (body, trial), row in zip(bodies, casts, strict=True):
                    band = [x for (p, q), x in row.items() if a[p] <= l1 and b2[q] <= l2]
                    done, omega = body.damage(row[u, v][2]), body.bound(trial, band)
                    if done > omega + 1e-9 * (1 + abs(done) + abs(omega)):
                        hits += 1
                        break
            limit = Fraction(i, m + 1) + Fraction(j, n + 1)
            assert Fraction(hits, cells) <= limit
            reached += Fraction(hits, cells) == limit
    assert reached
