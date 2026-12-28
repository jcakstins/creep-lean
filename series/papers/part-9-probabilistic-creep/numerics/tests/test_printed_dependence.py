"""Tests of the results on an unknown dependence, written from the printed text alone.

The author of these tests had seen neither the Lean statements nor the other tests."""

import itertools

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import linprog
from scipy.stats import norm

# ------------------------------------------------------------------ Theorem 19


def bars(rng):
    """Random parallel bars between two rigid plates: areas, moduli, thermal strains, load, state-
    dependent creep law."""
    count = int(rng.integers(1, 5))
    area, young = rng.uniform(0.2, 3, count), 10 ** rng.uniform(-1, 1, count)
    thermal = rng.normal(0, 1, count) * rng.choice([0, 1, 3])
    load = rng.choice([0.0, rng.normal(0, 3)])
    n, m, scale = rng.uniform(1, 6), rng.uniform(-0.5, 1.5), 10 ** rng.uniform(-1, 0.5)

    def stress(c):
        # sum A E (eps - c - th) = P
        eps = (load + np.sum(area * young * (c + thermal))) / np.sum(area * young)
        return young * (eps - c - thermal)

    def rate(c, cbar):
        s = stress(c)
        return scale * np.sign(s) * np.abs(s) ** n / (0.3 + cbar) ** m

    return count, rate


def strain(count, rate, factor, time):
    """Equivalent creep strain of each bar at `time` for a cast that creeps `factor` times as fast
    in the same state."""

    def rhs(_, z):
        r = factor * rate(z[:count], z[count:])
        return np.concatenate([r, np.abs(r)])

    if time == 0:
        return np.zeros(count)
    s = solve_ivp(rhs, (0, time), np.zeros(2 * count), method="LSODA", rtol=1e-9, atol=1e-11)
    assert s.success
    return s.y[count:, -1]


def test_anylink_component():
    """Draws 60 bar assemblies under a steady load (also none, or compressive) and thermal strain,
    factors 0.03 to 30, T >= 0."""
    rng = np.random.default_rng(1901)
    for i in range(60):
        count, rate = bars(rng)
        time = 0.0 if i % 20 == 0 else 10 ** rng.uniform(-2, 0.7)
        low, high = np.sort(10 ** rng.uniform(-1.5, 1.5, 2))
        cast_low, cast_high = strain(count, rate, low, time), strain(count, rate, high, time)
        assert np.allclose(cast_low, strain(count, rate, 1.0, low * time), rtol=1e-5, atol=1e-7)
        assert np.allclose(cast_high, strain(count, rate, 1.0, high * time), rtol=1e-5, atol=1e-7)
        assert np.all(cast_low <= cast_high + 1e-7)


def curve(rng):
    """A strain curve x(t), t >= 0, x(0) = 0, that never decreases: rests, steps in rate,
    saturation, or zero throughout."""
    kind = rng.integers(0, 6)
    if kind == 0:
        return lambda t: 0.0 * np.asarray(t, float)
    if kind == 1:
        p = rng.uniform(0.05, 4)
        return lambda t: np.asarray(t, float) ** p
    if kind == 2:
        s = rng.uniform(0.1, 3)
        return lambda t: s * (1 - np.exp(-np.asarray(t, float) / s))
    knots = np.concatenate([[0], np.cumsum(rng.exponential(1, 12))])
    rise = rng.exponential(1, 12) * (rng.random(12) < 0.5)
    values = np.concatenate([[0], np.cumsum(rise)])
    slope = rng.choice([0.0, 1.0])
    return lambda t: (
        np.interp(t, knots, values) + slope * np.maximum(np.asarray(t, float) - knots[-1], 0)
    )


def sharp(x, px, d, pd):
    """min(1, inf over xi >= 0 of P(X > xi) + P(D <= xi)): a step function, constant from each atom
    to the next."""
    levels = np.concatenate([[0.0], x, d, [1 + max(x.max(), d.max())]])
    return min(1.0, min(px[x > xi].sum() + pd[d <= xi].sum() for xi in levels))


def highest(x, px, d, pd):
    """Largest P(D <= X) over all joint distributions with the two marginals, by linear
    programming."""
    a, b = len(x), len(d)
    fails = (d[None, :] <= x[:, None]).astype(float).ravel()
    rows = np.zeros((a + b, a * b))
    for i in range(a):
        rows[i, i * b : (i + 1) * b] = 1
    for j in range(b):
        rows[a + j, j::b] = 1
    r = linprog(-fails, A_eq=rows, b_eq=np.concatenate([px, pd]), bounds=(0, None), method="highs")
    assert r.status == 0
    return -r.fun


def coupling(rng, pa, pd):
    """A random joint distribution with the two marginals: masses given out in a random order of the
    pairs."""
    left, right, joint = pa.copy(), pd.copy(), np.zeros((len(pa), len(pd)))
    for i in rng.permutation(len(pa)):
        for j in rng.permutation(len(pd)):
            m = min(left[i], right[j])
            joint[i, j], left[i], right[j] = m, left[i] - m, right[j] - m
    return joint


def test_anylink():
    """Draws 600 curves with rests, discrete laws of a > 0 and delta with ties and equalities, T >=
    0; all dependences by LP."""
    rng = np.random.default_rng(1902)
    seen = {"zero": 0, "one": 0, "between": 0, "limit": 0}
    for i in range(600):
        x = curve(rng)
        time = 0.0 if i % 25 == 0 else 10 ** rng.uniform(-1, 1)
        a = 10 ** rng.normal(0, rng.uniform(0, 1), rng.integers(1, 9))
        strains = x(a * time)
        order = np.argsort(a)
        assert np.all(np.diff(strains[order]) >= -1e-12)
        d = 10 ** rng.normal(rng.uniform(-1, 1.5), rng.uniform(0, 1), rng.integers(1, 9))
        same = rng.random(len(d)) < 0.3  # ductility exactly equal to a strain that occurs
        d = np.where(same & (rng.choice(strains, len(d)) > 0), rng.choice(strains, len(d)), d)
        pa, pd = rng.dirichlet(np.ones(len(a))), rng.dirichlet(np.ones(len(d)))
        bound = sharp(strains, pa, d, pd)
        seen["zero" if bound < 1e-9 else "one" if bound > 1 - 1e-9 else "between"] += 1
        assert abs(highest(strains, pa, d, pd) - bound) < 1e-7
        for _ in range(5):
            joint = coupling(rng, pa, pd)
            failure = joint[d[None, :] <= strains[:, None]].sum()
            assert failure <= bound + 1e-9
            a0 = rng.choice([rng.choice(a), 10 ** rng.normal(0, 1)])
            d0 = rng.choice([rng.choice(d), 10 ** rng.normal(0, 1)])
            if x(a0 * time) < d0:
                seen["limit"] += 1
                assert failure <= pa[a > a0].sum() + pd[d < d0].sum() + 1e-9
                assert bound <= pa[a > a0].sum() + pd[d < d0].sum() + 1e-9
    assert min(seen.values()) > 20, seen


# ------------------------------------------------------------- Proposition 20


class Pieces:
    """A continuous distribution with a density that is constant on intervals, also with gaps
    between them."""

    def __init__(self, rng, shift=0.0, spread=1.0):
        n = int(rng.integers(1, 7))
        self.v = np.exp(shift + spread * np.sort(rng.normal(0, 1, n + 1)))
        w = rng.dirichlet(np.ones(n)) * (rng.random(n) < 0.8)
        w = w if w.sum() > 0 else np.ones(n)
        self.c = np.concatenate([[0], np.cumsum(w / w.sum())])
        self.c[-1] = 1.0

    def cdf(self, z):
        return np.interp(z, self.v, self.c)

    def quantile(self, u):
        j = np.clip(np.searchsorted(self.c, u, side="left"), 1, len(self.c) - 1)
        return self.v[j - 1] + (u - self.c[j - 1]) / (self.c[j] - self.c[j - 1]) * (
            self.v[j] - self.v[j - 1]
        )


def test_correlation():
    """Draws 300 pairs of continuous laws, curves with rests, T >= 0, 5 values of r in the printed
    range with both ends."""
    rng = np.random.default_rng(2001)
    size = 40000
    u = (np.arange(size) + 0.5) / size
    seen = {"zero": 0, "one": 0, "between": 0}
    for i in range(300):
        law_a = Pieces(rng, 0, rng.uniform(0.1, 1.5))
        law_d = Pieces(rng, rng.uniform(-2, 4), rng.uniform(0.1, 1.5))
        knots = np.concatenate([[0], np.cumsum(rng.exponential(1, 8))])
        values = np.concatenate([[0], np.cumsum(rng.exponential(1, 8) * (rng.random(8) < 0.6))])
        time = 0.0 if i % 30 == 0 else 10 ** rng.uniform(-1, 1)

        def x(t, knots=knots, values=values):
            return np.interp(t, knots, values)

        # P(X <= xi) = P(a T <= last time with x <= xi); everything is piecewise linear, so the
        # infimum is at a break
        levels = np.unique(np.concatenate([values, law_d.v, x(law_a.v * time), [0.0, 1e9]]))

        def below(xi, knots=knots, values=values, law_a=law_a, time=time):
            if xi >= values[-1] or time == 0:
                return 1.0
            j = np.searchsorted(values, xi, side="right")  # values[j-1] <= xi < values[j]
            last = knots[j - 1] + (xi - values[j - 1]) / (values[j] - values[j - 1]) * (
                knots[j] - knots[j - 1]
            )
            return law_a.cdf(last / time)

        p = min(1.0, min(1 - below(xi) + law_d.cdf(xi) for xi in levels))
        seen["zero" if p < 1e-9 else "one" if p > 1 - 1e-9 else "between"] += 1
        low, high = 2 * p**3 - 1, 1 - 6 * p * (1 - p)
        assert low <= high + 1e-12
        strains = x(law_a.quantile(u) * time)
        for r in [low, high, *rng.uniform(low, high, 3)]:
            c = np.clip(((high - r) / 2), 0, None) ** (1 / 3)
            assert c <= 1 - p + 1e-9
            c = min(c, 1 - p)
            v = np.where(u < c, c - u + p, np.where(u < 1 - p, u + p, u - (1 - p)))
            # the second rank is uniform, so that the ductility has its given law
            assert np.max(np.abs(np.sort(v) - u)) < 3 / size
            spearman = 12 * np.mean((u - 0.5) * (v - 0.5))
            assert abs(spearman - r) < 1e-3
            fails = law_d.quantile(np.clip(v, 1e-12, 1)) <= strains + 1e-9
            assert abs(np.mean(fails) - p) < 5e-4, (i, p, np.mean(fails), r)
    assert min(seen.values()) > 5, seen


# ------------------------------------------------------------- Proposition 21


def reach(x0, y0, alpha, beta, rho):
    """P(X >= Y), by conditioning on the logarithm of the ductility and quadrature."""
    s = alpha * np.sqrt((1 - rho) * (1 + rho))

    def f(z):
        return norm.pdf(z) * norm.cdf((np.log(x0) - np.log(y0) + (alpha * rho - beta) * z) / s)

    zero = (np.log(x0) - np.log(y0)) / (beta - alpha * rho) if beta != alpha * rho else 0
    width = s / abs(beta - alpha * rho) if beta != alpha * rho else 1
    points = sorted(
        {float(np.clip(zero + k * width, -12, 12)) for k in (-6, -2, 0, 2, 6)} | {-6.0, 0.0, 6.0}
    )
    edges = [-12.0, *[q for q in points if -12 < q < 12], 12.0]
    return sum(quad(f, e, g, limit=200, epsabs=1e-13)[0] for e, g in itertools.pairwise(edges))


def test_normal():
    """Draws 400 cases: medians over 6 decades, deviations 0.01 to 5 (a third equal), -1 < rho < 1
    up to 1e-4 from the ends."""
    rng = np.random.default_rng(2101)

    def argument(x0, y0, a, b, r):
        return (np.log(x0) - np.log(y0)) / np.sqrt((a - b) ** 2 + 2 * a * b * (1 - r))

    for i in range(400):
        alpha, beta = 10 ** rng.uniform(-2, 0.7, 2)
        if i % 3 == 0:
            beta = alpha
        ends = [-1 + 10 ** rng.uniform(-4, 0), 1 - 10 ** rng.uniform(-4, 0), *rng.uniform(-1, 1, 2)]
        r1, r2 = np.sort(rng.choice(ends, 2, replace=False))
        y0 = 10 ** rng.uniform(-3, 3)
        x0 = y0 if i % 5 == 0 else y0 * np.exp(rng.normal(0, 2) * np.hypot(alpha, beta))
        printed = [
            norm.cdf(np.log(x0 / y0) / np.sqrt(alpha**2 + beta**2 - 2 * r * alpha * beta))
            for r in (r1, r2)
        ]
        for r, value in zip((r1, r2), printed, strict=False):
            assert abs(reach(x0, y0, alpha, beta, r) - value) < 1e-7
        first, second = argument(x0, y0, alpha, beta, r1), argument(x0, y0, alpha, beta, r2)
        if x0 < y0:
            assert second < first
            assert printed[1] <= printed[0]
        elif x0 > y0:
            assert second > first
            assert printed[1] >= printed[0]
        else:
            assert printed == [0.5, 0.5]
