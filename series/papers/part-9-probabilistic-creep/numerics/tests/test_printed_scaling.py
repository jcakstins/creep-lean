"""Tests of the results on ratios and weights, written from the printed text alone.

The author of these tests had seen neither the Lean statements nor the other tests."""

# ruff: noqa: B023  (each function is called in the pass of the loop that makes it)
import copy

import numpy as np
import pytest
from scipy.integrate import solve_ivp


# ------------------------------------------------------------ a component of its own
class Section:
    """Bars at heights z with areas a, moduli E, thermal strains th; plane section; N, M given,
    or both ends held (total strain given). Strain hardening and ductility depend on the state."""

    def __init__(self, r, held):
        b = int(r.integers(2, 6))
        self.b, self.held = b, held
        self.z = np.sort(r.uniform(-1, 1, b)) if b > 2 else np.array([-1.0, 0.7])
        self.a = r.uniform(0.2, 2, b)
        self.E = r.uniform(0.3, 3, b)
        self.th = r.uniform(-1, 1, b) * r.choice([0, 1])
        self.N, self.M = r.uniform(-1, 1, 2) * self.a.sum() * r.choice([0.3, 1.0])
        if not np.any(self.th) and held:
            self.th = r.uniform(-1, 1, b)
        self.A = 10 ** r.uniform(-1, 0.5, b)  # temperature may differ between positions
        self.n = r.uniform(1, 9)
        self.p = r.choice([0.0, r.uniform(0, 2)])  # strain hardening
        self.c0 = 10 ** r.uniform(-2, 0)
        self.d0 = 10 ** r.uniform(-2, 0.5)
        self.q, self.w = r.uniform(-2, 2), r.uniform(0, 1)
        self.strain = r.uniform(-1, 1, 2)
        k = np.array(
            [
                [np.sum(self.E * self.a), np.sum(self.E * self.a * self.z)],
                [np.sum(self.E * self.a * self.z), np.sum(self.E * self.a * self.z**2)],
            ]
        )
        self.K = np.linalg.inv(k)

    def plane(self, c):
        if self.held:
            return self.strain
        f = self.E * self.a * (c + self.th)
        return self.K @ np.array([self.N + f.sum(), self.M + (f * self.z).sum()])

    def stress(self, c):
        g = self.plane(c)
        return self.E * (g[0] + g[1] * self.z - c - self.th)

    def rate(self, s, cb):
        return self.A * np.abs(s) ** self.n / (1 + cb / self.c0) ** self.p

    def ductility(self, s, cb):
        return self.d0 * (0.1 + np.abs(s)) ** self.q * (1 + self.w * cb)

    def run(self, T, ratio, duct, clock=None):
        """ratio = creep rate over the reference, duct = ductility over the reference."""
        b = self.b

        def f(t, x):
            c, cb = x[:b], x[b : 2 * b]
            s = self.stress(c)
            v = ratio * self.rate(s, cb) * (1 if clock is None else clock(t))
            return np.concatenate([np.sign(s) * v, v, v / (duct * self.ductility(s, cb))])

        sol = solve_ivp(f, (0, T), np.zeros(3 * b), method="LSODA", rtol=1e-10, atol=1e-13)
        assert sol.success
        x = sol.y[:, -1]
        return self.stress(x[:b]), x[:b], self.plane(x[:b]), x[2 * b :]


def lu(r, lo, hi, size=None):
    return 10 ** r.uniform(lo, hi, size)


def cast_cases(formula, clock=None, cases=60):
    r = np.random.default_rng(901)
    worst = 0
    for i in range(cases):
        comp = Section(r, held=i % 3 == 0)
        k, y = lu(r, -1.2, 1.2, 2)
        T = lu(r, -1.5, 1) * k / y
        got = comp.run(T, y / k, y, clock)
        ref = comp.run(y / k * T, 1.0, 1.0, clock)
        for g, w in zip(got[:3], ref[:3], strict=False):
            worst = max(worst, np.max(np.abs(g - w)))
        d = formula(lambda t: comp.run(t, 1.0, 1.0, clock)[3], k, y, T)
        worst = max(worst, np.max(np.abs(got[3] / d - 1)))
    return worst


def test_cast():
    """60 plane sections of 2 to 5 bars: held or under N and M, thermal strain, n 1..9, strain
    hardening, ductility by stress and strain, k and y over 2.4 decades; the cast integrated
    apart."""
    assert cast_cases(lambda D, k, y, T: D(y / k * T) / y) < 1e-5


def test_cast_wrong_formulas_fail():
    """The same cases reject three wrong formulas, and the right one if the creep law ages by the
    clock."""
    for f in (
        lambda D, k, y, T: D(y / k * T) / k,
        lambda D, k, y, T: D(k / y * T) / y,
        lambda D, k, y, T: D(T / k),
    ):
        assert cast_cases(f, cases=8) > 1e-2
    assert (
        cast_cases(lambda D, k, y, T: D(y / k * T) / y, clock=lambda t: 1 / (1 + 5 * t), cases=8)
        > 1e-2
    )


def life(comp, s, ratio, duct):
    """Constant stress: time at which the integral of creep rate over ductility is 1, in closed
    form. dc / (duct d (1 + w c)) = dD gives the creep strain at D = 1, (1 + c/c0)^p dc / v = dt the
    time."""
    d, w = duct * comp.d0 * (0.1 + s) ** comp.q, comp.w
    c = np.expm1(w * d) / w if w else d
    v = ratio * comp.A[0] * s**comp.n
    return comp.c0 / (comp.p + 1) * np.expm1((comp.p + 1) * np.log1p(c / comp.c0)) / v


@pytest.mark.parametrize("hardening", [False, True])
def test_cast_life(hardening):
    """40 creep tests at constant stress, with the life as the time at which the damage integral is
    1. The life ratio is k if the creep rate and the ductility are constant in the test. If both
    depend on the creep strain it is not: the condition is needed."""
    r = np.random.default_rng(902)
    worst = 0
    for _ in range(40):
        comp = Section(r, False)
        if hardening:
            comp.p = r.uniform(0.5, 2)
        else:
            comp.p = comp.w = 0.0
        k, y = lu(r, -1, 1, 2)
        s = lu(r, -0.3, 0.3)
        got = life(comp, s, y / k, y) / life(comp, s, 1, 1)
        worst = max(worst, abs(got / k - 1))
    assert worst > 1 if hardening else worst < 1e-9


# ------------------------------------------------------------ slowing
def test_slowing():
    """400 damage rates that do not increase for t > 0: steps down (also to zero, also all zero),
    with or without an integrable infinity t^(-q), 0 < q < 1, at the start; D integrated in closed
    form."""
    r = np.random.default_rng(903)
    for i in range(400):
        m = int(r.integers(1, 9))
        edge = np.concatenate([[0], np.sort(lu(r, -3, 3, m - 1)), [1e4]])
        h = np.sort(lu(r, -4, 3, m) * r.choice([0, 1], m, p=[0.2, 0.8]))[::-1]
        a, q = (lu(r, -3, 2), r.uniform(0.01, 0.99)) if i % 2 else (0.0, 0.5)
        t = np.sort(np.concatenate([lu(r, -6, 4, 300), edge[1:]]))
        D = np.array([np.sum(h * np.clip(x - edge[:-1], 0, np.diff(edge))) for x in t]) + a * t ** (
            1 - q
        ) / (1 - q)
        assert np.all(np.diff(D) >= -1e-12 * D[1:])
        assert np.all(np.diff(D / t) <= 1e-12 * (D / t)[:-1])


# ------------------------------------------------------------ between
def curve(r, kind):
    """Every positive D that does not decrease with D/t not increasing is, in logarithmic
    coordinates, a curve with slopes in [0, 1]: draw the slopes freely, also up and down (D need not
    be concave)."""
    x = np.concatenate([[-60], np.sort(r.uniform(-12, 12, 12)), [60]])
    g = {
        "free": r.uniform(0, 1, 13),
        "corner": r.integers(0, 2, 13).astype(float),
        "linear": np.ones(13),
        "constant": np.zeros(13),
    }[kind]
    v = r.uniform(-5, 5) + np.concatenate([[0], np.cumsum(g * np.diff(x))])
    v -= np.interp(0, x, v)
    return lambda t: np.exp(np.interp(np.log(t), x, v))


def test_between():
    """4000 pairs of casts, all four ratios over 4 decades, on curves with log slopes in [0, 1] (not
    only concave); proportional and constant damage give the two printed ratios."""
    r = np.random.default_rng(904)
    near = np.zeros(2)
    for i in range(4000):
        kind = ["free", "corner", "linear", "constant"][i % 4]
        D = curve(r, kind)
        k, y, k2, y2 = lu(r, -2, 2, 4)
        T = lu(r, -2, 2)
        d1, d2 = D(y / k * T) / y, D(y2 / k2 * T) / y2
        lo, hi = min(k / k2, y / y2), max(k / k2, y / y2)
        assert lo * d1 * (1 - 1e-9) <= d2 <= hi * d1 * (1 + 1e-9)
        near = np.maximum(near, [lo * d1 / d2, d2 / (hi * d1)])
        if kind == "linear":
            assert d2 / d1 == pytest.approx(k / k2, rel=1e-9)
        if kind == "constant":
            assert d2 / d1 == pytest.approx(y / y2, rel=1e-9)
    assert np.all(near > 1 - 1e-6)  # both limits are attained: nothing narrower is true


def test_between_component():
    """Positions of 40 simulated sections whose reference damage meets the two conditions up to the
    times used; each of the two casts is integrated apart. Counts positions excluded by the
    conditions."""
    r = np.random.default_rng(905)
    used = out = 0
    for i in range(40):
        comp = Section(r, held=i % 2 == 0)
        k, y, k2, y2 = lu(r, -0.7, 0.7, 4)
        T = lu(r, -1, 1)
        top = max(y / k, y2 / k2) * T
        ts = np.linspace(0, top, 25)[1:]
        D = np.array([comp.run(t, 1, 1)[3] for t in ts])
        ok = np.all(np.diff(D / ts[:, None], axis=0) <= 1e-9, axis=0)
        d1, d2 = comp.run(T, y / k, y)[3], comp.run(T, y2 / k2, y2)[3]
        lo, hi = min(k / k2, y / y2), max(k / k2, y / y2)
        good = (lo * d1 * (1 - 1e-5) <= d2) & (d2 <= hi * d1 * (1 + 1e-5))
        assert np.all(good[ok])
        used += ok.sum()
        out += (~ok & ~good).sum()
    assert used > 40


def test_between_unsteady():
    """Not steady: a thermal strain changes during the hold. Shows that the condition 'steady' of
    Proposition 1, which Theorem 3 names, is needed."""
    # bar at constant strain, linear creep c' = s, stress 1 at t = 0; at t1 the thermal strain
    # lowers the stress so that the stress of the reference is zero from then on.
    t1, e, y = 0.01, 5.0, 1.0  # cast: creeps 5 times faster, equal ductility, so k' = 1/5
    ref = 1 - np.exp(-t1)  # creep strain of the reference, constant after t1
    s = np.exp(-e * t1) - np.exp(-t1)  # stress of the cast after the change: compression
    T = 100.0
    c = 1 - np.exp(-e * t1) + abs(s) * (1 - np.exp(-e * (T - t1)))
    hi = max(1 / (1 / e), 1 / y)
    assert c / ref > hi


# ------------------------------------------------------------ weights
def test_weights():
    """1500 smooth D: sums of up to 4 powers with real exponents -3..3 (kappa of any sign and size);
    the differential along a random direction of (ln k, ln y) at fixed T against a central
    difference."""
    r = np.random.default_rng(906)
    for _ in range(1500):
        m = int(r.integers(1, 5))
        c, p = lu(r, -1, 1, m), r.uniform(-3, 3, m)

        def D(t):
            return np.sum(c * t**p)

        k, y, T = lu(r, -1.5, 1.5, 3)
        t = y * T / k
        kappa = np.sum(c * p * t**p) / D(t)
        u, w = r.normal(size=2)
        h = 1e-5

        def f(s):
            return np.log(D(y * np.exp(w * s) / (k * np.exp(u * s)) * T) / (y * np.exp(w * s)))

        got = (f(h) - f(-h)) / (2 * h)
        assert got == pytest.approx(-kappa * u - (1 - kappa) * w, abs=1e-6)


def test_weights_range():
    """1000 D with log slopes in [0, 1] that vary and need not be concave: 0 <= t D'(t)/D(t) <= 1,
    by a central difference."""
    r = np.random.default_rng(907)
    for i in range(1000):
        D = curve(r, ["free", "corner"][i % 2])
        t = lu(r, -4, 4)
        h = 1e-7 * t
        kappa = t * (D(t + h) - D(t - h)) / (2 * h) / D(t)
        assert -1e-5 <= kappa <= 1 + 1e-5


# ------------------------------------------------------------ level
class Wall:
    """Layers of a wall in plane stress, stress tensor (x, y, xy), strain linear over the thickness.
    Forces N and moments M are given in the free directions, zero strain or curvature in the
    others. Isotropic elastic layers with a modulus and a Poisson's ratio of their own, thermal and
    initial creep strains, creep rate A f(s)^n and damage rate B h(s)^m, A and B by layer."""

    def __init__(self, r, kind):
        b = self.b = int(r.integers(2, 6))
        self.z = np.sort(r.uniform(-1, 1, b)) + 0.3 * np.arange(b)
        self.a = r.uniform(0.3, 2, b)
        self.E, self.nu = lu(r, -0.5, 0.5, b), r.uniform(0, 0.45, b)
        self.th = r.normal(size=(b, 1)) * [1, 1, 0] * (kind != "loads")
        self.c0 = r.normal(size=(b, 3)) * 0.5 * (kind == "all")
        self.P = r.normal(size=6) * 2 * (kind != "restrained")
        self.free = np.full(6, False) if kind == "restrained" else r.random(6) < 0.8
        self.given = np.zeros(6)  # strain and curvature of the directions that are not free
        self.A, self.B, self.mix = lu(r, -1, 0.5, b), lu(r, -1, 1, b), r.uniform(0, 1)
        self.n = r.uniform(-2, 1) if kind == "low n" else r.uniform(1, 9)
        self.m = r.uniform(-2, 12)

    def second(self, load, elastic, creep, damage, **other):
        """The second component, each quantity multiplied as printed, except those in other.
        Prescribed strains are zero, or in other."""
        w = copy.copy(self)
        w.P, w.E = load * self.P, elastic * self.E
        w.th, w.c0 = load / elastic * self.th, load / elastic * self.c0
        w.A, w.B = creep * self.A, damage * self.B
        w.__dict__.update(other)
        return w

    def matrices(self):
        """stress = s0 - R c, from equilibrium, the plane section and the elastic law."""
        b, free = self.b, self.free
        Q, G = np.zeros((3 * b, 3 * b)), np.zeros((3 * b, 6))
        for i, (E, nu) in enumerate(zip(self.E, self.nu, strict=True)):
            plane = np.array([[1, nu, 0], [nu, 1, 0], [0, 0, (1 - nu) / 2]])
            Q[3 * i : 3 * i + 3, 3 * i : 3 * i + 3] = E / (1 - nu**2) * plane
            G[3 * i : 3 * i + 3] = np.hstack([np.eye(3), self.z[i] * np.eye(3)])
        H = (np.repeat(self.a, 3)[:, None] * G).T @ Q  # resultants of the stress Q e
        X = np.zeros((6, 6))
        X[np.ix_(free, free)] = np.linalg.inv((H @ G)[np.ix_(free, free)])
        fixed = np.where(free, 0, self.given)
        g0 = fixed + X @ (self.P - H @ G @ fixed)
        R = Q - Q @ G @ X @ H
        return Q @ G @ g0 - R @ self.th.ravel(), R

    def rates(self, s):
        x, y, q = s.reshape(-1, 3).T
        mises = np.sqrt(x * x - x * y + y * y + 3 * q * q)
        top = (x + y) / 2 + np.sqrt((x - y) ** 2 / 4 + q * q)
        flow = np.stack([x - y / 2, y - x / 2, 3 * q], axis=1)
        h = mises + self.mix * np.maximum(top, 0)
        return (self.A * mises ** (self.n - 1))[:, None] * flow, self.B * h**self.m, mises

    def run(self, T, k=1.0, y=1.0, stop=0.0):
        """Stress, damage and damage rate at T in the wall made of the cast (k, y): it creeps y/k
        times as fast and has y times the ductility. With stop: the time at which the equivalent
        stress of a layer has fallen to that part of its first value, or T."""
        s0, R = self.matrices()
        j = 3 * self.b
        _, first_damage, first = self.rates(s0 - R @ self.c0.ravel())

        def f(t, x):
            c, d, _ = self.rates(s0 - R @ x[:j])
            return np.concatenate([y / k * c.ravel(), d / k])

        def low(t, x):
            return np.min(self.rates(s0 - R @ x[:j])[2] / first) - stop

        low.terminal = True
        x0 = np.concatenate([self.c0.ravel(), np.zeros(self.b)])
        size = np.max(np.abs(s0)) / np.max(self.E)
        atol = np.concatenate([np.full(j, 1e-10 * size), 1e-10 * first_damage * T / k])
        sol = solve_ivp(
            f, (0, T), x0, method="LSODA", rtol=1e-9, atol=atol, events=low if stop else None
        )
        assert sol.success
        if stop:
            return sol.t[-1]
        s = s0 - R @ sol.y[:j, -1]
        return s, sol.y[j:, -1], self.rates(s)[1] / k


def redistribution(w, ref):
    """The printed definition, with the modulus and the creep rate of the first layer."""
    return ref / (w.E[0] * w.A[0] * ref**w.n)


def level_error(w, w2, r, load):
    """Largest relative error of the four printed conclusions for one pair of components."""
    ref = lu(r, -1, 1)  # any positive reference stress
    casts = np.vstack([[1, 1], lu(r, -1.5, 1.5, (3, 2))])
    start = np.max(np.abs(w.matrices()[0]))
    T = lu(r, -2, 1.5) * redistribution(w, start)
    if w.n < 1:  # a layer can lose its stress in a finite time: no solution beyond it
        fast = np.max(casts[:, 1] / casts[:, 0])
        T = min(T, 0.9 * w.run(T * fast, stop=0.05) / fast)
    T2 = T / redistribution(w, ref) * redistribution(w2, load * ref)
    s, D, rate = map(np.array, zip(*[w.run(T, *c) for c in casts], strict=True))
    s2, D2, rate2 = map(np.array, zip(*[w2.run(T2, *c) for c in casts], strict=True))
    weight, weight2 = T * rate / D, T2 * rate2 / D2
    part = r.dirichlet(np.ones(4))  # a joint distribution of k and y on the four casts
    var, var2 = (part @ (np.log(d) - part @ np.log(d)) ** 2 for d in (D, D2))
    return max(
        np.max(np.abs(s2 / load - s)) / start,
        np.max(np.abs(D2 / D / (D2[0] / D[0]) - 1)),  # one number for all casts at a position
        np.max(np.abs(weight2 - weight) / (1 + np.abs(weight))),
        np.max(np.abs(var2 - var) / (1 + var)),
    )


def test_printed_level():
    """45 pairs of walls of 2 to 5 layers, loaded, with thermal and initial creep strains, or
    restrained without load; n -2..9, m -2..12, the four factors over 2 decades, T 0.01 to 30 times
    a redistribution time, 4 casts with k and y over 3 decades; every wall is integrated apart."""
    r = np.random.default_rng(908)
    for i in range(45):
        w = Wall(r, ["loads", "thermal", "all", "restrained", "low n"][i % 5])
        f = lu(r, -1, 1, 4)
        assert level_error(w, w.second(*f), r, f[0]) < 1e-6


def test_printed_level_conditions():
    """3 walls without curvature for each departure from the conditions: thermal strains or initial
    creep strains not multiplied, Poisson's ratio multiplied like the modulus. The conclusions hold
    with prescribed strains multiplied by load / elastic, as printed, and fail with load alone."""
    r = np.random.default_rng(909)
    for _ in range(3):
        w = Wall(r, "all")
        w.n, w.free = r.uniform(3, 7), np.arange(6) < 3  # no curvature: statically indeterminate
        f = (r.uniform(1.5, 3), r.uniform(0.3, 0.6), 1.0, 1.0)
        assert level_error(w, w.second(*f), r, f[0]) < 1e-6
        assert level_error(w, w.second(*f, th=w.th), r, f[0]) > 1e-2
        assert level_error(w, w.second(*f, c0=w.c0), r, f[0]) > 1e-3
        assert level_error(w, w.second(*f, nu=f[1] * w.nu), r, f[0]) > 1e-3
        w.free, w.given = np.full(6, False), r.normal(size=6)
        assert level_error(w, w.second(*f, given=f[0] / f[1] * w.given), r, f[0]) < 1e-6
        assert level_error(w, w.second(*f, given=f[0] * w.given), r, f[0]) > 1e-2
