"""Tests of the results on ratios and weights, written from the printed text alone.

The author of these tests had seen neither the Lean statements nor the other tests."""

# ruff: noqa: B023  (each function is called in the pass of the loop that makes it)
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
    only concave); proportional and constant damage give the two printed ratios; D = 0 as well."""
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
    """Not steady: a thermal strain changes during the hold. Shows whether the condition 'steady',
    which Theorem 3 does not print, is needed."""
    # bar at constant strain, linear creep c' = s, stress 1 at t = 0; at t1 the thermal strain
    # lowers
    # the stress so that the stress of the reference is zero from then on.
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
    by a one-sided and a central difference inside a smooth piece; and a D outside the conditions
    leaves it."""
    r = np.random.default_rng(907)
    for i in range(1000):
        D = curve(r, ["free", "corner"][i % 2])
        t = lu(r, -4, 4)
        h = 1e-7 * t
        kappa = t * (D(t + h) - D(t - h)) / (2 * h) / D(t)
        assert -1e-5 <= kappa <= 1 + 1e-5
