"""Tests of the results on the single strength, written from the printed text alone.

The author of these tests had seen neither the Lean statements nor the other tests."""

# ruff: noqa: B023  (each function is called in the pass of the loop that makes it)
import numpy as np
from mpmath import mp, mpf
from scipy.integrate import solve_ivp


def log_concavelike(rng, *, flat=0.2, steep=0.2):
    """ln D as a function of ln t: any curve with every slope in [0, 1], corners included.

    D non-decreasing and D/t non-increasing for t > 0 is exactly this class.
    """
    count = int(rng.integers(1, 12))
    knots = np.sort(rng.uniform(-60, 60, count))
    kinds = rng.random(count + 1)
    slopes = np.where(kinds < flat, 0.0, np.where(kinds > 1 - steep, 1.0, rng.random(count + 1)))
    values = np.concatenate([[0.0], np.cumsum(np.diff(knots) * slopes[1:-1])]) + rng.normal(0, 20)

    def curve(x):
        x = np.asarray(x, dtype=float)
        inner = np.interp(x, knots, values)
        return (
            inner
            + np.minimum(x - knots[0], 0) * slopes[0]
            + np.maximum(x - knots[-1], 0) * slopes[-1]
        )

    return curve


def random_law(rng):
    """Any distribution of ln S with a finite variance: atoms with weights, also a single one."""
    count = int(rng.integers(1, 40))
    spread = 10 ** rng.uniform(-3, 1.3)
    atoms = rng.normal(0, 3) + spread * rng.standard_t(2, count)
    weight = rng.dirichlet(np.full(count, 10 ** rng.uniform(-1, 1)))
    return atoms, weight


def deviation(x, w):
    mean = np.sum(w * x)
    return np.sqrt(np.sum(w * (x - mean) ** 2))


def test_worst():
    """n > 0, any real m, any S, T > 0, D > 0 differentiable at t only, of any slope (also
    falling)."""
    rng = np.random.default_rng(901)
    signs = {1: 0, -1: 0}
    for _ in range(20000):
        n = 10 ** rng.uniform(-2, 2)
        m = rng.choice([0.0, n, rng.normal(0, 3 * n), rng.uniform(0, n)])
        s, time = rng.normal(0, 2), rng.normal(0, 5)
        kappa = rng.choice([0.0, 1.0, 1 - m / n, rng.uniform(0, 1), rng.normal(0, 5)])
        x0, level, rough = time - n * s, rng.normal(0, 5), rng.uniform(0, 3)

        def log_reference(x):
            # differentiable at x0 with slope kappa, and discontinuous everywhere else
            jump = np.where(np.floor(x * 1e6) % 2 == 0, 1.0, -1.0)
            return level + kappa * (x - x0) + rough * jump * (x - x0) ** 2

        def log_damage(s_):
            return (n - m) * s_ + log_reference(time - n * s_)

        h = 1e-6 / max(1.0, n)
        expected = n * (1 - m / n - kappa)
        for step in (h, -h):
            slope = (log_damage(s + step) - log_damage(s)) / step
            scale = 1 + n + abs(m) + abs(n * kappa)
            assert abs(slope - expected) < 1e-3 * scale + rough * n * n * abs(step) * 1.01
            if abs(expected) > 1e-2 * scale:
                change = np.sign(log_damage(s + abs(h)) - log_damage(s))
                assert change == (-1 if kappa > 1 - m / n else 1)
                signs[int(change)] += 1
    assert min(signs.values()) > 1000


def test_scatter():
    """(i) any real n, m, any law of ln S, any D in the class; (ii) n != 0, c > 0, any real
    kappa."""
    rng = np.random.default_rng(902)
    tight = 0
    for _ in range(20000):
        n = rng.choice([0.0, rng.normal(0, 10)], p=[0.05, 0.95])
        m = rng.choice([0.0, n, n * rng.random(), rng.normal(0, 10)])
        atoms, weight = random_law(rng)
        s_s, time = deviation(atoms, weight), rng.normal(0, 10)
        curve = log_concavelike(rng)
        s_d = deviation((n - m) * atoms + curve(time - n * atoms), weight)
        limit = max(abs(m), abs(m - n)) * s_s
        assert s_d <= limit * (1 + 1e-9) + 1e-9
        tight += s_d > 0.99 * limit and limit > 0
    assert tight > 100
    for _ in range(20000):
        n = rng.normal(0, 10)
        m = rng.choice([0.0, n, rng.normal(0, 10)])
        kappa = rng.choice([0.0, 1.0, 1 - m / n, rng.normal(0, 3)])
        atoms, weight = random_law(rng)
        s_s, time, log_c = deviation(atoms, weight), rng.normal(0, 10), rng.normal(0, 10)
        s_d = deviation((n - m) * atoms + log_c + kappa * (time - n * atoms), weight)
        scale = (
            (abs(n) * (1 + abs(kappa)) + abs(m)) * (1 + np.abs(atoms).max())
            + abs(log_c)
            + abs(kappa * time)
        )
        assert abs(s_d - abs(n * (1 - kappa) - m) * s_s) < 1e-7 * scale
        if s_s > 1e-6 * scale:
            zero = abs(kappa - (1 - m / n)) < 1e-12 * (1 + abs(m / n))
            assert (s_d < 1e-9 * scale) == zero or abs(n * (1 - kappa) - m) * s_s < 1e-8 * scale


def test_heldbar():
    """E, A, B, sigma_0, S > 0 over decades, n > 1, m over (0, n - 1); relaxation integrated."""
    rng = np.random.default_rng(903)
    for _ in range(60):
        n = 1 + 10 ** rng.uniform(-1, 1.3)
        m = (n - 1) * rng.uniform(0.02, 0.98)
        young, a, _b, s0 = 10 ** rng.uniform([3, -4, 0, -1], [6, 1, 5, 3])
        a = a * s0**-n  # keep the rate at the start in floating-point range
        rate = (n - 1) * young * a * s0 ** (n - 1)
        end = 10 ** rng.uniform(-1, 8) / rate
        times = np.concatenate([[0], np.geomspace(1e-4, 1, 60) * end])

        def fall(_, u, e=1.0, rate=rate):
            # u = ln(sigma/sigma_0), w = damage / (end * sigma_0^m / B)
            return [-e * rate / (n - 1) * np.exp((n - 1) * u[0]), np.exp(m * u[0]) / end]

        run = solve_ivp(
            fall, (0, end), [0, 0], t_eval=times, method="LSODA", rtol=1e-10, atol=1e-13
        )
        closed = -np.log1p(rate * times) / (n - 1)
        assert np.allclose(run.y[0], closed, atol=1e-6)
        damage = run.y[1][1:]
        assert np.all(np.diff(damage) >= -1e-11)
        assert np.all(np.diff(damage / times[1:]) <= 1e-9 / end)
        # the cast itself, with its own creep rate S^-n and life S^m, against the closed form
        s = rng.uniform(-1, 1) / n
        cast = solve_ivp(
            fall,
            (0, end),
            [0, 0],
            args=(np.exp(-n * s),),
            t_eval=times,
            method="LSODA",
            rtol=1e-10,
            atol=1e-13,
        )
        q, x = 1 - m / (n - 1), 1 + rate * np.exp(-n * s) * times[1:]
        own = np.exp((n - m) * s) * np.expm1(q * np.log(x)) / (rate * q * end)
        assert np.allclose(np.exp(-m * s) * cast.y[1][1:], own, rtol=1e-5, atol=1e-9)
    mp.dps = 60
    for _ in range(300):
        n = mpf(1) + mpf(10) ** rng.uniform(-3, 2.5)
        m = (n - 1) * mpf(rng.choice([rng.uniform(1e-3, 1 - 1e-3), 1e-6, 1 - 1e-6]))
        p = 1 - m / (n - 1)
        strength = mp.exp(rng.normal(0, 2))
        c = mpf(10) ** rng.uniform(-9, 9)  # (n - 1) E A sigma_0^(n - 1)

        def log_damage(s, time):
            """ln of the damage of the cast at time, from the closed form of the relaxed bar.

            The cast itself: rate exp(-n s) times, life exp(m s) times that of the reference.
            """
            x = 1 + c * mp.exp(-n * s) * time
            return mp.log((x**p - 1) / (c * p)) + n * s - m * s

        # far enough that (c t)^-p is 1e-15
        time = mpf(10) ** (15 / p + 5) * strength**n / c
        s = mp.log(strength)
        h = mpf(10) ** -20
        mp.dps = 60 + 0
        slope = (log_damage(s + h, time) - log_damage(s - h, time)) / (2 * h)
        assert abs(slope - m / (n - 1)) < mpf(10) ** -9 * (1 + n), (n, m, slope)
        t = time * strength**-n
        kappa = t * c * (1 + c * t) ** (p - 1) * p / ((1 + c * t) ** p - 1)
        assert abs(kappa - p) < mpf(10) ** -9
        assert abs(n * (1 - m / n - kappa) - slope) < mpf(10) ** -9 * (1 + n)


def test_failure():
    """0 < m < n, 0 < d < 1, any D of the class with D(T) = d, any S and any law of S."""
    rng = np.random.default_rng(904)
    failed, weak, strong = 0, 0, 0
    for _ in range(20000):
        n = 10 ** rng.uniform(-2, 2)
        m = n * rng.choice([rng.random(), 1e-3, 1 - 1e-3])
        time, log_d = rng.normal(0, 10), -(10 ** rng.uniform(-4, 1.5))
        raw = log_concavelike(rng)
        low, high = log_d / m, -log_d / (n - m)
        atoms = rng.choice([low, high], 30) * rng.uniform(0.2, 3, 30)
        weight = rng.dirichlet(np.ones(30))
        damage = (n - m) * atoms + raw(time - n * atoms) - raw(time) + log_d
        tolerance = 1e-9 * (1 + np.abs(n * atoms))
        fails = damage >= tolerance
        outside = (atoms <= low) | (atoms >= high)
        assert not np.any(fails & ~outside)
        assert np.sum(weight[fails]) <= np.sum(weight[outside]) + 1e-12
        failed += fails.sum()
        weak += (fails & (atoms <= low)).sum()
        strong += (fails & (atoms >= high)).sum()
    assert min(weak, strong) > 1000


def test_failure_at_the_limits():
    """The limits are reached: D = d t/T with S = d^(1/m), and D = d with S = d^(-1/(n-m))."""
    n, m, d = 9.7, 7.56, 0.3
    s = np.log(d) / m
    assert abs((n - m) * s + np.log(d) - n * s) < 1e-12
    s = -np.log(d) / (n - m)
    assert abs((n - m) * s + np.log(d)) < 1e-12
