"""Tests of the results on variance and strength, written from the printed text alone.

The author of these tests had seen neither the Lean statements nor the other tests."""

import numpy as np


def moments(p, u, v=None):
    """Exact covariance of a finite distribution with the weights p."""
    v = u if v is None else v
    return float(np.sum(p * (u - p @ u) * (v - p @ v)))


def joint(rng):
    """Weights and (ln k, ln y) of a finite joint distribution: free, tied, constant, heavy-
    tailed."""
    size = int(rng.integers(1, 9))
    p = rng.dirichlet(np.full(size, rng.choice([0.1, 1.0, 10.0])))
    scale = 10.0 ** rng.uniform(-3, 1, 2)
    if rng.random() < 0.2:
        tail = np.minimum(rng.pareto(2.1, (2, size)), 50.0) * rng.choice([-1, 1], (2, size))
        lk, ly = scale[0] * tail[0] / 10, scale[1] * tail[1] / 10
    else:
        lk, ly = scale[0] * rng.normal(size=size), scale[1] * rng.normal(size=size)
    kind = rng.integers(8)
    if kind == 0:
        ly = np.full(size, rng.normal())
    elif kind == 1:
        lk = np.full(size, rng.normal())
    elif kind == 2:
        ly = rng.normal() * lk
    elif kind == 3:
        ly = lk + rng.normal()
    return p, lk, ly


def curve(rng, low, high):
    """D with ln D piecewise linear in ln t, slopes anywhere in [0, 1], not ordered; 0 and 1
    often."""
    knots = np.sort(rng.uniform(low, high, int(rng.integers(1, 12))))
    slopes = rng.uniform(0, 1, len(knots) + 1)
    pick = rng.random(len(slopes))
    slopes = np.where(pick < 0.3, 0.0, np.where(pick < 0.6, 1.0, slopes))
    start = rng.normal() * 5

    def damage(t):
        u = np.log(np.asarray(t, dtype=float))
        value = start + slopes[0] * (np.minimum(u, knots[0]) - knots[0])
        ends = np.append(knots[1:], np.inf)
        for a, b, s in zip(knots, ends, slopes[1:], strict=True):
            value = value + s * np.clip(u - a, 0, b - a)
        return np.exp(value)

    return damage


def test_variance():
    """Draws finite joint laws of k, y and damage curves with log-slopes in [0, 1] in any order."""
    rng = np.random.default_rng(91)
    worst, above_max = 0.0, 0
    for _ in range(20000):
        p, lk, ly = joint(rng)
        time = np.exp(rng.uniform(-10, 10))
        ages = np.log(time) + ly - lk
        d = curve(rng, ages.min() - 1, ages.max() + 1)
        grid = np.exp(np.linspace(ages.min() - 2, ages.max() + 2, 60))
        assert np.all(d(grid) > 0)
        assert np.all(np.diff(np.log(d(grid))) >= -1e-9)
        assert np.all(np.diff(np.log(d(grid) / grid)) <= 1e-9)
        damage = d(np.exp(ly) / np.exp(lk) * time) / np.exp(ly)
        left = moments(p, np.log(damage))
        vk, vy = moments(p, lk), moments(p, ly)
        assert left <= (vk + vy) * (1 + 1e-9) + 1e-12
        if vk + vy > 1e-9:
            worst = max(worst, left / (vk + vy))
            above_max += left > max(vk, vy) * (1 + 1e-6) + 1e-12
    assert worst > 0.99
    assert above_max, "the larger of the two variances is not a bound"


def test_power():
    """Draws finite joint laws of k, y, any real kappa in [-6, 6] with 0, 1 and 1/2, any c, T >
    0."""
    rng = np.random.default_rng(92)
    nocov = 0
    for _ in range(20000):
        p, lk, ly = joint(rng)
        kappa = float(rng.choice([0.0, 1.0, 0.5, *rng.uniform(-6, 6, 5)]))
        c, time = np.exp(rng.uniform(-10, 10, 2))
        ln_d = np.log(c) + kappa * (np.log(time) + ly - lk) - ly
        vk, vy, cov = moments(p, lk), moments(p, ly), moments(p, lk, ly)
        right = kappa**2 * vk + (1 - kappa) ** 2 * vy + 2 * kappa * (1 - kappa) * cov
        size = kappa**2 * vk + (1 - kappa) ** 2 * vy
        assert abs(moments(p, ln_d) - right) <= 1e-9 * size + 1e-10
        nocov += abs(right - size) > 1e-3 * size + 1e-10
    assert nocov, "the covariance is needed"


def test_power_direct():
    """The same through 1/y D(y T/k) with moderate values, no logarithm rules used."""
    rng = np.random.default_rng(921)
    for _ in range(3000):
        size = int(rng.integers(2, 7))
        p = rng.dirichlet(np.ones(size))
        k, y = np.exp(rng.normal(size=(2, size)))
        kappa, c, time = rng.uniform(-4, 4), np.exp(rng.normal()), np.exp(rng.normal() * 3)
        ln_d = np.log(c * (y * time / k) ** kappa / y)
        vk, vy = moments(p, np.log(k)), moments(p, np.log(y))
        cov = moments(p, np.log(k), np.log(y))
        right = kappa**2 * vk + (1 - kappa) ** 2 * vy + 2 * kappa * (1 - kappa) * cov
        assert abs(moments(p, ln_d) - right) <= 1e-8 * (1 + right)


def forms(la, lb, n, m, tol):
    """Truth of (i), (ii), (iii), each decided by its own words, from ln a_i and ln b_i."""
    count = len(la)
    # (i): unknowns ln A, ln B, ln S_i; a_i = A S_i^-n and b_i = B S_i^m
    rows, rhs = [], []
    for i in range(count):
        for stress in (0.0, 1.0):
            row = np.zeros(count + 2)
            row[0], row[2 + i] = 1.0, -n
            rows.append(row)
            rhs.append(la[i] + n * stress - n * stress)
            row = np.zeros(count + 2)
            row[1], row[2 + i] = 1.0, m
            rows.append(row)
            rhs.append(lb[i] - m * stress + m * stress)
    rows, rhs = np.array(rows), np.array(rhs)
    fit = np.linalg.lstsq(rows, rhs, rcond=None)[0]
    first = np.abs(rows @ fit - rhs).max() < tol
    # (ii): life against creep rate; every cast reaches every creep rate, at one stress
    rates = np.linspace(-8, 8, 9)
    lives = [lb[i] - m * (rates - la[i]) / n for i in range(count)]
    second = np.ptp(np.array(lives), axis=0).max() < tol
    third = np.ptp(lb + m / n * la) < tol
    return first, second, third


def test_strength():
    """Draws 1 to 6 casts, n > 0 in [0.05, 30], any real m with 0 and m < 0; true and false
    cases."""
    rng = np.random.default_rng(93)
    seen = {True: 0, False: 0}
    for _ in range(6000):
        count = int(rng.integers(1, 7))
        n = float(np.exp(rng.uniform(np.log(0.05), np.log(30))))
        m = float(rng.choice([0.0, n, -n, rng.uniform(-12, 12), rng.uniform(0, 12)]))
        ln_s = rng.normal(size=count)
        la = rng.normal() * 3 - n * ln_s
        lb = rng.normal() * 3 + m * ln_s
        case = rng.integers(3)
        if case == 1:
            lb = lb + rng.normal(size=count)
        elif case == 2:
            la[int(rng.integers(count))] += rng.choice([-1, 1]) * rng.uniform(0.5, 2)
        product = np.ptp(lb + m / n * la)
        if 1e-9 < product < 1e-2:
            continue
        # sizes of the misfits of (i) and (ii) differ by bounded factors from that of (iii)
        got = forms(la, lb, n, m, 1e-7)
        assert got[0] == got[1] == got[2], (la, lb, n, m, got)
        seen[got[2]] += 1
    assert min(seen.values()) > 1000


def test_strength_witness():
    """(iii) gives (i) with S_i = (A/a_i)^(1/n), checked on the laws at drawn stresses."""
    rng = np.random.default_rng(931)
    for _ in range(3000):
        n, m = rng.uniform(0.2, 12), rng.uniform(-10, 10)
        count = int(rng.integers(1, 6))
        a = np.exp(rng.normal(size=count))
        product = np.exp(rng.normal())
        b = product / a ** (m / n)
        ref_a = np.exp(rng.normal())
        s = (ref_a / a) ** (1 / n)
        ref_b = product / ref_a ** (m / n)
        for stress in np.exp(rng.uniform(-2, 2, 4)):
            assert np.allclose(a * stress**n, ref_a * (stress / s) ** n, rtol=1e-9)
            assert np.allclose(b * stress**-m, ref_b * (stress / s) ** -m, rtol=1e-9)


def test_testscatter():
    """Draws finite laws of S > 0 and any real n, m with 0, equal and negative values."""
    rng = np.random.default_rng(94)
    for _ in range(20000):
        p, ln_s, _ = joint(rng)
        n = float(rng.choice([0.0, *rng.uniform(-12, 12, 4)]))
        m = float(rng.choice([0.0, n, -n, *rng.uniform(-12, 12, 4)]))
        rate, life = -n * ln_s, m * ln_s
        ductility = rate + life
        if np.abs(ln_s).max() * (abs(n) + abs(m)) < 300:
            s = np.exp(ln_s)
            assert np.allclose(s**-n * s**m, s ** (m - n), rtol=1e-10)
            ductility = np.log(s**-n * s**m)
        dev = moments(p, ln_s) ** 0.5
        for u, factor in ((rate, abs(n)), (life, abs(m)), (ductility, abs(m - n))):
            room = 1e-9 * (abs(n) + abs(m)) * dev + 1e-6
            assert abs(max(moments(p, u), 0.0) ** 0.5 - factor * dev) <= room
