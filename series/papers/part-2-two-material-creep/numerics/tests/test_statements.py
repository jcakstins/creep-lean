"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion."""

import random
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise

import numpy as np
import pytest
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq


def _norton(strength, n):
    """Norton's law with the creep strength A^(-1/n); it is odd, so compression creeps backwards."""
    return lambda stress: np.sign(stress) * (np.abs(stress) / strength) ** n


def _rising(rng, at_zero=None):
    """A continuous law that does not decrease: flat, steep and saturating pieces, no fixed zero."""
    steps = np.exp(rng.uniform(-6, 3, 12)) * (rng.random(12) < 0.7)
    knots = np.sort(np.append(rng.uniform(-4, 4, 12), 0.0))
    values = np.append(0.0, np.cumsum(steps)) - rng.uniform(0, 1) * steps.sum()
    if at_zero is not None:
        values += at_zero - np.interp(0.0, knots, values)
    return lambda stress: np.interp(stress, knots, values)


def _shares(rng, count):
    """Shares of the cross-section from about 1e-3 up; half of the draws do not add up to 1."""
    shares = np.exp(rng.uniform(-6, 0, count))
    return shares / shares.sum() * (1.0 if rng.random() < 0.5 else np.exp(rng.uniform(-1, 1)))


def _dwell(moduli, shares, start, rates, times, damage=None):
    """Stresses of bars in parallel at `times`, from the strain and load equations, one row each.

    The unknowns are the creep strains, and one damage if its rate is given; the change of the total
    strain follows from the load, which does not change.
    """
    weights = shares * moduli / (shares @ moduli)

    def stresses(creep):
        return start + moduli * (weights @ creep - creep)

    def slope(_, state):
        stress = stresses(state[:-1])
        return np.append(rates(stress), damage(stress) if damage else 0.0)

    state = np.zeros(len(start) + 1)
    run = solve_ivp(slope, (0, times[-1]), state, "LSODA", t_eval=times, rtol=1e-10, atol=1e-13)
    assert run.success, run.message
    history = np.array([stresses(creep) for creep in run.y[:-1].T])
    return (history, run.y[-1]) if damage else history


def _each(*laws):
    return lambda stress: np.array([law(one) for law, one in zip(laws, stress, strict=True)])


def test_partner():
    """Draws any continuous non-decreasing laws, moduli, shares and starts. The signed rate of the
    second partner is at least as high in tension, or at most as high in compression, zero stress
    included, and is any rate on the other side of zero."""
    rng = np.random.default_rng(201)
    compared = {1: 0, -1: 0}
    larger = {1: 0.0, -1: 0.0}
    while min(compared.values()) < 60:
        side = rng.choice([1, -1])  # 1: part (i), bar 1 in tension; -1: part (iii), in compression
        moduli, shares = np.exp(rng.uniform(-2, 2, 2)), _shares(rng, 2)
        start = np.array([side * rng.uniform(0, 3), rng.uniform(-4, 4)])
        first, layer = _rising(rng), _rising(rng)
        at_zero = first(0.0) + side * max(rng.uniform(-1, 1), 0)  # equal to it, or already beyond
        fast, free = _rising(rng, at_zero), _rising(rng, at_zero)

        def second(s, side=side, first=first, fast=fast, free=free):
            return side * max(side * first(s), side * fast(s)) if side * s > 0 else free(s)

        times = np.append(0.0, np.geomspace(1e-3, 30, 60))
        one = _dwell(moduli, shares, start, _each(first, layer), times)
        if np.min(side * one[:, 0]) < 0:
            continue  # bar 1 of the first structure leaves tension (compression)
        two = _dwell(moduli, shares, start, _each(second, layer), times)
        gain = side * (two[:, 1] - one[:, 1])
        assert np.min(gain) >= -1e-7
        compared[side] += 1
        larger[side] = max(larger[side], np.max(gain))
    assert min(larger.values()) > 0.5  # the draws do tell the two partners apart

    for _ in range(100):  # part (ii)
        moduli, shares = np.exp(rng.uniform(-2, 2, 2)), _shares(rng, 2)
        steady = np.array([rng.uniform(1e-3, 3), rng.uniform(-4, 4)])
        start_1 = rng.uniform(1e-3, 3)
        start = np.array([start_1, (shares @ steady - shares[0] * start_1) / shares[1]])
        first, layer = _rising(rng), _rising(rng)
        shift = first(steady[0]) - layer(steady[1])
        rates = _each(first, lambda s, law=layer, shift=shift: law(s) + shift)
        history = _dwell(moduli, shares, start, rates, np.linspace(0, 30, 200))
        assert np.min(history[:, 0]) > 0


def test_partner_needs_two_bars():
    """A bulk and a layer in two slices, elastically loaded, rates proportional to stress. A bulk
    that creeps ten times as fast lowers the stress of the first slice, which then follows the
    second."""
    shares, times = np.array([0.8, 0.1, 0.1]), np.array([0.0, 20.0])
    ends = [
        _dwell(np.ones(3), shares, np.ones(3), lambda s, a=a: np.array([a, 1, 1e-3]) * s, times)[-1]
        for a in (1, 10)
    ]
    assert min(end[0] for end in ends) > 0  # the bulk stays in tension
    assert ends[1][1] < 0.1 * ends[0][1]


def _steady_rate(coefficients, shares, load, n):
    """The one rate at which bars with the laws A s^n carry a tensile load, by a search."""

    def excess(log_rate):
        return shares @ np.exp((log_rate - np.log(coefficients)) / n) / load - 1

    alone = np.log(coefficients) + n * np.log(load / shares.sum())  # each bar at the mean stress
    return np.exp(brentq(excess, alone.min() - 1, alone.max() + 1, xtol=1e-13, rtol=1e-14))


def test_norton():
    """Draws one to six bars, exponents from 0.3 to 15, strengths over a factor of 20, any tensile
    load and, for (iii), any start on either side, also with a bar in compression."""
    rng = np.random.default_rng(202)
    for _ in range(300):
        count, n = rng.integers(1, 7), np.exp(rng.uniform(np.log(0.3), np.log(15)))
        shares, load = _shares(rng, count), np.exp(rng.uniform(-3, 3))
        strengths = np.exp(rng.uniform(-1.5, 1.5, count))
        coefficients = strengths**-n
        total = shares @ strengths
        stress = load * strengths / total
        assert shares @ stress == pytest.approx(load)
        np.testing.assert_allclose(coefficients * stress**n, (load / total) ** n, rtol=1e-9)
        # the load rises strictly with the common rate, so the search finds the only steady state
        found = _steady_rate(coefficients, shares, load, n)
        assert found == pytest.approx((load / total) ** n, rel=1e-8)
        thin = shares * np.exp(rng.uniform(-20, 0, count))
        thin /= thin.sum()
        highest = load * strengths / strengths.min()
        assert np.all(load * strengths / (thin @ strengths) <= highest * (1 + 1e-12))

    for _ in range(300):  # (ii)
        moduli, shares = np.exp(rng.uniform(-2, 2, 2)), _shares(rng, 2)
        strengths, load = np.exp(rng.uniform(-1.5, 1.5, 2)), np.exp(rng.uniform(-3, 3))
        ratio = strengths[1] / strengths[0]
        # one strain at the start and no mismatch
        start = moduli * load / (shares @ moduli)
        steady = load * strengths / (shares @ strengths)
        assert (start[1] >= steady[1]) == (ratio <= moduli[1] / moduli[0])
        moduli[1] = ratio * moduli[0]
        level = moduli * load / (shares @ moduli)
        n = rng.uniform(0.5, 10)
        times = np.linspace(0, 20 * (level / moduli / _norton(strengths, n)(level)).max(), 9)
        history = _dwell(moduli, shares, level, lambda s, k=strengths, n=n: _norton(k, n)(s), times)
        np.testing.assert_allclose(history, np.tile(level, (9, 1)), rtol=1e-8)

    for _ in range(300):  # (iii)
        n = np.exp(rng.uniform(np.log(0.3), np.log(15)))
        moduli, shares = np.exp(rng.uniform(-2, 2, 2)), _shares(rng, 2)
        strengths, load = np.exp(rng.uniform(-1.5, 1.5, 2)), np.exp(rng.uniform(-3, 3))
        steady = load * strengths / (shares @ strengths)
        rate = (load / (shares @ strengths)) ** n
        tau = shares[0] / moduli[1] + shares[1] / moduli[0]
        tau *= steady[0] * steady[1] / (n * load * rate)
        side = rng.choice([1, -1])
        reach = np.exp(rng.uniform(-4, 2)) * steady[1]

        def slowness(
            depth,
            n=n,
            moduli=moduli,
            shares=shares,
            steady=steady,
            rate=rate,
            side=side,
        ):
            """dt/d(-ln|u|), with u the distance of bar 2 from its steady-state stress."""
            u = side * np.exp(-depth)
            change = np.array([-u * shares[1] / shares[0], u]) / steady
            ratio = 1 + change
            far = np.sign(ratio) * np.abs(ratio) ** n - 1
            with np.errstate(divide="ignore", invalid="ignore"):
                near = np.expm1(n * np.log1p(change))
            creep = np.where(np.abs(change) < 0.5, near, far) * rate
            # both bars have one total strain rate: s_1'/E_1 + c_1' = s_2'/E_2 + c_2'
            return u * (1 / moduli[1] + shares[1] / (shares[0] * moduli[0])) / (creep[1] - creep[0])

        begin = -np.log(reach)
        near = -np.log(min(steady[1], steady[0] * shares[0] / shares[1])) + 25
        points = np.linspace(begin, near, 12)
        time = sum(
            quad(slowness, a, b, epsabs=0, epsrel=1e-8, limit=200)[0] for a, b in pairwise(points)
        )
        ending = 1e6  # -ln|u| at the end; the slowness is constant once u is tiny
        time += slowness(near) * (ending - near)
        assert ending / time == pytest.approx(1 / tau, rel=1e-3)

    for _ in range(100):  # (iii), a thin layer
        n, load = rng.uniform(0.3, 15), np.exp(rng.uniform(-3, 3))
        moduli, strengths = np.exp(rng.uniform(-2, 2, 2)), np.exp(rng.uniform(-1.5, 1.5, 2))
        for share in (1e-4, 1e-7):
            shares = np.array([1 - share, share])
            steady = load * strengths / (shares @ strengths)
            strain = (shares[0] / moduli[1] + shares[1] / moduli[0]) * steady.prod() / (n * load)
            assert strain == pytest.approx(steady[1] / moduli[1] / n, rel=1e3 * share)


def test_displacement():
    """Draws exponents from 1.02 to 15, any two coefficients, moduli and shares, a tensile start of
    bar 2, any n_1 and m_1 and any positive C. Bar 1 is in compression, where the law is odd."""
    rng = np.random.default_rng(203)
    falls = 0
    for _ in range(200):
        n = 1 + np.exp(rng.uniform(np.log(0.02), np.log(14)))
        moduli, shares = np.exp(rng.uniform(-2, 2, 2)), _shares(rng, 2)
        top = np.exp(rng.uniform(-1, 1))
        start = np.array([-shares[1] / shares[0] * top, top])
        a_1, a_2 = (np.abs(start) * np.exp(rng.uniform(-0.7, 0.7, 2))) ** -n
        n_1, m_1 = rng.uniform(-1, 2), rng.uniform(-6, 12)
        z = 1 + shares[1] * moduli[1] / (shares[0] * moduli[0])

        def effective(a_1, a_2=a_2, shares=shares, n=n):
            return a_2 + a_1 * (shares[1] / shares[0]) ** n

        def damage_rate(rate, stress, n_1=n_1, m_1=m_1):
            return rate / (rate**n_1 * stress**-m_1)

        speed = (n - 1) * moduli[1] / z * effective(a_1) * top ** (n - 1)
        levels = np.linspace(1, 0.05, 25)  # of the start stress, at the instants compared
        times = (levels ** (1 - n) - 1) / speed
        ductility = damage_rate(a_2 * top**n, top) / speed * np.exp(rng.uniform(-1, 1))

        def follow(a_1, a_2=a_2, n=n, setting=(moduli, shares, start), times=times, c=ductility):
            return _dwell(
                *setting,
                lambda s: np.array([a_1, a_2]) * np.sign(s) * np.abs(s) ** n,
                times,
                lambda s: damage_rate(a_2 * s[1] ** n, s[1]) / c,
            )

        history, damage = follow(a_1)
        a_eff = effective(a_1)
        closed = (top ** (1 - n) + (n - 1) * moduli[1] * a_eff / z * times) ** (-1 / (n - 1))
        np.testing.assert_allclose(history[:, 1], closed, rtol=1e-5)
        assert np.all(history[:, 0] < 0)

        def point(level, a=a_eff, top=top, n=n, z=z, e=moduli[1], c=ductility):
            """Damage of the single point per fall of its stress, dt = -Z ds / (E_2 A_eff s^n)."""
            s = level * top
            return damage_rate(a * s**n, s) / c * z * top / (e * a * s**n)

        alone = [quad(point, level, 1, epsabs=0, epsrel=1e-10)[0] for level in levels]
        factor = (a_2 / a_eff) ** (1 - n_1)
        np.testing.assert_allclose(damage, factor * np.array(alone), rtol=1e-5)

        if n * (1 - n_1) + m_1 > 0:
            faster = a_1 * (1 + np.exp(rng.uniform(-3, 2)))
            _, lower = follow(faster)
            assert np.all(lower <= damage * (1 + 1e-7))
            falls += lower[-1] < 0.99 * damage[-1]
    assert falls > 50


def test_displacement_needs_the_odd_law():
    """Two equal bars with n = 2 and no load: with A_eff = 2 the closed form halves the stress. It
    is wrong for metal that does not creep in compression, or creeps at the square of the stress."""
    ones, start, times = np.ones(2), np.array([-1.0, 1.0]), np.array([0.0, 1.0])
    laws = {
        "odd": lambda s: np.sign(s) * s**2,
        "none in compression": lambda s: np.where(s > 0, s**2, 0),
        "even": lambda s: s**2,
    }
    ends = [_dwell(ones, ones / 2, start, law, times)[-1, 1] for law in laws.values()]
    assert ends == pytest.approx([1 / 2, 2 / 3, 1])


def test_uniform_equivalent():
    """Draws one to eight slices beside none to three other bars, exponents from 0.2 to 15 and any
    tensile load; the steady states come from a search for the common rate."""
    rng = np.random.default_rng(204)
    for _ in range(400):
        slices, others = rng.integers(1, 9), rng.integers(0, 4)
        n = np.exp(rng.uniform(np.log(0.2), np.log(15)))
        shares, load = _shares(rng, slices + others), np.exp(rng.uniform(-3, 3))
        strengths = np.exp(rng.uniform(-1.5, 1.5, slices + others))
        coefficients = strengths**-n
        layer, rest = np.arange(slices), np.arange(slices, slices + others)
        share = shares[layer].sum()

        def steady(
            coefficient,
            share=share,
            shares=shares,
            rest=rest,
            load=load,
            n=n,
            a=coefficients,
        ):
            """Rate and stresses with the layer as one bar of this creep coefficient."""
            a, widths = np.append(coefficient, a[rest]), np.append(share, shares[rest])
            rate = _steady_rate(a, widths, load, n)
            return rate, (rate / a) ** (1 / n)

        rate = _steady_rate(coefficients, shares, load, n)
        stress = (rate / coefficients) ** (1 / n)
        mean = np.average(strengths[layer], weights=shares[layer])
        same, uniform = steady(mean**-n)
        assert same == pytest.approx(rate, rel=1e-8)
        np.testing.assert_allclose(uniform[1:], stress[rest], rtol=1e-8)
        assert share * uniform[0] == pytest.approx(shares[layer] @ stress[layer], rel=1e-8)
        np.testing.assert_allclose(stress[layer], strengths[layer] / mean * uniform[0], rtol=1e-8)

        by_coefficient = np.average(coefficients[layer], weights=shares[layer])
        by_reduction = 1 / np.average(1 / coefficients[layer], weights=shares[layer])
        assert by_coefficient ** (-1 / n) <= mean * (1 + 1e-9)
        assert steady(by_coefficient)[0] >= rate * (1 - 1e-8)
        if n >= 1:
            assert mean <= by_reduction ** (-1 / n) * (1 + 1e-9)
            assert steady(by_reduction)[0] <= rate * (1 + 1e-8)


def test_uniform_equivalent_needs_the_steady_state():
    """Before the steady state the bulk carries another stress beside the uniform layer."""
    shares, strengths, times = np.array([0.8, 0.1, 0.1]), np.array([1, 2, 0.5]), np.array([0, 0.1])
    slices = _dwell(np.ones(3), shares, np.ones(3), _norton(strengths, 5), times)
    uniform = np.array([1, 1.25])
    one = _dwell(np.ones(2), np.array([0.8, 0.2]), np.ones(2), _norton(uniform, 5), times)
    assert slices[-1, 0] > 1.03
    assert one[-1, 0] < 0.99


def _allowance(moduli, shares, load, tau, rho):
    """Start and steady stresses that carry the load in the ratios tau and rho, and Z ds_2 / E_2."""
    start, steady = (np.linalg.solve([shares, [-ratio, 1]], [load, 0]) for ratio in (tau, rho))
    z = 1 + shares[1] * moduli[1] / (shares[0] * moduli[0])
    return start, steady, z * (start[1] - steady[1]) / moduli[1]


def test_layer():
    """Draws two bars with any strengths, moduli and tensile load, and shares that add up to 1 for
    (i). For (ii) draws any shares, any rho > 0 and any tau with phi_1 + phi_2 tau > 0, negative
    ones too."""
    rng = np.random.default_rng(205)
    for _ in range(400):
        n, load = np.exp(rng.uniform(np.log(0.3), np.log(15))), np.exp(rng.uniform(-3, 3))
        shares, strengths = _shares(rng, 2), np.exp(rng.uniform(-1.5, 1.5, 2))
        shares /= shares.sum()
        rho = strengths[1] / strengths[0]
        reduction = (shares[0] + shares[1] * rho) ** n
        rate = _steady_rate(strengths**-n, shares, load, n)
        assert (load / strengths[0]) ** n / rate == pytest.approx(reduction, rel=1e-8)
        implied = (reduction ** (1 / n) - 1) / shares[1]
        assert rho - 1 == pytest.approx(implied, abs=1e-9 / shares[1])
        assert ((load / strengths[0]) ** n > rate) == (rho > 1)

    for _ in range(400):
        load = np.exp(rng.uniform(-3, 3))
        moduli, shares = np.exp(rng.uniform(-2, 2, 2)), _shares(rng, 2)
        lowest = -shares[0] / shares[1]
        tau = rng.uniform(max(lowest, -5) * 0.99, 5)
        rho = np.exp(rng.uniform(-1.5, 1.5))
        start, steady, allowance = _allowance(moduli, shares, load, tau, rho)
        assert start[0] == pytest.approx(load / (shares[0] + shares[1] * tau))
        assert steady[0] == pytest.approx(load / (shares[0] + shares[1] * rho))
        z = 1 + shares[1] * moduli[1] / (shares[0] * moduli[0])
        formula = z * load * shares[0] * (tau - rho) / moduli[1]
        formula /= (shares[0] + shares[1] * tau) * (shares[0] + shares[1] * rho)
        assert allowance == pytest.approx(formula, rel=1e-6)
        assert np.sign(allowance) == np.sign(tau - rho)
        for thin in (1e-5, 1e-8):
            _, _, exact = _allowance(moduli, np.array([1 - thin, thin]), load, tau, rho)
            estimate = load * (tau - rho) / moduli[1]
            assert exact == pytest.approx(estimate, abs=1e3 * thin * load / moduli[1])


def test_layer_needs_a_tensile_load():
    """Under a compressive load the allowance has the opposite sign of tau - rho."""
    _, _, allowance = _allowance(np.ones(2), np.ones(2) / 2, -1, tau=2, rho=1)
    assert allowance == pytest.approx(-2 / 3)


def _over_strains(moduli, shares, load, start, steady, n):
    """Elastic over-strains, and the energy bound (n + 2) S."""
    q = (start - steady) / moduli
    return q, (n + 2) * (shares * moduli @ q**2) / (2 * load)


def test_energy():
    """Draws two to six bars with any non-decreasing laws that share a steady state and any start
    for (i) and (ii), also with laws that jump and with one bar cut into slices; any stresses in
    equilibrium and a load of either sign for (iii); two bars of Norton's law under any tensile
    load for (iv) and (v)."""
    exact = random.Random(206)
    for _ in range(300):  # (i), (ii), in fractions
        dwell = _draw_dwell(exact, exact.randint(2, 6))
        bars = list(zip(dwell.modulus, dwell.share, dwell.steady, strict=True))
        # the stresses are straight lines between two nodes, so the energy is a parabola there
        points = [dwell.nodes[0][1]]
        for (_, s, _), (_, later, _) in pairwise(dwell.nodes):
            points += [
                [a + part * (b - a) for a, b in zip(s, later, strict=True)]
                for part in (Fraction(1, 2), Fraction(99, 100), 1)
            ]
        energy = [
            sum(p * (one - s) ** 2 / (2 * e) for (e, p, s), one in zip(bars, at, strict=True))
            for at in points
        ]
        assert all(later <= before for before, later in pairwise(energy))
        for at in points:
            for (e, p, s), one in zip(bars, at, strict=True):
                assert (one - s) ** 2 <= 2 * e * energy[0] / p
    rng = np.random.default_rng(206)
    for _ in range(60):  # (i), (ii)
        count = rng.integers(2, 7)
        moduli, shares = np.exp(rng.uniform(-2, 2, count)), _shares(rng, count)
        steady, start = rng.uniform(-3, 3, count), rng.uniform(-3, 3, count)
        start += shares @ (steady - start) / shares.sum()  # both carry one load
        laws = [_rising(rng) for _ in range(count)]
        offsets = [law(one) for law, one in zip(laws, steady, strict=True)]
        times = np.append(0, np.geomspace(1e-3, 30, 80))
        history = _dwell(
            moduli,
            shares,
            start,
            lambda s, laws=laws, offsets=offsets: _each(*laws)(s) - offsets,
            times,
        )
        away = history - steady
        energy = away**2 @ (shares / moduli) / 2
        assert np.max(np.diff(energy)) <= 1e-8
        q = (start - steady) / moduli
        whole = shares * moduli @ q**2 / 2
        bound = np.sqrt(2 * moduli * whole / shares)
        assert np.all(np.abs(away) <= bound * (1 + 1e-8))
        if count == 2:
            z = 1 + shares[1] * moduli[1] / (shares[0] * moduli[0])
            assert bound[1] == pytest.approx(np.sqrt(z) * moduli[1] * abs(q[1]), rel=1e-6)
            # both terms of the energy, from any start: the bound of the one-way movement
            two = shares[1] * z * away[:, 1] ** 2 / (2 * moduli[1])
            assert energy == pytest.approx(two, rel=1e-6, abs=1e-9)
            assert whole == pytest.approx(shares[1] * moduli[1] * z * q[1] ** 2 / 2)
            assert np.all(np.abs(away[:, 1]) <= moduli[1] * abs(q[1]) * (1 + 1e-8))
        # the last bar in 100 slices: U_0 is the same, and the bound of a slice is 10 times as high
        cut = np.append(np.arange(count - 1), np.full(100, count - 1))
        parts = np.append(shares[:-1], np.full(100, shares[-1] / 100))
        energy = parts * moduli[cut] @ q[cut] ** 2 / 2
        assert energy == pytest.approx(whole)
        assert np.sqrt(2 * moduli[-1] * energy / parts[-1]) == pytest.approx(10 * bound[-1])

    for _ in range(300):  # (iii)
        count, load = rng.integers(2, 7), rng.choice([1, -1]) * np.exp(rng.uniform(-3, 3))
        moduli, shares = np.exp(rng.uniform(-2, 2, count)), _shares(rng, count)
        start = moduli * load / (shares @ moduli)
        steady = load * rng.uniform(-3, 3, count)
        steady += (load - shares @ steady) / shares.sum()
        q = (start - steady) / moduli
        s = shares * moduli @ q**2 / (2 * load)
        gain = steady**2 @ (shares / moduli) / 2 - start**2 @ (shares / moduli) / 2
        assert gain == pytest.approx(load * s, rel=1e-7)
        assert gain == pytest.approx(shares * moduli @ q**2 / 2, rel=1e-7)

    seen = {True: 0, False: 0}
    for _ in range(600):  # (iv), (v)
        n, load = np.exp(rng.uniform(np.log(0.3), np.log(15))), np.exp(rng.uniform(-3, 3))
        moduli, strengths = np.exp(rng.uniform(-2, 2, 2)), np.exp(rng.uniform(-1.5, 1.5, 2))
        for shares in (_shares(rng, 2), np.array([1 - 1e-7, 1e-7])):
            start = moduli * load / (shares @ moduli)
            steady = strengths * load / (shares @ strengths)
            q, theirs = _over_strains(moduli, shares, load, start, steady, n)
            if start[1] > steady[1]:
                more = start[1] - steady[1] > 2 * start[1] / (n + 2)
                assert (-q.min() < theirs) == more
                seen[bool(more)] += 1
            else:
                z = 1 + shares[1] * moduli[1] / (shares[0] * moduli[0])
                factor = (n + 2) * shares[1] * z * (steady[1] - start[1]) / (2 * load)
                assert theirs == pytest.approx(factor * -q.min(), rel=1e-7)
                assert shares[1] > 1e-7 or factor < 1e-3
    assert min(seen.values()) > 50


def test_energy_needs_a_tensile_load():
    """The layer sheds a third of its start stress, more than 2 / 7. (iv) holds in tension; in
    compression S is negative and it does not."""
    halves, strengths, n = np.ones(2) / 2, np.array([1, 0.5]), 5
    for load in (1, -1):
        start, steady = load * np.ones(2), load * strengths / (halves @ strengths)
        assert (start[1] - steady[1]) / start[1] == pytest.approx(1 / 3)
        q, theirs = _over_strains(np.ones(2), halves, load, start, steady, n)
        assert (-q.min() < theirs) == (load > 0)


def test_energy_needs_norton_creep():
    """With a layer whose rate stops rising at the stress 1/2, beside a bulk with the rate s, the
    factor of (v) stays at (n + 2) / 4 however thin the layer is."""
    for share in (1e-1, 1e-3, 1e-5):
        shares = np.array([1 - share, share])
        steady = np.array([0.5, (1 - shares[0] / 2) / share])  # both rates are 1/2
        q, theirs = _over_strains(np.ones(2), shares, 1, np.ones(2), steady, n=5)
        assert theirs / -q.min() == pytest.approx(7 / 4)


# Exact dwells. With creep laws that are staircases every rate is constant between two jumps, so a
# solution of the bar model is a chain of straight lines and is found in fractions, without error.


@dataclass(frozen=True)
class _Staircase:
    """A creep law that is constant between jumps; `at[k]` is its value at the stress `jumps[k]`."""

    jumps: tuple[Fraction, ...]
    levels: tuple[Fraction, ...]
    at: tuple[Fraction, ...]

    def __call__(self, stress):
        k = bisect_left(self.jumps, stress)
        on_a_jump = k < len(self.jumps) and self.jumps[k] == stress
        return self.at[k] if on_a_jump else self.levels[k]

    def beside(self, stress, way):
        """The value just above (`way > 0`) or just below the stress."""
        return self.levels[(bisect_right if way > 0 else bisect_left)(self.jumps, stress)]

    def next_jump(self, stress, way):
        if way > 0:
            k = bisect_right(self.jumps, stress)
            return self.jumps[k] if k < len(self.jumps) else None
        k = bisect_left(self.jumps, stress)
        return self.jumps[k - 1] if k else None


def _draw_size(rng, low, high):
    """A positive fraction, spread evenly over the powers of ten from `low` to `high`."""
    return rng.randint(1, 99) * Fraction(10) ** rng.randint(low, high)


def _draw_staircase(rng, stress, rate, way):
    """A non-decreasing staircase, of any sign, that takes the value `rate` at `stress`. At its
    jumps it has mostly the value of the side to which the stress moves, up if `way > 0`."""
    below = sorted({stress - rng.randint(1, 150) for _ in range(rng.randint(0, 9))})
    above = sorted({stress + rng.randint(1, 150) for _ in range(rng.randint(0, 9))})
    left, right = [rate], [rate]
    if rng.random() < 0.5:  # the law jumps at the stress itself
        below.append(stress)
        left = [rate - rng.choice((0, 1)) * _draw_size(rng, -4, 1)]
        right = [rate + rng.choice((0, 1)) * _draw_size(rng, -4, 1)]
    while len(left) < len(below) + (not (below and below[-1] == stress)):
        left.insert(0, left[0] - rng.choice((0, 1, 1)) * _draw_size(rng, -4, 1))
    while len(right) < len(above) + 1:
        right.append(right[-1] + rng.choice((0, 1, 1)) * _draw_size(rng, -4, 1))
    jumps = (*below, *above)
    levels = (*left, *right) if below and below[-1] == stress else (*left, *right[1:])
    side = rng.choice((0, 1, None)) if rng.random() < 0.15 else int(way > 0)
    at = []
    for k, jump in enumerate(jumps):
        share = rng.choice((Fraction(0), Fraction(1), Fraction(1, 3))) if side is None else side
        value = levels[k] + share * (levels[k + 1] - levels[k])
        at.append(rate if jump == stress else value)
    return _Staircase(jumps, levels, tuple(at))


def _march(laws, start, velocity, end=Fraction(10) ** 15):
    """The nodes (time, stresses, creep strains) of a solution, or None where it has no right
    derivative that obeys the laws. `velocity` gives the stress rates from the creep rates."""
    time, stress, creep = Fraction(0), list(start), [Fraction(0)] * len(laws)
    nodes = [(time, tuple(stress), tuple(creep))]
    for _ in range(100):
        rate = [law(s) for law, s in zip(laws, stress, strict=True)]
        speed = velocity(rate)
        steps = [end - time]
        for law, s, r, v in zip(laws, stress, rate, speed, strict=True):
            if v == 0:
                continue
            if law.beside(s, v) != r:
                return None
            jump = law.next_jump(s, v)
            if jump is not None:
                steps.append((jump - s) / v)
        step = min(steps)
        time += step
        stress = [s + v * step for s, v in zip(stress, speed, strict=True)]
        creep = [c + r * step for c, r in zip(creep, rate, strict=True)]
        nodes.append((time, tuple(stress), tuple(creep)))
        if time == end:
            return nodes
    return None


def _bars_velocity(modulus, share):
    """The stress rates of bars with one total strain and a constant load."""
    stiffness = sum(e * p for e, p in zip(modulus, share, strict=True))

    def velocity(rate):
        strain = sum(e * p * r for e, p, r in zip(modulus, share, rate, strict=True)) / stiffness
        return [e * (strain - r) for e, r in zip(modulus, rate, strict=True)]

    return velocity


@dataclass(frozen=True)
class _Dwell:
    """Bars in parallel under a constant load, with their steady state and an exact solution."""

    modulus: list[Fraction]
    share: list[Fraction]
    laws: list[_Staircase]
    steady: list[Fraction]
    steady_rate: Fraction
    nodes: list


def _draw_dwell(rng, count):
    """Any moduli, shares, load, mismatch strains and non-decreasing laws with a steady state."""
    while True:
        modulus = [_draw_size(rng, -1, 4) for _ in range(count)]
        share = [_draw_size(rng, -5, 0) for _ in range(count)]
        if rng.random() < 0.7:
            share = [p / sum(share) for p in share]
        steady = [Fraction(rng.randint(-200, 200)) for _ in range(count)]
        steady_rate = rng.choice((-1, 0, 1, 1)) * _draw_size(rng, -4, 1)
        # any start with the same load: the mismatch strains are free
        gap = [Fraction(rng.randint(-200, 200)) * (rng.random() < 0.9) for _ in range(count)]
        if count == 1:
            gap = [Fraction(0)]
        else:
            k = max(range(count), key=lambda i: share[i])
            others = sum(share[i] * gap[i] for i in range(count) if i != k)
            gap[k] = -others / share[k]
        start = [s + d for s, d in zip(steady, gap, strict=True)]
        laws = [_draw_staircase(rng, s, steady_rate, -d) for s, d in zip(steady, gap, strict=True)]
        nodes = _march(laws, start, _bars_velocity(modulus, share))
        if nodes is not None:
            return _Dwell(modulus, share, laws, steady, steady_rate, nodes)


def _draw_shedding_pair(rng):
    """Two bars, of which bar 2 starts at or above its steady-state stress."""
    while True:
        dwell = _draw_dwell(rng, 2)
        if dwell.nodes[0][1][1] >= dwell.steady[1]:
            return dwell


def _follow_up(dwell):
    (e1, e2), (p1, p2) = dwell.modulus, dwell.share
    return 1 + p2 * e2 / (p1 * e1)


def test_comparison():
    """Draws v as any chain of parabolas and u - v as another with u(0) <= v(0), and throws away
    each piece on which u - v is positive at some instant at which it rises."""
    rng = random.Random(201)
    touched = 0
    for _ in range(4000):
        gap = -rng.choice((0, 1, 1)) * _draw_size(rng, -2, 1)
        for _ in range(12):
            length = _draw_size(rng, -2, 0)
            while True:
                slope = rng.choice((-1, 0, 1)) * _draw_size(rng, -2, 2)
                bend = rng.choice((-1, 0, 1)) * _draw_size(rng, -2, 2)
                if rng.random() < 0.3 and gap < 0:  # just touches zero, at the end or inside
                    reach = length * Fraction(rng.randint(1, 4), 4)
                    slope, bend = -2 * gap / reach, gap / reach**2
                # u - v rises where slope + 2 bend x > 0; there it is highest at the end of the rise
                rise_end = length
                if bend < 0:
                    rise_end = min(length, max(-slope / (2 * bend), Fraction(0)))
                rises = slope > 0 or slope + 2 * bend * length > 0
                if not rises or gap + slope * rise_end + bend * rise_end**2 <= 0:
                    break
            touched += rises and gap + slope * rise_end + bend * rise_end**2 == 0
            for part in range(1, 5):
                x = length * Fraction(part, 4)
                assert gap + slope * x + bend * x**2 <= 0
            gap += slope * length + bend * length**2
    assert touched > 1000


def test_reduction():
    """Draws two bars with any moduli, shares, load, start and non-decreasing staircase laws, each
    pair again with the law of bar 1 raised or lowered until mostly no steady state exists; the
    solution comes from the total strain, not from the reduced equation."""
    rng = random.Random(202)
    without = 0
    for _ in range(1500):
        dwell = _draw_dwell(rng, 2)
        (first, f2), (p1, p2), e2 = dwell.laws, dwell.share, dwell.modulus[1]
        z = _follow_up(dwell)
        start = dwell.nodes[0][1]
        load = p1 * start[0] + p2 * start[1]
        lift = (1 if start[0] > dwell.steady[0] else -1) * _draw_size(rng, -2, 2)
        levels, at = (tuple(value + lift for value in part) for part in (first.levels, first.at))
        moved = _Staircase(first.jumps, levels, at)
        again = _march((moved, f2), start, _bars_velocity(dwell.modulus, dwell.share))
        for f1, nodes in ((first, dwell.nodes), (moved, again)):
            if nodes is None:
                continue  # the moved law has no solution with a right derivative
            without += f1.levels[-1] < f2.levels[0] or f1.levels[0] > f2.levels[-1]
            for (t0, s, _), (t1, later, _) in pairwise(nodes):
                slope = (later[1] - s[1]) / (t1 - t0)
                assert slope == -e2 / z * (f2(s[1]) - f1((load - p2 * s[1]) / p1))
            for _, s, c in nodes:
                assert s[1] == start[1] - e2 / z * (c[1] - c[0])
    assert without > 200


def _draw_excess(rng, stress, *, strict):
    """The excess of a continuous creep law over its value at `stress`, which is free: a power, a
    sinh or, unless strict, a law with a flat or a constant."""
    size, scale = 10 ** rng.uniform(-3, 1), 10 ** rng.uniform(1.3, 2.5)
    kind = rng.choice(("power", "sinh") if strict else ("power", "sinh", "flat", "none"))
    n = rng.uniform(1, 9)
    centre = rng.choice((0.0, stress, rng.uniform(-200, 200)))

    def shape(s):
        x = (s - centre) / scale
        if kind == "power":
            return size * np.sign(x) * abs(x) ** n
        if kind == "sinh":
            return size * np.sinh(x)
        if kind == "flat":
            return size * (max(x - 0.5, 0) ** n - max(-x - 0.5, 0) ** n)
        return 0.0

    return lambda s: shape(s) - shape(stress)


def test_one_way():
    """Draws two bars as above from either side of the steady state, and for the dwell without end
    smooth laws, strictly increasing for the bar that starts above its steady state."""
    rng = random.Random(203)
    for _ in range(1500):
        dwell = _draw_dwell(rng, 2)
        start = dwell.nodes[0][1]
        shed = 1 if start[1] >= dwell.steady[1] else 0
        gain = 1 - shed
        for (_, s, _), (_, later, _) in pairwise(dwell.nodes):
            assert dwell.steady[shed] <= later[shed] <= s[shed] <= start[shed]
            assert s[gain] <= later[gain] <= dwell.steady[gain]
    for _ in range(150):
        e1, e2 = (10 ** rng.uniform(0, 5) for _ in range(2))
        p2 = 10 ** rng.uniform(-4, -0.01)
        p1 = rng.choice((1 - p2, p2 * 10 ** rng.uniform(-0.5, 3)))  # or no whole section
        steady1, steady2 = (rng.uniform(-200, 200) for _ in range(2))
        gap = 10 ** rng.uniform(-1, 2.3) * rng.choice((-1, 1))
        f1 = _draw_excess(rng, steady1, strict=gap < 0)
        f2 = _draw_excess(rng, steady2, strict=gap > 0)
        compliance = 1 / e2 + p2 / (p1 * e1)

        def fall(y, f1=f1, f2=f2, s1=steady1, s2=steady2, gap=gap, ratio=p2 / p1, k=compliance):
            """The rate of y = (sigma_2 - sigma_2^*) / gap from the derivative of the model."""
            return (f1(s1 - ratio * gap * y) - f2(s2 + gap * y)) / (k * gap)

        unit = -1 / fall(1.0)

        def arrived(_x, y):
            return y[0] - 0.02

        arrived.terminal = True
        found = solve_ivp(  # in the logarithm of time
            lambda x, y, fall=fall, unit=unit: [fall(y[0]) * unit * np.exp(x)],
            (-12, 200),
            [1.0],
            method="LSODA",
            events=arrived,
            rtol=1e-8,
            atol=1e-10,
        )
        assert found.status == 1, "the stress stays away from its steady state"
        assert np.all(np.diff(found.y[0]) <= 1e-9)


def test_strain_bound():
    """Draws two bars as above with bar 2 at or above its steady-state stress at the start, and any
    positive creep strain that a bar reaches when the steady rate is positive."""
    rng = random.Random(204)
    reached = 0
    for _ in range(1500):
        dwell = _draw_shedding_pair(rng)
        z, e2, rate = _follow_up(dwell), dwell.modulus[1], dwell.steady_rate
        start2 = dwell.nodes[0][1][1]
        most = z * (start2 - dwell.steady[1]) / e2
        for t, s, (c1, c2) in dwell.nodes:
            a = z / e2 * (start2 - s[1])
            assert rate * t <= c2 <= rate * t + a
            assert rate * t - a <= c1 <= rate * t
            assert abs(c1 - rate * t) <= most
            assert abs(c2 - rate * t) <= most
        if rate <= 0:
            continue
        for (t0, _, c), (t1, _, later) in pairwise(dwell.nodes):
            for bar, (low, high) in ((1, (-1, 0)), (0, (0, 1))):
                top = max(c[bar], later[bar])
                if top <= 0 or c[bar] == later[bar]:
                    continue
                strain = max(c[bar] + (later[bar] - c[bar]) * Fraction(rng.randint(0, 8), 8), 0)
                if strain == 0:
                    continue
                t = t0 + (t1 - t0) * (strain - c[bar]) / (later[bar] - c[bar])
                ratio = t / (strain / rate)
                assert 1 + low * most / strain <= ratio <= 1 + high * most / strain
                reached += 1
    assert reached > 1000


def test_many_bars():
    """Draws one to six bars with any moduli, shares, load, start and non-decreasing staircase laws,
    solved exactly, each bar then cut into slices of any share, and two to eight bars with
    continuous laws, to the error of the solver."""
    rng = random.Random(205)
    for _ in range(600):
        dwell = _draw_dwell(rng, rng.randint(1, 6))
        start = dwell.nodes[0][1]
        q = [(a - b) / e for a, b, e in zip(start, dwell.steady, dwell.modulus, strict=True)]
        for t, s, c in dwell.nodes:
            strains = {
                (now - then) / e + ci
                for now, then, e, ci in zip(s, start, dwell.modulus, c, strict=True)
            }
            assert len(strains) == 1  # the solution keeps one total strain
            extra = strains.pop() - dwell.steady_rate * t
            assert -max(q) <= extra <= -min(q)
            for i, ci in enumerate(c):
                assert q[i] - max(q) <= ci - dwell.steady_rate * t <= q[i] - min(q)
                assert abs(s[i] - dwell.steady[i]) <= dwell.modulus[i] * (max(q) - min(q))
        # the slices start from the load and the mismatch strains of their bars, and creep alone
        bar = [i for i in range(len(q)) for _ in range(rng.randint(1, 3))]
        cut = [_draw_size(rng, -6, 0) for _ in bar]
        whole = [sum(p for p, i in zip(cut, bar, strict=True) if i == k) for k in range(len(q))]
        share = [dwell.share[i] * p / whole[i] for i, p in zip(bar, cut, strict=True)]
        modulus = [dwell.modulus[i] for i in bar]
        mismatch = [-start[i] / dwell.modulus[i] for i in bar]
        load = sum(p * s for p, s in zip(dwell.share, start, strict=True))
        weights = [p * e for p, e in zip(share, modulus, strict=True)]
        strain = load + sum(w * m for w, m in zip(weights, mismatch, strict=True))
        strain /= sum(weights)
        first = [e * (strain - m) for e, m in zip(modulus, mismatch, strict=True)]
        steady = [dwell.steady[i] for i in bar]
        assert sum(p * s for p, s in zip(share, steady, strict=True)) == load
        sliced = [(a - b) / e for a, b, e in zip(first, steady, modulus, strict=True)]
        assert (max(sliced), min(sliced)) == (max(q), min(q))
        nodes = _march([dwell.laws[i] for i in bar], first, _bars_velocity(modulus, share))
        assert [node[2] for node in nodes] == [tuple(n[2][i] for i in bar) for n in dwell.nodes]
    for _ in range(30):
        count = rng.randint(2, 8)
        modulus = np.array([10 ** rng.uniform(2, 5) for _ in range(count)])
        share = np.array([10 ** rng.uniform(-3, 0) for _ in range(count)])
        steady = np.array([rng.uniform(-200, 200) for _ in range(count)])
        laws = [_draw_excess(rng, s, strict=False) for s in steady]
        gap = np.array([rng.uniform(-150, 150) for _ in range(count)])
        q = (gap - share @ gap / sum(share)) / modulus
        spread = np.ptp(q)

        def excess(y, laws=laws, q=q, e=modulus, p=share, s=steady, spread=spread):
            """The creep rates less the steady rate, from y_i = (c_i - steady rate t) / spread."""
            over = q - spread * y
            over -= p @ (e * over) / (p @ e)  # the total strain carries the load
            return np.array([f(v) for f, v in zip(laws, s + e * over, strict=True)]) / spread

        unit = 1 / max(np.abs(excess(np.zeros(count))).max(), 1e-12)
        found = solve_ivp(  # in the logarithm of time
            lambda x, y, excess=excess, unit=unit: excess(y) * unit * np.exp(x),
            (-9, 6),
            np.zeros(count),
            method="Radau",
            rtol=1e-6,
            atol=1e-8,
        )
        assert found.success
        for y in found.y.T:
            extra = -(share @ (modulus * (q - spread * y))) / (share @ modulus)
            assert np.all(q - max(q) - 1e-4 * spread <= spread * y)
            assert np.all(spread * y <= q - min(q) + 1e-4 * spread)
            assert -max(q) - 1e-4 * spread <= extra <= -min(q) + 1e-4 * spread
            assert np.all(abs(q - spread * y + extra) <= spread * (1 + 1e-4))


def _value_at(nodes, time):
    """The stress and the creep strain of the last bar in a chain of nodes, at any time."""
    k = min(bisect_right(nodes, time, key=lambda node: node[0]), len(nodes) - 1)
    (t0, s, c), (t1, s_later, c_later) = nodes[k - 1], nodes[k]
    part = (time - t0) / (t1 - t0)
    return s[-1] + (s_later[-1] - s[-1]) * part, c[-1] + (c_later[-1] - c[-1]) * part


def _draw_rate(rng, low, high):
    """A function that is non-decreasing on [low, high] and falls on either side, and its exact
    integral over time while the stress moves from one value to another at a constant rate."""
    curve = rng.choice((0, 1)) * _draw_size(rng, -6, 0)
    base = Fraction(rng.randint(-50, 50))
    steps = [
        (
            low + (high - low) * Fraction(rng.randint(0, 10), 10),
            _draw_size(rng, -3, 2),
            rng.random(),
        )
        for _ in range(rng.randint(0, 4))
    ]
    drop = _draw_size(rng, 1, 4)

    def g(s):
        jumps = sum(size for at, size, side in steps if s > at or (s == at and side < 0.5))
        return base + curve * (s - low) ** 2 + jumps - drop * (s > high)

    def primitive(s):
        jumps = sum(size * max(s - at, 0) for at, size, _ in steps)
        return base * s + curve * (s - low) ** 3 / 3 + jumps - drop * max(s - high, 0)

    def integral(a, b, time):
        return g(a) * time if a == b else (primitive(b) - primitive(a)) / (b - a) * time

    return g, integral


def test_upper_bound():
    """Draws two bars as above from either side of the steady state, the solution of the
    single-point equation with the same law and its creep strain, and a rate g that is monotone
    only between the steady-state stress and the start stress. Every node is the end of a dwell."""
    rng = random.Random(206)
    done = 0
    while done < 1200:
        dwell = _draw_dwell(rng, 2)
        f2, e2, z = dwell.laws[1], dwell.modulus[1], _follow_up(dwell)
        start, steady = dwell.nodes[0][1][1], dwell.steady[1]
        final = f2(steady)
        point = _march([f2], [start], lambda rate, k=e2 / z, final=final: [-k * (rate[0] - final)])
        if point is None:
            continue
        done += 1
        sign = 1 if start >= steady else -1
        g, integral = _draw_rate(rng, min(start, steady), max(start, steady))
        times = sorted({node[0] for node in dwell.nodes} | {node[0] for node in point})
        bar_sum = point_sum = Fraction(0)
        for t0, t1 in pairwise(times):
            bar, creep = zip(*(_value_at(dwell.nodes, t) for t in (t0, t1)), strict=True)
            single, creep_point = zip(*(_value_at(point, t) for t in (t0, t1)), strict=True)
            assert sign * steady <= sign * bar[1] <= sign * single[1]
            assert sign * dwell.steady_rate * t1 <= sign * creep[1] <= sign * creep_point[1]
            bar_sum += integral(*bar, t1 - t0)
            point_sum += integral(*single, t1 - t0)
            assert sign * g(steady) * t1 <= sign * bar_sum <= sign * point_sum


def test_upper_bound_needs_two_bars():
    """Three equal bars with the rate s^3 start at 1.5, 1 and 0.5. The steady-state stress is 1, so
    the single-point equation keeps bar 2 at 1, but its stress rises before it returns."""
    start, times = np.array([1.5, 1.0, 0.5]), np.linspace(0, 100, 401)
    history = _dwell(np.ones(3), np.ones(3) / 3, start, lambda s: s**3, times)
    assert np.max(history[:, 1]) > 1.03
    assert history[-1] == pytest.approx(np.ones(3), abs=1e-6)
