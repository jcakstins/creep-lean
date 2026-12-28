"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion."""

import math
import random
from bisect import bisect_left, bisect_right
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise

import numpy as np
import pytest
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq


class _JumpDwell:
    """The exact dwell from `start` for D+ s = -(f(s) - f(held)) in the clock u, du = (E/Z) dt.

    `law` is (levels, rates, slope): f(s) = slope * s + rates[j], where j levels lie below s. So f
    may jump. Between two levels the stress is a line (slope 0) or an exponential."""

    def __init__(self, law, start, held=0.0):
        self.levels, self.rates, self.slope = law
        self.held = held
        self.stress, self.clock = [start], [0.0]
        inside = self.levels[(self.levels < start) & (self.levels > held)][::-1]
        for low in (*inside, held):
            top = self.stress[-1]
            if self._excess(top, top) <= 0:
                break
            self.clock.append(self.clock[-1] + self._lasts(top, low))
            self.stress.append(low)

    def law(self, s):
        return self.slope * s + self.rates[np.searchsorted(self.levels, s, side="left")]

    def _excess(self, top, s):
        """f(s) - f(held) for s in the piece below `top`."""
        piece, last = np.searchsorted(self.levels, [top, self.held], side="left")
        return self.rates[piece] - self.rates[last] + self.slope * (s - self.held)

    def _lasts(self, top, s):
        high, low = self._excess(top, top), self._excess(top, s)
        if self.slope == 0:
            return (top - s) / high
        return np.log(high / low) / self.slope if low > 0 else np.inf

    def at(self, clock):
        """The stress at the instants `clock`."""
        out = []
        for u in np.atleast_1d(clock):
            i = np.searchsorted(self.clock, u, side="right") - 1
            top = self.stress[i]
            if i < len(self.stress) - 1:
                spent, rate = u - self.clock[i], self._excess(top, top)
                fall = -np.expm1(-self.slope * spent) / self.slope if self.slope else spent
                top = max(top - rate * fall, self.stress[i + 1])
            out.append(top)
        return np.array(out)

    def reaches(self, s):
        """The instant at which the stress falls to s, if it lies on the way."""
        if not self.stress[-1] <= s <= self.stress[0]:
            return []
        i = max(np.searchsorted(-np.array(self.stress), -s, side="left") - 1, 0)
        if len(self.stress) == 1:
            return []
        return [self.clock[i] + self._lasts(self.stress[i], s)]

    def integral(self, step, times, clocks, floor=-np.inf):
        """The exact integral over time of step(max(s, floor)), for a clock that is piecewise
        linear in time through (times, clocks). `step` is (levels, values)."""
        crossed = [u for level in (*step[0], floor) for u in self.reaches(level)]
        crossed += self.clock
        inside = [u for u in crossed if 0 < u < clocks[-1]]
        ends = np.unique([*times, *np.interp(inside, clocks, times)])
        middle = np.interp((ends[1:] + ends[:-1]) / 2, times, clocks)
        value = _step(step, np.maximum(self.at(middle), floor))
        return float(np.sum(value * np.diff(ends)))


def _step(step, s):
    return step[1][np.searchsorted(step[0], s, side="left")]


def _log(rng, low, high, size=None):
    """Drawn so that the logarithm is uniform."""
    return np.exp(rng.uniform(np.log(low), np.log(high), size))


def _jump_law(rng, scale, slope):
    """A non-decreasing creep law with jumps, zero at zero stress. The first jump may be at 0."""
    levels = np.sort(rng.uniform(0, 1.2 * scale, rng.integers(1, 7)))
    levels[0] *= rng.integers(0, 2)
    rates = np.concatenate([[0], np.cumsum(_log(rng, 1e-4, 1, levels.size))])
    return levels, rates * _log(rng, 1e-9, 1e3), slope


def _rising_step(rng, scale, lowest):
    """A non-decreasing step function with a value of `lowest` or more."""
    levels = np.sort(rng.uniform(-0.2 * scale, 1.2 * scale, rng.integers(1, 7)))
    return levels, lowest + np.cumsum([rng.integers(0, 2), *_log(rng, 1e-3, 10, levels.size)])


def _below(small, large, size):
    return np.all(np.asarray(small) <= np.asarray(large) + 1e-9 * size)


def _norton(start, n, clock):
    """@eq:norton for n other than 1; `clock` is (E A / Z) t. For n < 1 it reaches zero."""
    return start * (1 + (n - 1) * start ** (n - 1) * clock) ** (-1 / (n - 1))


def test_follow_up():
    """Draws non-decreasing creep laws with f(0) = 0, with jumps (solved exactly) or Norton's, start
    stresses from 0 up, constant Z1 <= Z2, a Z(t) between them that jumps, and rising h."""
    rng = np.random.default_rng(101)
    for case in range(700):
        scale, modulus = _log(rng, 1e-3, 1e3), _log(rng, 1, 1e6)
        start = scale * rng.choice([0, rng.uniform(0, 1), 1.2])
        z1, z2 = np.sort(_log(rng, 1e-3, 1e4) * np.array([1, rng.choice([1, _log(rng, 1, 1e3)])]))
        law = _jump_law(rng, scale, 0.0)
        dwell = _JumpDwell(law, start)
        length = _log(rng, 1e-3, 1e3) * scale / law[1][-1] * rng.choice([z1, z2]) / modulus
        ends = np.array([0, *np.sort(rng.uniform(0, length, 5)), length])
        between = rng.choice([z1, z2, np.sqrt(z1 * z2)], 6)
        clocks = [
            np.concatenate([[0], np.cumsum(modulus / z * np.diff(ends))])
            for z in (np.full(6, z1), between, np.full(6, z2))
        ]
        times = np.linspace(0, length, 40)
        low, middle, high = (dwell.at(np.interp(times, ends, clock)) for clock in clocks)
        assert _below(low, middle, scale) and _below(middle, high, scale), case
        rising = _rising_step(rng, scale, lowest=rng.choice([0, -3]))
        for h in (rising, law[:2]):
            sums = [dwell.integral(h, ends, clock) for clock in clocks]
            sums.append(length * _step(h, start))
            assert _below(sums[:-1], sums[1:], length * np.max(np.abs(h[1]))), case
    for case in range(300):
        n, n1 = _log(rng, 0.2, 20), rng.uniform(-2, 1.5)
        n += 1e-3 * (n == 1)
        m1 = max(rng.uniform(-3, 6), -n * (1 - n1))  # so the damage rate does not fall with stress
        start, z1, z2 = 1.0, *np.sort(_log(rng, 1e-2, 1e3, 2))
        clock = _log(rng, 1e-3, 1e3) * z1 * np.linspace(0, 1, 200)
        if n < 1:  # up to the instant at which the first dwell reaches zero
            clock = np.minimum(clock, 0.999 * z1 / (1 - n))
        s1, s2 = _norton(start, n, clock / z1), _norton(start, n, clock / z2)
        assert _below(s1, s2, 1), case
        d1, d2 = (s ** (n - n * n1 + m1) for s in (s1, s2))  # f / @eq:smde
        assert np.trapezoid(d1, clock) <= np.trapezoid(d2, clock) * (1 + 1e-9), case
        assert np.trapezoid(d2, clock) <= clock[-1] * (1 + 1e-9), case


def _sinh_dwell(start, held, clock):
    """The dwell for f(s) = sinh(s), of either sign, with a primary load: a closed form."""
    left = np.sinh((start - held) / 2) / np.cosh((start + held) / 2)
    left = left * np.exp(-np.cosh(held) * clock)
    low = np.tanh(held / 2)
    return 2 * np.arctanh((left + low) / (1 - left * low))


def test_primary():
    """Draws laws with jumps, sinh and Norton's, a primary stress of either sign at or below the
    start stress, constant Zs, and rising damage rates; for the older treatment f(0) = 0 and a
    primary stress of 0 or more, and the same Zs."""
    rng = np.random.default_rng(102)
    for case in range(700):
        scale = _log(rng, 1e-3, 1e3)
        slope = rng.choice([0, _log(rng, 1e-9, 1e3) / scale])
        levels, rates, _ = _jump_law(rng, scale, slope)
        shift = rng.uniform(-1, 0) * scale * (case % 2)  # odd cases: no zero at zero stress
        law = (levels + shift, rates + case % 2 * rng.uniform(-1, 1) * rates[-1], slope)
        held, held2, start, start2 = np.sort(scale * rng.uniform(0, 1.2, 4)) + shift
        held = rng.choice([held, held2])
        most = rates[-1] + slope * scale
        clock = _log(rng, 1e-3, 1e3) * scale / most
        larger = clock / rng.choice([1, _log(rng, 1, 1e3)])  # of a dwell with a larger Zs
        part = np.linspace(0, 1, 40)
        dwell = _JumpDwell(law, start, held)
        stress = dwell.at(clock * part)
        assert np.all(np.diff(stress) <= 1e-12 * scale), case
        assert np.all((stress >= held) & (stress <= start)), case
        if slope:
            assert abs(dwell.at(1e3 / slope)[0] - held) <= 1e-9 * scale, case
        assert _below(stress, dwell.at(larger * part), scale), case
        assert _below(stress, _JumpDwell(law, start, held2).at(clock * part), scale), case
        assert _below(stress, _JumpDwell(law, start2, held).at(clock * part), scale), case
        steps = [_rising_step(rng, scale, lowest=0)]
        steps += [law[:2]] if slope == 0 else []  # the creep strain
        for step in steps:
            size = np.max(np.abs(step[1]))
            sums = [dwell.integral(step, [0, 1], [0, end]) for end in (clock, larger)]
            assert _below(sums[0], sums[1], size), case
            if case % 2 == 0:
                older = _JumpDwell(law, start).integral(step, [0, 1], [0, clock], floor=held)
                assert _below(older, sums[0], size), case
        if case % 2 == 0:
            older = np.maximum(_JumpDwell(law, start).at(clock * part), held)
            assert _below(older, stress, scale), case
    node, weight = np.polynomial.legendre.leggauss(300)
    for _ in range(300):  # the creep strain of a continuous law
        held, start = np.sort(rng.uniform(-6, 6, 2))
        ratio = _log(rng, 1e-3, 1e3)  # E / Zs
        time = _log(rng, 1e-3, 30) / ratio / np.cosh(max(abs(held), abs(start)))
        stress = _sinh_dwell(start, held, ratio * time * (1 + node) / 2)
        creep = np.sum(np.sinh(stress) * weight) * time / 2
        end = _sinh_dwell(start, held, ratio * time)
        assert creep == pytest.approx(np.sinh(held) * time + (start - end) / ratio, rel=1e-8)
        assert _sinh_dwell(start, held, 60.0) == pytest.approx(held, abs=1e-9)
    for _ in range(40):  # Norton creep, of which each dwell is one with start stress 1
        n, held, end = _log(rng, 1.01, 15), rng.uniform(0, 1), _log(rng, 1e-2, 30)

        def rates(_, y, n=n, held=held):
            return [held**n - y[0] ** n, y[0] ** n]

        solved = solve_ivp(rates, (0, end), [1, 0], method="DOP853", rtol=1e-11, atol=1e-13)
        assert np.all(np.diff(solved.y[0]) <= 1e-10) and np.all(solved.y[0] >= held - 1e-10)
        forward = held**n * end + 1 - solved.y[0, -1]
        assert solved.y[1, -1] == pytest.approx(forward, rel=1e-9)


def _graded(low, high):
    """Nodes and weights for an integral from low to high, with cells that shrink towards low."""
    ends = low + (high - low) * np.concatenate([[0], np.geomspace(1e-13, 1, 120)])
    node, weight = np.polynomial.legendre.leggauss(20)
    middle, half = (ends[1:] + ends[:-1]) / 2, np.diff(ends) / 2
    return (middle[:, None] + half[:, None] * node).ravel(), np.outer(half, weight).ravel()


def test_stress_integral():
    """Draws continuous creep laws with f(0) = 0 (sinh, powers 0.2 to 20, a threshold that the start
    stress may not reach) from start stresses of 0 or more, with a wavy ductility of rate and
    stress, against @eq:e1; and Norton dwells, n > 1, with any n1 and m1, against @eq:closed or,
    for q = 0, the logarithm."""
    rng = np.random.default_rng(103)
    for case in range(300):
        ratio, n = _log(rng, 1e-4, 1e4), _log(rng, 0.2, 20)  # E / Z
        n += 1e-3 * (n == 1)
        kind = case % 3
        start = _log(rng, 0.1, 10) if kind else rng.choice([0, rng.uniform(0, 5)], p=[0.1, 0.9])
        step = rng.uniform(0, 1.3) * start
        law = [np.sinh, lambda s, n=n: s**n, lambda s, low=step: np.maximum(s - low, 0)][kind]
        full = law(start) or 1.0
        length = _log(rng, 1e-3, 100) * (start / full or 1.0) / ratio
        if kind == 1 and n < 1:
            length = min(length, 0.99 * start ** (1 - n) / (1 - n) / ratio)

        def stress(t, kind=kind, start=start, ratio=ratio, n=n, step=step, law=law):
            if kind == 0:
                return _sinh_dwell(start, 0.0, ratio * t)
            if kind == 1:
                return _norton(start, n, ratio * t)
            return min(step, start) + law(start) * np.exp(-ratio * t)

        a, b, c, d = rng.uniform(-3, 3, 4)

        def inverse_ductility(rate, s, scale=start or 1.0, top=full, a=a, b=b, c=c, d=d):
            return np.exp(a * np.sin(b * rate / top) + c * np.cos(d * s / scale))

        time, weight = _graded(0, length)
        rate = law(stress(time))
        damage = np.sum(weight * rate * inverse_ductility(rate, stress(time)))
        s, weight = _graded(stress(length), start)
        over_stress = np.sum(weight * inverse_ductility(law(s), s)) / ratio
        assert damage == pytest.approx(over_stress, rel=1e-8), case
    node, weight = np.polynomial.legendre.leggauss(400)
    for case in range(600):
        n, n1, m1 = 1 + _log(rng, 1e-2, 19), rng.uniform(-2, 2.5), rng.uniform(-6, 10)
        m1 = m1 if case % 3 else n * n1 - 1  # every third case: q = 0
        start, coefficient, big_c = _log(rng, 1e-2, 1e3), _log(rng, 1e-20, 1), _log(rng, 1e-3, 1e3)
        ratio = _log(rng, 1, 1e6)
        speed = (n - 1) * ratio * coefficient * start ** (n - 1)
        final = rng.uniform(1e-4, 6) * min(n - 1, 1)  # ln(1 + speed T)
        time = np.expm1(final * (1 + node) / 2) / speed
        lapse = weight * final / 2 * np.exp(final * (1 + node) / 2) / speed
        s = (start ** (1 - n) + (n - 1) * ratio * coefficient * time) ** (-1 / (n - 1))
        rate = coefficient * s**n
        damage = np.sum(lapse * rate / (big_c * rate**n1 * s**-m1))
        q = 1 + m1 - n * n1 if case % 3 else 0.0
        fall = np.log(start / (start * np.exp(-final / (n - 1))))
        quotient = fall if q == 0 else start**q * -np.expm1(-q * fall) / q
        closed = quotient / (ratio * big_c * coefficient**n1)
        assert damage == pytest.approx(closed, rel=1e-7), case
        p = n * (1 - n1) + m1
        rates = coefficient ** (1 - n1) / big_c * s**p
        assert rates == pytest.approx(rate / (big_c * rate**n1 * s**-m1), rel=1e-9)


def test_bounding_cycle():
    """Draws a creep law with jumps and f(0) = 0, up to 20 dwells with factors, start stresses and
    lengths at or below the largest ones (zero stress and zero length too), and a rising damage rate
    of 0 or more, which need not be 0 at zero stress."""
    rng = np.random.default_rng(104)
    for case in range(400):
        scale, modulus = _log(rng, 1e-3, 1e3), _log(rng, 1, 1e6)
        law = _jump_law(rng, scale, rng.choice([0, _log(rng, 1e-9, 1e3) / scale]))
        most, factor, count = scale * rng.uniform(0, 1.2), _log(rng, 1e-2, 1e3), rng.integers(1, 21)
        rate = law[1][-1] + law[2] * scale
        length = _log(rng, 1e-3, 1e3) * scale / rate * factor / modulus
        damage = _rising_step(rng, scale, lowest=0)
        whole = _JumpDwell(law, most).integral(damage, [0, length], [0, modulus / factor * length])
        total = 0.0
        for share in rng.choice([1e-3, 0.5, 1, 1], (count, 3)):
            z, start, time = share ** rng.uniform(0, 1) * np.array([factor, most, length])
            start, time = rng.choice([0, start, start, start]), rng.choice([0, time, time, time])
            one = _JumpDwell(law, start).integral(damage, [0, time], [0, modulus / z * time])
            total += one if time else 0.0
        assert _below(total, count * whole, count * length * damage[1][-1]), case


def _table_dwell(table, relax, start, strain, length):
    """The exact strain history (times, strains, creep rates) for a creep rate that is constant in
    boxes: `table` is (stress levels, strain levels, rates). `relax` is E / Z."""
    stresses, strains, rates = table
    ends = [(start - level) / relax for level in stresses] + [level - strain for level in strains]
    ends = np.unique([0.0, *(x for x in ends if x > 0)])
    middle = (ends[1:] + ends[:-1]) / 2
    row = np.searchsorted(stresses, start - relax * middle, side="left")
    rate = rates[row, np.searchsorted(strains, strain + middle, side="right")]
    moving = int(np.argmin(np.append(rate, 0) > 0))  # the first box without creep, or the last end
    lasts = np.cumsum(np.diff(ends)[:moving] / rate[:moving])
    times, reached = np.array([0, *lasts]), ends[: moving + 1]
    end = np.interp(length, times, reached)
    keep = times < length
    if times[-1] < length:
        return np.array([*times, length]), np.array([*reached, end]), np.append(rate[:moving], 0)
    return np.append(times[keep], length), np.append(reached[keep], end), rate[: np.sum(keep)]


def _hardening_dwell(rate, damage_rate, relax, start):
    """Times and damage at a fine grid of creep strains x of the dwell, for a smooth creep rate
    F(stress, strain + x), given as `rate(stress, x)`. The strain only rises, so dt = dx / F.
    Returns the logarithms of (time, x, stress, damage)."""
    knots = np.linspace(-70, 34, 4501)
    node, weight = np.polynomial.legendre.leggauss(4)
    half = (knots[1] - knots[0]) / 2
    w = (knots[:-1, None] + half + half * node).ravel()
    up, down = 1 / (1 + np.exp(-w)), 1 / (1 + np.exp(w))
    stress = start * down
    creep = rate(stress, start / relax * up)
    lapse = start / relax * up * down / creep * np.tile(weight, knots.size - 1) * half
    cells = (knots.size - 1, node.size)
    time = np.sum(lapse.reshape(cells), axis=1)
    damage = np.sum((lapse * damage_rate(creep, stress)).reshape(cells), axis=1)
    grown, left = start / relax / (1 + np.exp(-knots[1:])), start / (1 + np.exp(knots[1:]))
    return tuple(np.log(part) for part in (np.cumsum(time), grown, left, np.cumsum(damage)))


def _separable(rng, start, power_law):
    """A creep rate a(stress) / c(strain + x) as part (iii) of the statement asks for, or the power
    law s^n / e^m."""
    n, b, scale = 1 + _log(rng, 1e-3, 12), _log(rng, 0.1, 5) / start, _log(rng, 1e-8, 1e4)
    a = [
        lambda s: (s / start) ** n,
        lambda s: np.sinh(b * s),
        lambda s: np.tanh(b * s),
        lambda s: s / start * np.exp(b * s),
        lambda s: s / (start + s) * (s / start) ** (n - 1),
        lambda s: -np.expm1(-b * s),
    ][0 if power_law else rng.integers(0, 6)]
    strain, m, d = rng.choice([0, _log(rng, 1e-6, 1)]), rng.uniform(0, 6), _log(rng, 1e-2, 1e2)
    c = [
        lambda x: (strain + x) ** m,
        lambda x: x**m,  # an infinite rate at the start, from any strain
        lambda x: np.exp(np.minimum(d * (strain + x), 300)),
        lambda x: -np.expm1(-d * (strain + x)),
        lambda x: (d + strain + x) ** m,
    ][0 if power_law else rng.integers(0, 5)]
    return lambda s, x: scale * a(s) / c(x)


def _shelved(big_c, n1, m1, lower, upper):
    """The damage rate for @eq:smde between constant shelves."""
    return lambda rate, s: rate / np.clip(big_c * rate**n1 * s**-m1, lower, upper)


def test_hardening():
    """Draws for (i) and (ii) creep rates in boxes of stress and strain, not separable, with a
    positive rate at the start, solved exactly, and for (i) also smooth ones with an infinite rate
    at the start; for (iii) log-concave a and c, with bounded rising damage rates; and the printed
    power laws with shelves. Then the numbers of the printed counterexample, and the same law with
    smooth steps, which meets every condition of (iii) but that on a'/a and c'/c."""
    rng = np.random.default_rng(105)
    for case in range(800):
        start, strain = _log(rng, 1e-3, 1e3), rng.choice([0, _log(rng, 1e-4, 1)])
        relax = np.sort(_log(rng, 1e-3, 1e3, 2))[::-1] * start  # E / Z for Z1 <= Z2
        stresses = np.sort(rng.uniform(0, 1, rng.integers(1, 6))) * start
        stresses[0] *= rng.integers(0, 2)
        reach = start / rng.choice(relax)
        strains = strain + np.sort(rng.uniform(0, 1, rng.integers(1, 6))) * reach
        grid = _log(rng, 1e-4, 1, (stresses.size, strains.size + 1)) * rng.integers(0, 2, 1)
        grid = grid + _log(rng, 1e-4, 1, (stresses.size, strains.size + 1))
        grid = np.cumsum(np.cumsum(grid, axis=0)[:, ::-1], axis=1)[:, ::-1]
        grid[:, -1] *= rng.integers(0, 2)  # creep may stop at a large strain
        rates = np.vstack([np.zeros(strains.size + 1), grid]) * _log(rng, 1e-6, 1e3)
        table = stresses, strains, rates
        length = _log(rng, 1e-2, 1e3) * reach / rates.max()
        low, power = _log(rng, 1e-3, 1e3), rng.uniform(0, 6)  # 1 / ductility = low + stress^power
        times, held = np.linspace(0, length, 60), []
        for ratio in relax:
            t, x, _ = _table_dwell(table, ratio, start, strain, length)
            s = np.maximum(start - ratio * x, 0)
            area = (s[:-1] / start) ** (power + 1) - (s[1:] / start) ** (power + 1)
            damage = low * x[-1] + np.sum(area) * start / (ratio * (power + 1))
            grown = np.interp(times, t, x)
            held.append((grown, start - ratio * grown, damage))
        (x1, s1, d1), (x2, s2, d2) = held
        assert np.all(x1[1:] > 0) and _below(x1, x2, x2[-1]), case
        assert _below(s1, s2, start) and np.all(s1 >= -1e-9 * start), case
        assert d1 <= d2 * (1 + 1e-9), case
    for case in range(300):
        start = _log(rng, 1e-2, 1e2)
        relax = np.sort(_log(rng, 1e-2, 1e3, 2))[::-1] * start
        separable, power_law = case % 3 > 0, case % 3 == 1
        rate = _separable(rng, start, power_law)
        if not separable:  # part (i) only: a sum of two laws, one of which reaches zero stress
            n, m, first = _log(rng, 0.3, 9), rng.uniform(0, 5), rate
            weight = _log(rng, 1e-3, 1e3) * float(first(start, start / relax[0]))

            def rate(s, x, n=n, m=m, first=first, weight=weight, start=start):
                return first(s, x) + weight * (s / start) ** n / (1 + x) ** m

        n1, m1 = rng.uniform(-1.5, 1), rng.uniform(0, 5)
        near = float(rate(start, 0.3 * start / relax[0]))
        lower = _log(rng, 1e-3, 1e3)
        damage_rate = [
            _shelved(near**-n1 * start**m1, n1, m1, lower, lower * _log(rng, 1, 1e4)),
            lambda r, s, k=near, top=start, m1=m1: np.sqrt(r / k) * (s / top) ** m1 + s / top,
            lambda r, s, k=near, top=start: np.tanh(r / k) + np.minimum(r / k, s / top),
        ][0 if power_law else rng.integers(0, 3)]
        runs = [_hardening_dwell(rate, damage_rate, r, start) for r in relax]
        ends = [run[0][rng.integers(1500, 4300, 4)] for run in runs]
        ends = np.minimum(np.concatenate(ends), min(run[0][-1] for run in runs))
        one, two = ([CubicSpline(run[0], part)(ends) for part in run[1:]] for run in runs)
        for less, more in list(zip(one, two, strict=True))[: 3 if separable else 2]:
            assert np.all(less <= more + 1e-8), case
    # The printed example: E = start stress = T = 1, ductility max(1, 2 rate).
    table = np.array([0, 0.8]), np.array([0.5]), np.array([[0, 0], [0.5, 0], [1, 0]])
    damages = []
    for relax in (1, 1 / 2, 1e-12):
        t, _, rate = _table_dwell(table, relax, 1.0, 0.0, 1.0)
        damages.append(np.sum(np.diff(t) * rate / np.maximum(1, 2 * rate)))
    assert damages == pytest.approx([0.4, 0.3, 0.25])

    def smooth(s, x, width=0.01, slow=1e6):
        a = np.tanh(s / width) / 2 + np.tanh((s - 0.8) / width) / 4 + np.tanh(0.8 / width) / 4
        return a / (1 + slow / (1 + slow * np.exp((0.5 - x) / width)))

    runs = [_hardening_dwell(smooth, lambda r, _: np.minimum(r, 0.5), k, 1.0) for k in (1, 1 / 2)]
    one, two = (np.exp(CubicSpline(run[0], run[3])(0.0)) for run in runs)  # at T = 1
    assert one > 1.2 * two and [one, two] == pytest.approx([0.4, 0.3], abs=0.03)


def test_records():
    """Draws (i) logarithmic records that stay positive, twice with the same B', x, n1 and m1 and
    all else different; (ii) Norton dwells from very short to very long; (iii) the damage
    rates of a rupture time R / stress for n > 1."""
    rng = np.random.default_rng(106)
    node, weight = np.polynomial.legendre.leggauss(400)
    for _ in range(400):
        slope, x = _log(rng, 5e-3, 5), rng.uniform(0.02, 0.999)
        n1, m1, final = rng.uniform(-2, 2), rng.uniform(-4, 8), (1 - x) / slope
        if final > 300:
            continue
        ratios = []
        for _ in range(2):
            start, lag, supply = _log(rng, 1, 1e3), _log(rng, 1e-4, 1e4), _log(rng, 1e-6, 1e2)
            big_c = _log(rng, 1e-3, 1e3)
            u = final * (1 + node) / 2
            time, lapse = np.expm1(u) / lag, weight * final / 2 * np.exp(u) / lag
            stress = start * (1 - slope * np.log1p(lag * time))
            rate = supply * start * slope * lag / (1 + lag * time)  # supply is Z / E
            damage = np.sum(lapse * rate / (big_c * rate**n1 * stress**-m1))
            length = np.expm1(final) / lag
            mean = supply * start / length
            ratios.append(damage / (supply * start / (big_c * mean**n1 * start**-m1)))
        assert ratios[0] == pytest.approx(ratios[1], rel=1e-7)
        printed = np.sum(weight * final / 2 * np.exp(n1 * u) * (1 - slope * u) ** m1)
        printed *= slope ** (1 - n1) * np.expm1(final) ** -n1
        assert ratios[0] == pytest.approx(printed, rel=1e-7)
    n = 1 + _log(rng, 1e-3, 30, 4000)
    start, clock = _log(rng, 1e-1, 1e1, 4000), _log(rng, 1e-9, 1e9, 4000)  # clock = (E A / Z) t
    y = np.log1p((n - 1) * clock * start ** (n - 1)) / (n - 1)
    ratio = (start ** (1 - n) + (n - 1) * clock) ** (-1 / (n - 1)) / start
    assert np.allclose(ratio, np.exp(-y), rtol=1e-8, atol=1e-290)
    assert np.all(ratio >= 1 - y - 1e-12) and np.all(ratio <= 1 - y + y**2 / 2 + 1e-9)
    for _ in range(300):
        n, coefficient, rupture = 1 + _log(rng, 1e-3, 20), _log(rng, 1e-9, 1), _log(rng, 1e-3, 1e6)
        stress = _log(rng, 1e-2, 1e2, 20)
        rate = coefficient * stress**n
        as_time = rupture * rate / stress  # @eq:smde with n1 = 1, m1 = 1, C = R
        as_rate = rupture * coefficient ** (1 / n) * rate ** ((n - 1) / n)
        assert rate / as_time == pytest.approx(stress / rupture, rel=1e-12)
        assert rate / as_rate == pytest.approx(stress / rupture, rel=1e-9)
        assert 1 + 1 - n == pytest.approx(2 - n)
        assert 1 + 0 - n * ((n - 1) / n) == pytest.approx(2 - n, abs=1e-12)


_NODES, _WEIGHTS = np.polynomial.legendre.leggauss(16)


def _panels(edges):
    """Nodes and weights of a Gauss rule with 16 points between each pair of neighbouring edges."""
    edges = np.asarray(edges, dtype=float)
    half = np.diff(edges)[:, None] / 2
    middle = (edges[:-1] + edges[1:])[:, None] / 2
    return (middle + half * _NODES).ravel(), (half * _WEIGHTS).ravel()


@dataclass(frozen=True)
class _Norton:
    """A dwell under f = A s^n from the stress s0 with the constants E, Z, over the length T.

    Its stress is s0 exp(-y), and the time at which it is reached is
    (Z / (E A)) (s^(1 - n) - s0^(1 - n)) / (n - 1): the relaxation equation, separated.
    """

    log_a: float
    n: float
    e: float
    z: float
    s0: float
    t: float

    @classmethod
    def to_ratio(cls, drop, n, e, z, s0, t):
        """The dwell whose stress ends at s0 exp(-drop): each drop > 0 is one A > 0."""
        grown = (n - 1) * drop + math.log(-math.expm1(-(n - 1) * drop))  # ln(x^(1-n) - 1)
        log_a = grown - math.log(n - 1) + math.log(z / (e * t)) - (n - 1) * math.log(s0)
        return cls(log_a, n, e, z, s0, t)

    @property
    def drop(self):
        """ln(s0 / s_T)."""
        speed = math.log((self.n - 1) * self.e / self.z * self.t) + self.log_a
        return float(np.logaddexp(0.0, speed + (self.n - 1) * math.log(self.s0)) / (self.n - 1))

    def log_damage(self, log_ductility, kinks=(), only=None):
        """ln of the integral over time of f(s) / ductility, by quadrature. `only` restricts it
        to the instants where this function of (ln rate, ln stress) is true."""
        end = self.drop
        inside = [k for k in kinks if 0 < k < end]
        y, weight = _panels(np.unique([*np.linspace(0.0, end, 201), *inside]))
        log_s = math.log(self.s0) - y
        log_rate = self.log_a + self.n * log_s
        log_time = math.log(self.z / self.e) - self.log_a + (1 - self.n) * log_s  # ln(dt/dy)
        log_d = log_rate - log_ductility(log_rate, log_s) + log_time
        if only is not None:
            weight = weight * only(log_rate, log_s)
        top = log_d.max()
        return top + math.log(max(float(weight @ np.exp(log_d - top)), 1e-300))

    def scaled(self, factor):
        """The same dwell with the creep coefficient times `factor`."""
        return replace(self, log_a=self.log_a + math.log(factor))


def _transition(c, n1, m1):
    """ln of C rate^n1 s^(-m1)."""
    return lambda log_rate, log_s: math.log(c) + n1 * log_rate - m1 * log_s


def _log_reference(dwell, log_ductility):
    """ln of the reference damage, from its definition."""
    strain = math.log(dwell.z * dwell.s0 / dwell.e)
    return strain - log_ductility(strain - math.log(dwell.t), math.log(dwell.s0))


def _power_integral(drop, q):
    """The integral of s^(q - 1) from exp(-drop) to 1."""
    return drop if abs(q) * drop < 1e-12 else -math.expm1(-q * drop) / q


def _log_curve(drop, n, n1, m1):
    """ln Phi(x) at x = exp(-drop)."""
    grown = (n - 1) * drop + math.log(-math.expm1(-(n - 1) * drop)) - math.log(n - 1)
    return -n1 * grown + math.log(_power_integral(drop, 1 + m1 - n * n1))


def _root_gap(drop, n, n1, m1):
    """Left minus right-hand side of the equation for x*, over x^q > 0, at x = exp(-drop)."""
    q = 1 + m1 - n * n1
    over = np.expm1(np.minimum(q * drop, 700.0)) / q if q else drop
    return -np.expm1(-(n - 1) * drop) - n1 * (n - 1) * over


def _worst_drop(n, n1, m1):
    """-ln x*, from the equation as printed."""
    high = 1e-3
    while _root_gap(high, n, n1, m1) > 0:
        high *= 2
    low = high / 2
    while _root_gap(low, n, n1, m1) <= 0:
        low /= 2
    return brentq(_root_gap, low, high, args=(n, n1, m1), xtol=1e-15, rtol=1e-14)


def _between(rng, low, high):
    """A positive number, evenly spread on a logarithmic scale."""
    return float(np.exp(rng.uniform(math.log(low), math.log(high))))


def _surroundings(rng):
    """E, Z, s0 and T, each positive and over many decades."""
    return (
        _between(rng, 1e-2, 1e6),
        _between(rng, 1e-2, 1e3),
        _between(rng, 1e-2, 1e3),
        _between(rng, 1e-3, 1e6),
    )


def _drops(rng, n, steepest):
    """-ln x for x from nearly 1 to nearly 0, as far as the numbers can be represented."""
    return _between(rng, 1e-5, min(40.0, 250.0 / max(n - 1, steepest, 1e-9)))


def test_master_curve():
    """Draws 600 dwells: any n > 1, n1 and m1 of either sign, positive E, Z, s0, T, C, any A."""
    rng = np.random.default_rng(101)
    for _ in range(600):
        n, n1, m1 = 1 + _between(rng, 1e-2, 30), rng.uniform(-3, 3), rng.uniform(-8, 8)
        drop = _drops(rng, n, abs(1 + m1 - n * n1))
        dwell = _Norton.to_ratio(drop, n, *_surroundings(rng))
        assert dwell.drop == pytest.approx(drop, rel=1e-9)
        ductility = _transition(_between(rng, 1e-6, 1e6), n1, m1)
        predicted = _log_reference(dwell, ductility) + _log_curve(drop, n, n1, m1)
        assert dwell.log_damage(ductility) == pytest.approx(predicted, abs=1e-8)


def test_worst_case():
    """Draws 150 triples n > 1, 0 < n1 < 1, m1 >= 0 (zero included) with two sets of positive E,
    Z, s0, T, C each and A on both sides of the maximum; for (iv) 150 triples 0 < n1 < 1 + m1,
    m1 also below zero and n1 also above one."""
    rng = np.random.default_rng(102)
    for case in range(150):
        n, n1 = 1 + _between(rng, 2e-2, 30), rng.uniform(0.02, 0.98)
        m1 = 0.0 if case % 3 == 0 else _between(rng, 1e-3, 10)
        signs = np.sign([_root_gap(y, n, n1, m1) for y in np.geomspace(1e-4, 2e3, 1500)])
        assert signs[0] > 0 and signs[-1] < 0 and np.count_nonzero(np.diff(signs)) == 1
        worst = _worst_drop(n, n1, m1)
        for _ in range(2):
            place, ductility = _surroundings(rng), _transition(_between(rng, 1e-6, 1e6), n1, m1)
            reach = min(8 * worst + 5, 250 / max(n - 1, abs(1 + m1 - n * n1)))
            below = worst * np.geomspace(1e-4, 0.97, 12)
            above = np.linspace(1.03 * worst, max(reach, 1.1 * worst), 12)

            def damage(drop, place=place, ductility=ductility, n=n):
                return _Norton.to_ratio(drop, n, *place).log_damage(ductility)

            top = damage(worst)
            assert np.all(np.diff([damage(y) for y in below]) > 0)
            assert np.all(np.diff([damage(y) for y in above]) < 0)
            assert max(damage(below[-1]), damage(above[0])) < top
            bound = _log_curve(worst, n, n1, m1) + _log_reference(
                _Norton.to_ratio(worst, n, *place), ductility
            )
            assert top == pytest.approx(bound, abs=1e-8)
    for _ in range(150):
        n, m1 = 1 + _between(rng, 2e-2, 30), rng.uniform(-0.9, 8)
        n1 = (1 + m1) * rng.uniform(0.03, 0.97)
        e, z, s0, _ = _surroundings(rng)
        ductility, log_a = _transition(1.0, n1, m1), rng.uniform(-20, 20)
        steep = max(n - 1, abs(1 + m1 - n * n1), abs(n * (1 - n1) + m1))
        slopes = []
        for y in np.geomspace(1e-3, 600 / steep, 40):
            unit = _Norton.to_ratio(y, n, e, z, s0, 1.0)  # A T is what fixes the relaxation
            t = math.exp(unit.log_a - log_a) if abs(unit.log_a - log_a) < 700 else None
            if t is None:
                continue
            dwell = _Norton(log_a, n, e, z, s0, t)
            up, down = (dwell.scaled(f).log_damage(ductility) for f in (1 + 1e-4, 1 - 1e-4))
            slopes.append((up - down) / 2e-4)
        negative = np.array(slopes) < 0
        assert negative[-1], (n, n1, m1, slopes[-1])
        assert np.all(negative[np.argmax(negative) :])


def _clamped(transition, lower, upper):
    """ln of the ductility between constant shelves: max(lower, min(upper, transition))."""
    return lambda log_rate, log_s: np.maximum(
        math.log(lower), np.minimum(math.log(upper), transition(log_rate, log_s))
    )


def _shelf_kinks(dwell, transition, levels):
    """The values of ln(s0 / s) at which the ductility of the transition equals a level."""
    top = math.log(dwell.s0)
    at = [transition(dwell.log_a + dwell.n * v, v) for v in (top, top - 1)]
    slope = at[1] - at[0]  # of its logarithm against ln(s0 / s)
    return [(math.log(level) - at[0]) / slope for level in levels] if abs(slope) > 1e-12 else []


def _rising(rng):
    """A continuous, non-decreasing f with f(0) = 0, on s >= 0: power laws below and above one,
    flat stretches, a sum of terms, saturation."""
    size, scale, power = _between(rng, 1e-3, 1e3), _between(rng, 0.1, 10), _between(rng, 0.2, 12)
    steps = np.sort(rng.uniform(0, 3, 4))
    heights = np.concatenate(([0.0], np.cumsum(rng.uniform(0, 1, 4) * rng.integers(0, 2, 4))))
    return [
        lambda s: size * (s / scale) ** power,
        lambda s: size * max(s / scale - 1, 0.0) ** power,
        lambda s: size * math.sinh(min(s / scale, 30.0)),
        lambda s: size * math.tanh(s / scale) + 0.1 * size * s,
        lambda s: size * float(np.interp(s, np.concatenate(([0.0], steps)), heights)),
    ][rng.integers(5)]


def test_shelves():
    """Draws, for (i) to (iv), 300 Norton dwells with any n > 1, positive C, n1 and m1 of either
    sign, any (also negative) eps_L, C2, m2 of the R5 form and shelves eps_U >= eps_L; 300 with
    0 < n1 < 1 and m1 >= 0. For (v), 150 dwells for five kinds of creep law and a ductility that
    jumps about above eps_L, from any s0 >= 0."""
    rng = np.random.default_rng(103)
    for case in range(600):
        bounded = case >= 300  # the conditions of (iii)
        n = 1 + _between(rng, 2e-2, 20)
        n1 = rng.uniform(0.02, 0.98) if bounded else rng.uniform(-2, 2)
        m1 = max(0.0, rng.uniform(-1, 5)) if bounded else rng.uniform(-5, 5)
        dwell = _Norton.to_ratio(_drops(rng, n, abs(1 + m1 - n * n1)), n, *_surroundings(rng))
        # the ductility without shelves is of the order of one at the start or at the end
        level = _transition(1.0, n1, m1)
        s_end = math.log(dwell.s0) - dwell.drop * rng.integers(2)
        c = math.exp(-level(dwell.log_a + n * s_end, s_end))
        transition = _transition(c, n1, m1)
        free = dwell.log_damage(transition)
        slack = 1 + 1e-6

        lower, c2, m2 = rng.uniform(-3, 3), rng.uniform(-3, 3), rng.uniform(-4, 4)

        def r5(log_rate, log_s, transition=transition, lower=lower, c2=c2, m2=m2):
            shelf = np.minimum(lower, c2 * np.exp(np.clip(-m2 * log_s, -600, 600)))
            return np.log(np.maximum(np.exp(transition(log_rate, log_s)), shelf))

        assert dwell.log_damage(r5) <= free + 1e-6

        lower = _between(rng, 1e-2, 1e2)
        upper = lower * (1.0 if case % 10 == 0 else _between(rng, 1.001, 1e4))
        kinks = _shelf_kinks(dwell, transition, (lower, upper))
        shelved = math.exp(dwell.log_damage(_clamped(transition, lower, upper), kinks))
        supply = dwell.z * dwell.s0 / dwell.e
        crept = -supply * math.expm1(-dwell.drop)
        assert shelved <= slack * (math.exp(free) + crept / upper)
        assert shelved <= slack * crept / lower
        if bounded:
            log_kappa = _log_curve(_worst_drop(n, n1, m1), n, n1, m1)
            second = math.exp(log_kappa + _log_reference(dwell, transition)) + supply / upper
            assert shelved <= slack * min(supply / lower, second)
            if upper > lower:
                at_reference = transition(math.log(supply / dwell.t), math.log(dwell.s0))
                useful = at_reference - math.log(lower) > log_kappa - math.log(1 - lower / upper)
                assert useful == (second < supply / lower)

    for case in range(150):
        f, lower = _rising(rng), _between(rng, 1e-3, 1)
        e, z, t = _between(rng, 1e-2, 1e2), _between(rng, 1e-2, 1e2), _between(rng, 1e-3, 1e3)
        s0 = 0.0 if case % 25 == 0 else rng.uniform(0, 3)
        wave, phase = _between(rng, 0.1, 30), rng.uniform(0, 6)

        def damage_rate(s, f=f, lower=lower, wave=wave, phase=phase):
            return f(s) / (lower * (1 + 5 * (math.sin(wave * s + phase) > 0.5)))

        def rates(_, state, f=f, e=e, z=z, damage_rate=damage_rate):
            s = max(state[0], 0.0)
            return (-e / z * f(s), damage_rate(s))

        end = solve_ivp(rates, (0, t), (s0, 0.0), method="LSODA", rtol=1e-7, atol=1e-10)
        assert end.success
        assert end.y[1, -1] <= z * s0 / (e * lower) * (1 + 1e-5) + 1e-7


@dataclass(frozen=True)
class _Steps:
    """Functions of stress that are constant on each cell (edges[i], edges[i + 1]].

    A rate that is constant on the cells, and zero at the lowest edge, gives a dwell that is
    straight in each cell, so its stress and every integral along it are sums. A creep law may
    jump: with the lower value at the jump itself the dwell exists.
    """

    edges: np.ndarray

    @classmethod
    def draw(cls, rng, low, high):
        cells = rng.integers(2, 30)
        return cls(np.unique([low, high, *rng.uniform(low, high, cells)]))

    def values(self, rng, start):
        """A non-decreasing function: its value at the lowest edge, then one for each cell. It
        jumps in some places and is flat in others."""
        steps = rng.exponential(1.0, len(self.edges) - 1) * rng.integers(0, 2, len(self.edges) - 1)
        return start + np.concatenate(([0.0], np.cumsum(steps)))

    def times(self, relaxing, stiffness, t):
        """The time that a dwell from the highest edge spends in each cell, and at the lowest edge
        (first entry). `relaxing` is the rate that drives the stress; it may be zero in a cell."""
        spent, left = np.zeros(len(self.edges)), t
        for cell in range(len(self.edges) - 1, 0, -1):
            speed = stiffness * relaxing[cell]
            width = self.edges[cell] - self.edges[cell - 1]
            spent[cell] = min(left, width / speed) if speed > 0 else left
            left -= spent[cell]
        spent[0] = left
        return spent

    def stress(self, relaxing, stiffness, t):
        """The stress at the time t."""
        return self.edges[-1] - stiffness * float(relaxing @ self.times(relaxing, stiffness, t))


def _slope(damage, step=1e-4):
    """The derivative of ln(damage) with respect to ln(factor), by central differences."""
    return (damage(1 + step) - damage(1 - step)) / (math.log1p(step) - math.log1p(-step))


def test_clock():
    """Draws (i), (ii) 1500 laws that are non-decreasing, with jumps and flat parts, a start at or
    above the rest stress of either sign, 0 < k1 <= k2 and any g >= 0, and in (ii) a ductility that
    rises and falls with stress; (iii), (iv) 300
    Norton dwells with n1 and m1 of either sign; (v) 200 of them with shelves, and 60 dwells of a
    law that hardens or softens with strain, with and without a primary load, also with creep
    restarted from zero strain, where the rate is infinite at the start."""
    rng = np.random.default_rng(104)
    for case in range(1500):
        primary = case % 2 == 1
        rest = rng.uniform(-2, 2) if case % 3 == 0 else 0.0  # (i) allows any sign
        grid = _Steps.draw(rng, rest, rest + _between(rng, 1e-2, 10))
        stiffness, t = _between(rng, 1e-2, 1e2), _between(rng, 1e-2, 1e3)
        slow = _between(rng, 1e-2, 1e1)
        fast = slow * (1.0 if case % 20 == 0 else _between(rng, 1, 1e3))
        phi = grid.values(rng, 0.0)
        for part in rng.uniform(0, 1, 3):
            assert grid.stress(slow * phi, stiffness, part * t) == pytest.approx(
                grid.stress(fast * phi, stiffness, slow * part * t / fast), abs=1e-9
            )
        spent = [grid.times(k * phi, stiffness, t) for k in (slow, fast)]
        g = _between(rng, 1e-2, 1e2) * rng.uniform(0, 1, phi.size) * rng.integers(0, 2, phi.size)
        assert slow * (g @ spent[0]) <= fast * (g @ spent[1]) * (1 + 1e-9) + 1e-12
        # (ii): the damage counts the whole creep rate, also what the primary load sustains
        f = phi + (rng.uniform(0, 3) if primary else 0.0)
        ductility = np.exp(rng.uniform(-3, 3, phi.size))
        damage = [k * ((f / ductility) @ used) for k, used in zip((slow, fast), spent, strict=True)]
        assert damage[0] <= damage[1] * (1 + 1e-9) + 1e-12

    for case in range(300):
        n, n1, m1 = 1 + _between(rng, 2e-2, 20), rng.uniform(-2, 2), rng.uniform(-5, 5)
        q, p = 1 + m1 - n * n1, n * (1 - n1) + m1
        dwell = _Norton.to_ratio(_drops(rng, n, max(abs(q), abs(p))), n, *_surroundings(rng))
        c = _between(rng, 1e-3, 1e3)
        ductility = _transition(c, n1, m1)

        # S solves the relaxation equation for A = 1, and depends on A t only
        def stress(u, dwell=dwell):
            speed = (dwell.n - 1) * dwell.e / dwell.z
            return (dwell.s0 ** (1 - dwell.n) + speed * u) ** (-1 / (dwell.n - 1))

        if (n - 1) * abs(math.log(dwell.s0)) < 200 and dwell.log_a + math.log(dwell.t) < 200:
            reach = math.exp(dwell.log_a) * dwell.t
            assert math.log(dwell.s0 / stress(reach)) == pytest.approx(dwell.drop, rel=1e-3)
            u = reach * rng.uniform(0.1, 1)
            slope = (stress(u * (1 + 1e-5)) - stress(u * (1 - 1e-5))) / (2e-5 * u)
            assert slope == pytest.approx(-dwell.e / dwell.z * stress(u) ** n, rel=1e-3)
            # the integral over the clock: u = expm1(v) / k
            k = (n - 1) * dwell.e / dwell.z * dwell.s0 ** (n - 1)
            v, weight = _panels(np.linspace(0, math.log1p(k * reach), 400))
            parts = np.log(stress(np.expm1(v) / k)) * p + v - math.log(k)
            clock = parts.max() + math.log(weight @ np.exp(parts - parts.max()))
            clock -= math.log(c) + n1 * dwell.log_a
            assert dwell.log_damage(ductility) == pytest.approx(clock, abs=1e-6)

        def log_end_rate(dwell, ductility):
            log_s = math.log(dwell.s0) - dwell.drop
            log_rate = dwell.log_a + dwell.n * log_s
            return log_rate - float(ductility(log_rate, log_s))

        total = dwell.log_damage(ductility)
        slope = _slope(lambda k, d=dwell, e=ductility: d.scaled(k).log_damage(e))
        end = dwell.t * math.exp(log_end_rate(dwell, ductility) - total)
        assert slope == pytest.approx(end - n1, abs=1e-5 * (1 + end))
        if n1 <= 0:
            assert slope >= -1e-7
        if case >= 200:
            continue
        # (v), Norton: shelves around the values that the ductility takes in the dwell
        logs = [
            ductility(dwell.log_a + n * v, v)
            for v in math.log(dwell.s0) - np.array([0, dwell.drop])
        ]
        middle, spread = np.mean(logs), abs(logs[0] - logs[1]) + 0.1
        lower = middle - spread * rng.uniform(0, 1)
        upper = lower + spread * rng.uniform(0.05, 1)
        if max(abs(lower), abs(upper)) > 300:
            continue
        levels = (math.exp(lower), math.exp(upper))
        shelved = _clamped(ductility, *levels)

        def log_damage(k, dwell=dwell, shelved=shelved, ductility=ductility, levels=levels):
            faster = dwell.scaled(k)
            return faster.log_damage(shelved, _shelf_kinks(faster, ductility, levels))

        kinks = _shelf_kinks(dwell, ductility, levels)
        total = log_damage(1.0)

        def inside(log_rate, log_s, ductility=ductility, lower=lower, upper=upper):
            free = ductility(log_rate, log_s)
            return (free > lower) & (free < upper)

        share = math.exp(dwell.log_damage(shelved, kinks, only=inside) - total)
        end = dwell.t * math.exp(log_end_rate(dwell, shelved) - total)
        near = min(abs(v - dwell.drop) for v in kinks) < 1e-3 * dwell.drop
        if not near:  # the difference quotient would straddle the kink
            assert _slope(log_damage) == pytest.approx(end - n1 * share, abs=1e-4 * (1 + end))

    for case in range(60):
        n, m, wave = rng.uniform(1, 9), rng.uniform(-1, 3), rng.uniform(0, 0.8) * (case % 3 == 0)
        scale, size, floor = _between(rng, 1e-2, 1), _between(rng, 1e-2, 1e2), 0.0
        if case % 2:
            floor = rng.uniform(0.1, 1.0)
            if m < 0:  # a softening law held by a primary load creeps by exp(size / scale)
                scale = max(scale, 2 * size)
        before, power, first = scale, 1.0, 0.0
        if case % 4 > 1:  # restarted: with t = v^(m + 1) the strain is regular in v from the start
            m = abs(m) + 0.1
            before, power, first = 0.0, m + 1, 1e-6

        def law(s, crept, n=n, m=m, wave=wave, before=before, scale=scale, size=size):
            """Positive and continuous for s > 0. With a wave it does not always rise with s."""
            return size * s**n * (1 + wave * math.sin(9 * s)) * (scale / (before + crept)) ** m

        n1, m1 = rng.uniform(-1, 1.5), rng.uniform(-3, 3)
        stiffness = _between(rng, 1e-1, 1e1)
        c = _between(rng, 0.3, 3) * size**-n1
        lower = _between(rng, 0.1, 1)
        upper = lower * _between(rng, 1.2, 20)

        def run(
            k,
            length=1.0,
            law=law,
            floor=floor,
            stiffness=stiffness,
            c=c,
            n1=n1,
            m1=m1,
            shelf=(lower, upper),
            power=power,
            first=first,
        ):
            """The stress and the creep strain at the end, the damage and the part of it that
            accumulates between the shelves, for a dwell from s0 = 1, and the last damage rate."""

            def rates(v, state):
                pace = power * v ** (power - 1)  # dt / dv
                s, crept = max(state[0], 1e-12), state[1]  # a rejected trial step may overshoot
                rate = k * law(s, crept)
                held = k * law(floor, crept) if floor else 0.0
                free = c * rate**n1 * s**-m1
                harm = pace * rate / max(shelf[0], min(shelf[1], free))
                inside = harm * (shelf[0] < free < shelf[1])
                return -stiffness * pace * (rate - held), pace * rate, harm, inside

            crept, held = 0.0, law(floor, 1.0) / law(1.0, 1.0) if floor else 0.0
            if first:  # strain^(m + 1) / (m + 1) = (rate at unit strain) * t while s = s0
                crept = (power * k * law(1.0, 1.0)) ** (1 / power) * first
            last = length ** (1 / power)
            start = (1 - stiffness * crept * (1 - held), crept, 0, 0)
            end = solve_ivp(rates, (first, last), start, "DOP853", rtol=1e-9, atol=1e-12)
            state = end.y[:, -1]
            assert end.success
            return state, rates(last, state)[2] / (power * last ** (power - 1))

        step = 1e-3
        (state, harm), (up, _), (down, _) = (run(k) for k in (1.0, 1 + step, 1 - step))
        if min(end[0] for end in (state, up, down)) < 1e-6:
            continue  # the stress has relaxed into the error of the solver
        slope = (up[2] - down[2]) / (2 * step)
        assert slope == pytest.approx(harm - n1 * state[3], abs=2e-3 * (harm + state[2]))
        # one history: the factor k at the time t is the factor 1 at the time k t
        k, part = _between(rng, 0.2, 5), rng.uniform(0.1, 1)
        faster, longer = run(k, part)[0], run(1.0, k * part)[0]
        assert faster[:2] == pytest.approx(longer[:2], abs=1e-6)


def test_conservative_law():
    """Draws (i) 150 triples n > 1, 0 < n1 < 1, m1 >= 0 with bands on either side of the worst law,
    across it, close to it and with an end exactly at it; (ii) 150 with n1 <= 0 and m1 of either
    sign; (iii) 150 with n1 >= 1 and p >= 0, and 500 pairs of laws with jumps, f2 <= f1; (iv) 150
    pairs of ductilities with one q and one C A^n1, each on three dwells."""
    rng = np.random.default_rng(105)
    for case in range(150):
        n = 1 + _between(rng, 2e-2, 20)
        n1, m1 = rng.uniform(0.02, 0.98), max(0.0, rng.uniform(-1, 6))
        q = 1 + m1 - n * n1
        place, ductility = _surroundings(rng), _transition(_between(rng, 1e-3, 1e3), n1, m1)
        worst = _worst_drop(n, n1, m1)
        limit = 250 / max(n - 1, abs(q), abs(n * (1 - n1) + m1))
        slow = min(worst * _between(rng, *((0.7, 1.4) if case % 3 else (1e-2, 5))), 0.5 * limit)
        fast = min(slow * _between(rng, 1.05, 30), limit)
        exact = case % 5 < 2 and 1.5 * worst < limit
        if exact:
            slow, fast = (worst, 1.5 * worst) if case % 5 else (0.5 * worst, worst)
        slowest, fastest = (_Norton.to_ratio(y, n, *place) for y in (slow, fast))
        width = fastest.log_a - slowest.log_a
        peak = np.clip(_Norton.to_ratio(worst, n, *place).log_a - slowest.log_a, 0, width)
        factors = np.exp(np.unique([*np.linspace(0, width, 40), peak]))
        band = np.array([slowest.scaled(k).log_damage(ductility) for k in factors])
        if exact or min(abs(slow - worst), abs(fast - worst)) > 0.05 * worst:
            assert (band[-1] >= band.max() - 1e-10) == (fast <= worst)
            assert (band[0] >= band.max() - 1e-10) == (slow >= worst)

    for part in range(2):
        for case in range(150):
            n = 1 + _between(rng, 2e-2, 20)
            if part == 0:
                n1, m1 = (0.0 if case % 3 == 0 else -_between(rng, 1e-3, 3)), rng.uniform(-6, 6)
            else:
                n1 = 1.0 if case % 3 == 0 else 1 + _between(rng, 1e-3, 3)
                m1 = n * (n1 - 1) + (0.0 if case % 5 == 0 else rng.uniform(0, 6))  # p >= 0
            q = 1 + m1 - n * n1
            dwell = _Norton.to_ratio(_drops(rng, n, abs(q)), n, *_surroundings(rng))
            ductility = _transition(_between(rng, 1e-3, 1e3), n1, m1)
            damages = [dwell.scaled(k).log_damage(ductility) for k in np.geomspace(1e-3, 1.0, 12)]
            change = np.diff(damages) * (1 if part == 0 else -1)
            assert np.all(change >= -1e-9), (n, n1, m1)

    for _ in range(500):
        grid = _Steps.draw(rng, 0.0, _between(rng, 1e-2, 10))
        stiffness, t = _between(rng, 1e-2, 1e2), _between(rng, 1e-2, 1e3)
        faster = grid.values(rng, 0.0)
        slower = np.minimum(faster, grid.values(rng, 0.0) * _between(rng, 0.1, 10))
        for part in rng.uniform(0, 1, 4):
            stresses = [grid.stress(f, stiffness, part * t) for f in (slower, faster)]
            assert stresses[0] >= stresses[1] - 1e-9
        rate = grid.values(rng, rng.uniform(-3, 1))  # any sign: the text only asks for the rise
        damages = [rate @ grid.times(f, stiffness, t) for f in (slower, faster)]
        assert damages[0] >= damages[1] - 1e-9 * (1 + np.abs(rate).max() * t)

    for _ in range(150):
        n, log_a = 1 + _between(rng, 2e-2, 20), rng.uniform(-10, 10)
        pairs = []
        q, log_ca = rng.uniform(-10, 10), rng.uniform(-5, 5)
        for n1 in rng.uniform(-2, 2, 2):
            pairs.append(_transition(math.exp(log_ca - n1 * log_a), n1, q - 1 + n * n1))
        for _ in range(3):
            e, z, s0, _ = _surroundings(rng)
            unit = _Norton.to_ratio(_drops(rng, n, abs(q)), n, e, z, s0, 1.0)
            dwell = _Norton(log_a, n, e, z, s0, math.exp(unit.log_a - log_a))
            one, other = (dwell.log_damage(ductility) for ductility in pairs)
            assert one == pytest.approx(other, abs=1e-7)


def _held(c, n1, m1, a, s0):
    """ln of C rate^n1 s^(-m1) exp(-a s0 / s)."""
    free = _transition(c, n1, m1)
    return lambda log_rate, log_s: free(log_rate, log_s) - a * np.exp(math.log(s0) - log_s)


def _critical(n, n1, m1):
    """The smallest a >= 0 at which the damage never falls as A rises, from the sign of its
    derivative with respect to x: x^q (1 - x^(n-1)) - n1 (n - 1) I >= 0 for every x, with I the
    integral of r^(q-1) exp(-a (1/x - 1/r)) from x to 1. The best x is found on a grid."""
    q = 1 + m1 - n * n1

    def lowest(a):
        gaps = []
        for y in np.geomspace(1e-3, min(60 / max(n - 1, abs(q), 1), 12), 200):
            v, weight = _panels(np.linspace(0, y, 9))  # r = exp(-v)
            fading = np.exp(q * (y - v) - a * (math.exp(y) - np.exp(v)))
            gaps.append((-math.expm1(-(n - 1) * y) - n1 * (n - 1) * (weight @ fading)) / y)
        return min(gaps)

    top = 1 + m1 - n1
    assert lowest(top) > -1e-9
    assert lowest(0.0) < 0
    return brentq(lowest, 0.0, top, xtol=1e-9) if lowest(top) > 0 else top


def test_constraint():
    """Draws (i) 300 dwells with n > 1, a >= 0 (zero included), n1 and m1 of either sign; (ii) 150
    with n1 < 1 and a at or above 1 + m1 - n1; (iii) 150 with n1 <= 1 (one included) and a > 0;
    (iv) 15 triples with 0 < n1 < 1 and m1 >= 0, each with a = 0, a anywhere below a_c, just
    below it, just above it and up to eleven times as large."""
    rng = np.random.default_rng(106)

    def draw(n, n1, m1, a, deepest=8.0):
        steep = max(n - 1, abs(1 + m1 - n * n1))
        drop = _between(rng, 1e-4, min(deepest, 250 / steep, math.log1p(300 / (a + 1e-9))))
        dwell = _Norton.to_ratio(drop, n, *_surroundings(rng))
        return dwell, _held(_between(rng, 1e-3, 1e3), n1, m1, a, dwell.s0)

    for case in range(300):
        n, n1, m1 = 1 + _between(rng, 2e-2, 20), rng.uniform(-2, 2), rng.uniform(-5, 5)
        a = 0.0 if case % 5 == 0 else _between(rng, 1e-3, 30)
        dwell, ductility = draw(n, n1, m1, a)
        drop, q = dwell.drop, 1 + m1 - n * n1
        s, weight = _panels(np.exp(-np.linspace(drop, 0, 400)))
        parts = (q - 1) * np.log(s) + a * (1 / s - 1)
        curve = parts.max() + math.log(weight @ np.exp(parts - parts.max()))
        grown = (n - 1) * drop + math.log(-math.expm1(-(n - 1) * drop)) - math.log(n - 1)
        predicted = _log_reference(dwell, ductility) - n1 * grown + curve
        assert dwell.log_damage(ductility) == pytest.approx(predicted, abs=1e-6)
        if a == 0:
            assert predicted == pytest.approx(
                _log_reference(dwell, ductility) + _log_curve(drop, n, n1, m1), abs=1e-6
            )

    for case in range(150):
        n, n1, m1 = 1 + _between(rng, 2e-2, 20), 1 - _between(rng, 1e-2, 3), rng.uniform(-5, 5)
        least = max(0.0, 1 + m1 - n1)
        a = least if case % 2 else least + _between(rng, 1e-3, 5)
        dwell, ductility = draw(n, n1, m1, a)
        damages = [dwell.scaled(k).log_damage(ductility) for k in np.geomspace(1e-4, 1, 15)]
        assert np.all(np.diff(damages) > 0), (n, n1, m1, a)

    for case in range(150):
        n, m1 = 1 + _between(rng, 2e-2, 20), rng.uniform(-5, 5)
        n1, a = 1.0 if case % 3 == 0 else 1 - _between(rng, 1e-3, 3), _between(rng, 1e-2, 5)
        place, c = _surroundings(rng), _between(rng, 1e-3, 1e3)
        # far enough out the damage passes any level, here 1e6 times the reference damage
        deepest = min(math.log(600 / a), 600 / max(n - 1, abs(1 + m1 - n * n1)))
        reached = [
            dwell.log_damage(_held(c, n1, m1, a, dwell.s0))
            - _log_reference(dwell, _held(c, n1, m1, a, dwell.s0))
            for dwell in (_Norton.to_ratio(y, n, *place) for y in np.linspace(0.1, deepest, 60))
        ]
        if deepest == math.log(600 / a):
            assert max(reached) > math.log(1e6), (n, n1, m1, a)

    for _ in range(15):
        n, n1 = 1 + _between(rng, 0.1, 15), rng.uniform(0.05, 0.95)
        m1 = max(0.0, rng.uniform(-1, 5))
        critical = _critical(n, n1, m1)
        assert 0 < critical <= 1 + m1 - n1
        for _ in range(2):  # the same a_c for other E, Z, s0, T, C
            place, c = _surroundings(rng), _between(rng, 1e-3, 1e3)
            drops = np.geomspace(1e-3, min(60 / max(n - 1, abs(1 + m1 - n * n1), 1), 12), 60)
            falls = []
            shares = (0.0, rng.uniform(0, 0.9), 0.9, 1.02, 1 + _between(rng, 0.02, 10))
            for a in (share * critical for share in shares):
                damages = []
                for y in drops:
                    dwell = _Norton.to_ratio(y, n, *place)
                    damages.append(dwell.log_damage(_held(c, n1, m1, a, dwell.s0)))
                falls.append(np.min(np.diff(damages)) < -1e-10)
            assert falls == [True, True, True, False, False], (n, n1, m1, critical)


def _solved(rates, start, end, tol=1e-10):
    """The states at `end` and as a function on [0, end] of an initial value problem."""
    run = solve_ivp(rates, (0.0, end), start, "LSODA", rtol=tol, atol=1e-13, dense_output=True)
    assert run.success, run.message
    return run.y[:, -1], run.sol


def _rising_curve(rng, low, high, zero=None):
    """A continuous function that does not decrease: flat, gentle and steep pieces."""
    knots = np.linspace(low, high, 9)
    if zero is not None:
        knots = np.unique([*knots, zero])
    pieces = len(knots) - 1
    steps = _log(rng, 1e-2, 1e2, pieces) * (rng.random(pieces) < 0.7)
    values = np.append(0.0, np.cumsum(steps))
    offset = 0.0 if zero is None else np.interp(zero, knots, values)
    return lambda x: np.interp(x, knots, values) - offset


def _smde_damage_rate(stress, n, n1, m1, shelves):
    """f / ductility at a positive stress for A = C = 1: no shelves, constant shelves or R5."""
    rate = stress**n
    ductility = rate**n1 * stress**-m1
    if shelves[0] == "constant":
        ductility = np.maximum(shelves[1], np.minimum(shelves[2], ductility))
    elif shelves[0] == "R5":
        lower = np.minimum(shelves[1], shelves[2] * stress ** -shelves[3])
        ductility = np.maximum(ductility, lower)
    return rate / ductility


def _smde_dwell_damage(start, floor, z, n, n1, m1, shelves):
    """The damage of a Norton dwell of length 1 with a primary load; Z / (E A) is z start^(n-1)."""

    def rates(_, state):
        stress = max(state[0], 0.0)
        damage = _smde_damage_rate(stress, n, n1, m1, shelves) if stress > 1e-60 else 0.0
        return [-(stress**n - floor**n) * start ** (1 - n) / z, damage]

    return _solved(rates, [start, 0.0], 1.0)[0][1]


def _smde_norton_damage(start, clock, n, n1, m1):
    """The damage without shelves and without primary load, from @eq:norton with n > 1."""

    def rate(t):
        return _smde_damage_rate(_norton(start, n, clock * t), n, n1, m1, ("none",))

    return quad(rate, 0, 1, epsabs=0, epsrel=1e-10, limit=500)[0]


def test_direction():
    """With shelves: draws n > 0, any n_1 and m_1 with p >= 0, both shelf forms with the two shelf
    constants in either order, a primary load anywhere in [0, start stress] or none, and three
    follow-up factors, some a factor 1e4 apart.
    Without shelves and primary load: draws n > 1 and p below, at and above zero, and checks both
    directions of the "if and only if". A = C = 1 fix the units."""
    rng = np.random.default_rng(1)
    stresses = np.geomspace(1e-3, 1e3, 400)
    for case in range(120):
        n = 1.0 if case % 10 == 0 else _log(rng, 0.2, 15)
        m1 = rng.uniform(-4, 6)
        p = 0.0 if case % 7 == 0 else _log(rng, 1e-2, 10)
        n1 = 1 + (m1 - p) / n
        low, high = _log(rng, 1e-3, 1e3, 2)
        if rng.random() < 0.5:
            shelves = ("constant", low, high)
        else:
            shelves = ("R5", low, high, rng.choice([0.0, rng.uniform(0, 5)]))
        for form in (("none",), shelves):
            rates = _smde_damage_rate(stresses, n, n1, m1, form)
            assert np.all(np.diff(rates) >= -1e-9 * rates[1:])

        start = _log(rng, 0.1, 10)
        floor = start * rng.choice([0.0, 0.0, 1.0, rng.random()])
        factors = np.sort(_log(rng, 1e-3, 1e4, 3))
        damages = [_smde_dwell_damage(start, floor, z, n, n1, m1, shelves) for z in factors]
        assert np.all(np.diff(damages) >= -1e-6 * np.array(damages[1:])), (n, n1, m1, damages)

    for case in range(240):
        n, m1 = 1 + _log(rng, 1e-2, 14), rng.uniform(-4, 6)
        p = [-_log(rng, 1e-2, 5), 0.0 if case % 14 == 1 else _log(rng, 1e-2, 10)][case % 2]
        n1 = 1 + (m1 - p) / n
        rates = _smde_damage_rate(stresses, n, n1, m1, ("none",))
        assert np.all(np.diff(rates) >= -1e-9 * rates[1:]) == (p >= 0)
        start = _log(rng, 0.1, 10)
        clock = _log(rng, 1e-2, 1e2) * start ** (1 - n)
        clocks = (clock, clock / _log(rng, 1.1, 1e3))
        damages = [_smde_norton_damage(start, c, n, n1, m1) for c in clocks]
        assert (damages[1] >= damages[0] * (1 - 1e-9)) == (p >= 0), (n, n1, m1, damages)


def test_proportional():
    """Draws laws from zero at zero stress (powers from 0.2 to 12, thresholds, piecewise linear
    laws with flat pieces), reciprocal ductilities that rise, fall and vanish, start stresses with
    zero among them, and pairs of factors with equal ones among them. For powers of 1 and more the
    stress stays above zero, and the reciprocal may be a power that is infinite at zero stress."""
    rng = np.random.default_rng(2)
    for case in range(200):
        start = 0.0 if case % 20 == 0 else _log(rng, 0.1, 10)
        kind, n = case % 3, _log(rng, 0.2, 12)
        threshold, bent = start * rng.random(), _rising_curve(rng, 0.0, 10.0)

        def law(s, kind=kind, n=n, threshold=threshold, bent=bent):
            return [max(s, 0.0) ** n, max(s - threshold, 0.0) ** n, bent(max(s, 0.0))][kind]

        heights = _log(rng, 1e-2, 1e2, 7) * (rng.random(7) < 0.7)
        knots = np.linspace(0.0, max(start, 0.1), 7)
        power = rng.uniform(-12, 6) if kind == 0 and n >= 1 and start > 0 else None

        def reciprocal(s, knots=knots, heights=heights, power=power):
            return np.interp(s, knots, heights) if power is None else s**power

        scale = max(law(start), 1e-3) / max(start, 0.1)
        low, high = np.sort(_log(rng, 1e-3, 1e3, 2)) * scale
        over_factor = []
        for z in (low, high if case % 9 else low):

            def rates(_, state, z=z, law=law, reciprocal=reciprocal):
                rate = law(state[0])
                return [-rate / z, rate * reciprocal(state[0]) / z]

            over_factor.append(_solved(rates, [start, 0.0], 1.0)[0][1])
        slack = 1e-6 * (start * heights.max() if power is None else over_factor[0]) + 1e-12
        assert over_factor[1] <= over_factor[0] + slack, (case, over_factor)


class _Hardening:
    """A dwell over the time [0, 1] whose creep rate F depends on the creep strain, @eq:hardfloor.

    `slowness(stress, strain)` is 1 / F, which stays finite at the start. The clock runs at the
    rate 1 + F, so that neither an infinite rate nor a very low one is singular. The states are
    the time, the creep strain of the dwell, the logarithm of the stress and the damage."""

    def __init__(self, slowness, start, strain, floor, z, ductility):
        self.slowness, self.strain = slowness, strain

        def rates(_, state):
            _, crept, log_stress, _ = state
            stress = np.exp(log_stress)
            total = strain + max(crept, 1e-15 * strain, 1e-30)
            slow = slowness(stress, total)
            creep = 1 / (1 + slow)
            relaxing = creep if floor is None else creep * (1 - slow / slowness(floor, total))
            return [slow * creep, creep, -relaxing / (z * stress), creep / ductility(slow, stress)]

        def over(_, state):
            return state[0] - 1.0

        def relaxed(_, state):  # the creep strain left is then below 1e-13 z
            return state[2] + 30.0

        over.terminal = relaxed.terminal = True
        run = solve_ivp(
            rates,
            (0, 1e4),
            [0, 0, np.log(start), 0],
            "LSODA",
            rtol=1e-9,
            atol=1e-13,
            dense_output=True,
            events=[over, relaxed],
            max_step=1.0,
        )
        assert run.status == 1, run.message
        self.clock, self.passed, self.states, self.damage = run.t, run.y[0], run.sol, run.y[3, -1]

    def at(self, times):
        """Creep strain, stress and creep rate at the given instants."""
        later = np.clip(np.searchsorted(self.passed, times), 1, len(self.clock) - 1)
        low, high = self.clock[later - 1], self.clock[later]
        for _ in range(35):
            middle = (low + high) / 2
            early = self.states(middle)[0] < times
            low, high = np.where(early, middle, low), np.where(early, high, middle)
        _, crept, log_stress, _ = self.states(high)
        stress = np.exp(log_stress)
        return crept, stress, 1 / self.slowness(stress, self.strain + crept)


def _two_stage_law(rng, start):
    """The reciprocal of the larger of A s^n / e^m and B s^k, 1 <= k <= n and m >= 0."""
    n = 1 + rng.choice([0.0, _log(rng, 1e-2, 1), _log(rng, 1e-2, 14)])
    k = rng.choice([1.0, n, rng.uniform(1, n)])
    m = rng.choice([0.0, *_log(rng, 0.1, 6, 3)])
    a, b = _log(rng, [1e-3, rng.choice([1e-3, 1e-1])], [1e1, 1e3]) * start ** -np.array([n, k])
    return lambda s, e: np.minimum(e**m * s**-n / a, s**-k / b)


def _quotient_law(rng, start, floor, strain):
    """The reciprocal of a(s) / c(e): both rise, c may be zero at the start."""
    rise, fall = _rising_curve(rng, 0.0, start), _rising_curve(rng, strain, strain + 50.0, strain)
    a0, c0 = rng.choice([1e-2, 1.0]) - rise(floor), rng.choice([0.0, 1.0])
    power = _log(rng, 0.1, 4)
    return lambda s, e: (c0 + (e - strain) ** power + fall(e)) / (a0 + rise(s))


def _table_law(rng, start, floor, strain):
    """The reciprocal of g(e) + h(s, e), interpolated from random tables: g > 0 does not rise; h is
    zero at the primary stress, does not fall with stress and does not rise with strain. Every law
    that part (ii) allows has this form at and above the primary stress."""
    stresses = np.linspace(floor, start, 7)
    strains = strain + np.append(0, np.geomspace(1e-3, 50, 9))
    table = _log(rng, 1e-3, 1e2, (7, 10)) * (rng.random((7, 10)) < 0.4)
    table[0] = 0.0
    table = np.maximum.accumulate(np.maximum.accumulate(table, 0)[:, ::-1], 1)[:, ::-1]
    values = table + np.sort(_log(rng, 1e-3, 1e1, 10))[::-1]

    def slowness(s, e):
        s, e = np.minimum(np.maximum(s, floor), start), np.minimum(e, strains[-1])
        i = np.maximum(np.searchsorted(stresses, s) - 1, 0)
        j = np.maximum(np.searchsorted(strains, e) - 1, 0)
        u = (s - stresses[i]) / (stresses[i + 1] - stresses[i])
        v = (e - strains[j]) / (strains[j + 1] - strains[j])
        low = values[i, j] * (1 - v) + values[i, j + 1] * v
        high = values[i + 1, j] * (1 - v) + values[i + 1, j + 1] * v
        return 1 / (low * (1 - u) + high * u)

    return slowness


def test_primary_hardening():
    """Part (i): draws n, k, m with k = 1, k = n and m = 0 among them, a strain at the start that
    may be zero, n_1 <= 1, m_1 >= 0 and the two shelves in either order. Part (ii): draws the law of
    part (i), separable laws and laws from random monotone tables, primary stresses up to the start
    stress, and ductilities of stress only. All of these laws are continuous in stress and strain
    together. The primary stress is positive in all draws. For the separable laws and the tables
    this only fixes the zero of the stress, which nothing else depends on. Part (iii): integrates
    the printed example."""
    rng = np.random.default_rng(3)
    times = np.concatenate([np.geomspace(1e-6, 1e-1, 8), np.linspace(0.2, 1, 8)])
    for case in range(160):
        start = _log(rng, 0.1, 10)
        strain = rng.choice([0.0, _log(rng, 1e-3, 3)])
        if case < 90:
            floor, slowness = None, _two_stage_law(rng, start)
            n1, m1 = rng.choice([1.0, rng.uniform(-1, 1)]), rng.choice([0.0, rng.uniform(0, 5)])
            c = _log(rng, 1e-2, 1e2) * start**m1
            low, high = _log(rng, 1e-3, 1e3, 2)

            def ductility(slow, stress, n1=n1, m1=m1, c=c, low=low, high=high):
                return max(low, min(high, c * max(slow, 1e-200) ** -n1 * stress**-m1))
        else:
            floor = start * rng.choice([1e-2, 1.0, *rng.uniform(0.01, 1, 8)])
            if case % 3 == 0:
                slowness = _two_stage_law(rng, start)
            elif case % 3 == 1 or floor == start:
                slowness = _quotient_law(rng, start, floor, strain)
            else:
                slowness = _table_law(rng, start, floor, strain)
            softer = _rising_curve(rng, 0.0, start)

            def ductility(_, stress, softer=softer):
                return 1 / (1e-2 + softer(stress))

        z = _log(rng, 1e-2, 1e1) / start
        less, more = (
            _Hardening(slowness, start, strain, floor, factor, ductility)
            for factor in (z, z * _log(rng, 1.01, rng.choice([2, 2, 1e3])))
        )
        (e1, s1, r1), (e2, s2, r2) = less.at(times), more.at(times)
        assert np.all(e1 <= e2 * (1 + 1e-6) + 1e-9), (case, e1 / e2)
        assert np.all(s1 <= s2 * (1 + 1e-6) + 1e-9), (case, s1 / s2)
        assert less.damage <= more.damage * (1 + 1e-6), (case, less.damage, more.damage)
        if case < 90:
            assert np.all((r1 <= r2 * (1 + 1e-5)) | (s1 < 1e-12)), (case, r1 / r2)

    # the example of part (iii) with its dwell of 240 as the unit of time
    example = [
        _Hardening(
            lambda s, e: e / (240 * s**2),
            201.0,
            0.0,
            1.0,
            z / 100,
            lambda slow, _: min(max(1 / (240 * slow), 1.0), 100.0),
        ).damage
        for z in (1.0, 10.0)
    ]
    assert example[0] >= 19 > 15 >= example[1], example


def test_comparison():
    """Draws pairs of functions that are piecewise linear in t - a, or in its square root and so
    without a right derivative at a, in exact arithmetic. It keeps the pairs that meet the printed
    condition at every corner and between any two corners or crossings."""
    rng = random.Random(4)
    kept = touching = 0
    for case in range(8000):
        corners = [Fraction(0)]
        u, v = [Fraction(-rng.choice([0, 0, 1, 3, 8]))], [Fraction(0)]
        slopes = []
        for _ in range(rng.randint(1, 6)):
            span, rises = Fraction(rng.randint(1, 6), 2), (rng.randint(-4, 4), rng.randint(-4, 4))
            corners.append(corners[-1] + span)
            u.append(u[-1] + span * rises[0])
            v.append(v[-1] + span * rises[1])
            slopes.append(rises)

        def broken(x, values, which, corners=corners, slopes=slopes):
            """The value at x and the right derivative there, with respect to x."""
            piece = min(bisect_right(corners, x), len(slopes)) - 1
            slope = slopes[piece][which]
            return values[piece] + slope * (x - corners[piece]), slope

        crossings = [
            left + (v[i] - u[i]) / Fraction(slopes[i][0] - slopes[i][1])
            for i, left in enumerate(corners[:-1])
            if (u[i] - v[i]) * (u[i + 1] - v[i + 1]) < 0
        ]
        special = sorted({*corners, *crossings})
        met = True
        for x in [*special[1:-1], *((left + right) / 2 for left, right in pairwise(special))]:
            (at_u, slope_u), (at_v, slope_v) = broken(x, u, 0), broken(x, v, 1)
            chain = 1 if case % 2 else 1 / (2 * x)  # dx/dt, where x = t - a or t - a = x^2
            met &= at_u <= at_v or slope_u * chain <= slope_v * chain
        if met:
            kept += 1
            touching += any(p == q for p, q in zip(u[1:], v[1:], strict=True))
            assert all(p <= q for p, q in zip(u, v, strict=True)), (corners, slopes, u[0])
    assert kept > 1000 and touching > 100


def _step_law(rng, cuts):
    """A non-decreasing step law: one value between each two cuts, and at a cut the value of the
    side nearer to zero, or zero between two signs, so that a dwell exists through every cut."""
    values = sorted(
        Fraction(rng.choice([-3, -1, 0, 0, 1, 2, 5, 9, 40])) for _ in range(len(cuts) + 1)
    )

    def law(stress):
        left, right = values[bisect_left(cuts, stress)], values[bisect_right(cuts, stress)]
        return sorted((left, Fraction(0), right))[1]

    return law


def _step_dwell(law, cuts, over_z, start, length):
    """The exact dwell of a step law: the corners of the stress history. `over_z` is E / Z on
    [0, 1), [1, 2) and so on."""
    corners = [(Fraction(0), start)]
    while corners[-1][0] < length:
        time, stress = corners[-1]
        speed = -over_z[int(time)] * law(stress)
        spans = [min(Fraction(int(time) + 1), length) - time]
        if speed:
            ahead = [cut for cut in cuts if (cut - stress) * speed > 0]
            spans += [(cut - stress) / speed for cut in ahead]
        corners.append((time + min(spans), stress + speed * min(spans)))
    return corners


def _along(corners, time):
    """The stress of a history of straight pieces at an instant."""
    i = min(bisect_right([t for t, _ in corners], time), len(corners) - 1)
    (t0, s0), (t1, s1) = corners[i - 1], corners[i]
    return s0 + (s1 - s0) * (time - t0) / (t1 - t0)


def _lifted(law, by):
    return lambda stress: law(stress) + by


def _norton_excess(n, floor, start):
    """Norton's rate above the rate at the primary stress; the power is odd. It is 1 at `start`
    without a primary load."""

    def power(stress):
        return np.sign(stress) * np.abs(stress / start) ** n

    return lambda stress: power(stress) - power(floor)


def test_basics():
    """(i), (ii): draws step laws with flat pieces and jumps, zeros of both signs and factors that
    change with time, in exact arithmetic; two dwells from starts a little apart never move apart.
    (iii): draws continuous laws with and without a zero. (iv): draws n from 1.01 to 20. (v): draws
    piecewise linear laws and Norton's with n >= 1 with a factor that varies with time, and
    Norton's with a constant factor and a primary load of either sign, and checks that the solution
    fulfils the integrated equation up to the end."""
    draw = random.Random(5)
    for _ in range(400):
        cuts = sorted(draw.sample(range(-8, 9), 7))
        law = _step_law(draw, cuts)
        over_z = [Fraction(draw.choice([1, 1, 3, 10]), draw.choice([1, 4, 20])) for _ in range(6)]
        start, apart = Fraction(draw.randint(-16, 16), 2), Fraction(1, draw.choice([1, 10, 10**6]))
        length = Fraction(draw.randint(1, 12), 2)
        first, second = (_step_dwell(law, cuts, over_z, s, length) for s in (start, start + apart))
        gaps = [_along(second, t) - _along(first, t) for t in sorted(dict([*first, *second]))]
        assert all(0 <= late <= early for early, late in pairwise(gaps)), gaps
        zeros = [s for s in (Fraction(i, 4) for i in range(-40, 41)) if law(s) == 0 and s <= start]
        for zero in zeros:
            assert all(early >= late >= zero for (_, early), (_, late) in pairwise(first))

    rng = np.random.default_rng(5)
    nodes, weights = np.polynomial.legendre.leggauss(8)
    for case in range(120):
        start = rng.uniform(-3, 3) if case % 2 else _log(rng, 0.1, 10)
        steady = case % 3 == 0
        zero = start if case % 15 == 0 else start - _log(rng, 1e-3, 3)
        if case % 2:
            law = _rising_curve(rng, start - 4, start + 1, zero)
            if steady and case % 4 == 1:  # part (iii) asks for no zero
                law = _lifted(law, 0.1 - law(start - 4))
        else:
            zero = zero if case % 4 else 0.0
            law = _norton_excess(rng.choice([1.0, 1 + _log(rng, 1e-2, 14)]), zero, start)
        varies = not steady and (case % 2 or zero == 0.0)
        speeds = _log(rng, 1e-2, 1e2) * (rng.uniform(0.1, 3, 5) if varies else np.ones(5))

        def over_z(t, speeds=speeds):
            return np.interp(t, np.linspace(0, 1, 5), speeds)

        _, history = _solved(lambda t, s, law=law, z=over_z: [-z(t) * law(s[0])], [start], 1.0)
        edges = np.unique([*history.ts, *np.linspace(0, 1, 101)])
        half = np.diff(edges)[:, None] / 2
        inner = edges[:-1, None] + half * (1 + nodes)
        stresses = history(inner.ravel())[0].reshape(inner.shape)
        at_edges = history(edges)[0]
        slack = 1e-6 * (abs(start) + 1)
        relaxed = np.cumsum((over_z(inner) * law(stresses) * weights * half).sum(1))
        assert np.all(abs(start - relaxed - at_edges[1:]) < slack), case
        if steady:
            crept = np.cumsum((law(stresses) * weights * half).sum(1))
            assert np.all(abs(crept - (start - at_edges[1:]) / speeds[0]) < slack / speeds[0]), case
        if not (steady and case % 4 == 1):
            assert np.all(np.diff(at_edges) <= slack) and np.all(at_edges >= zero - slack), case

    for _ in range(60):
        n, start = 1 + _log(rng, 1e-2, 19), _log(rng, 1e-2, 1e3)
        rate = _log(rng, 1e-3, 1e3)  # E A start^(n-1) / Z
        _, history = _solved(lambda _, x, n=n, rate=rate: [-rate * max(x[0], 0) ** n], [1.0], 1.0)
        times = np.linspace(0, 1, 21)
        printed = (start ** (1 - n) + (n - 1) * rate * start ** (1 - n) * times) ** (-1 / (n - 1))
        assert np.allclose(printed / start, history(times)[0], rtol=1e-6, atol=1e-9)


def test_ordering():
    """Draws two step laws, two histories of the factor and two start stresses, of either sign, in
    exact arithmetic. The second law is below the first only along the second history, and the
    first has a zero at or below its start stress."""
    rng = random.Random(6)
    kept = apart = 0
    for _ in range(6000):
        cuts = sorted(rng.sample(range(-8, 9), 7))
        faster, slower = _step_law(rng, cuts), _step_law(rng, cuts)
        quick = [Fraction(rng.choice([1, 1, 3, 10]), rng.choice([1, 4, 20])) for _ in range(5)]
        slow = [x / rng.choice([1, 1, 2, 7]) for x in quick]  # Z_1 <= Z_2 at every instant
        low = Fraction(rng.randint(-16, 16), 2)
        high = low + rng.choice([0, 0, Fraction(1, 3), 2])
        length = Fraction(rng.randint(1, 10), 2)
        first = _step_dwell(faster, cuts, quick, low, length)
        second = _step_dwell(slower, cuts, slow, high, length)
        quarters = [Fraction(i, 4) for i in range(-60, 61)]
        ends = sorted((second[0][1], second[-1][1]))
        passed = [*ends, *(s for s in quarters if ends[0] <= s <= ends[1])]
        passed += [(s + r) / 2 for s, r in pairwise(sorted(passed))]
        if not any(faster(s) == 0 for s in quarters if s <= low):
            continue
        if any(slower(s) > faster(s) for s in passed):
            continue
        kept += 1
        times = sorted(dict([*first, *second]))
        apart += _along(first, times[-1]) < _along(second, times[-1])
        assert all(_along(first, t) <= _along(second, t) for t in times), (first, second)
    assert kept > 1000 and apart > 500, (kept, apart)
