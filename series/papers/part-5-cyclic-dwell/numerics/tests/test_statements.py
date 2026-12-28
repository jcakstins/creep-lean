"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion."""

import math
from collections.abc import Callable
from dataclasses import dataclass
from functools import partial
from itertools import pairwise

import mpmath
import numpy as np
import pytest
from mpmath import mpf
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def spread(rng: np.random.Generator, low: float, high: float) -> float:
    """A number spread evenly over the decades from `low` to `high`."""
    return float(math.exp(rng.uniform(math.log(low), math.log(high))))


# ---------------------------------------------------------------- slices, sections and dwells


def strained(stress: float, modulus: float, limit: float, steps) -> tuple[float, float]:
    """The stress and the plastic strain of a perfectly plastic slice after some strain steps."""
    plastic = 0.0
    for step in steps:
        trial = stress + modulus * step
        stress = min(max(trial, -limit), limit)
        plastic += (trial - stress) / modulus
    return stress, plastic


def in_steps(rng: np.random.Generator, strain: float) -> np.ndarray:
    """A strain in five steps of random size that do not turn back."""
    return strain * rng.dirichlet(np.ones(5))


@dataclass
class Section:
    """Slices that share one strain, in series with a spring of `compliance` = C a / L."""

    areas: np.ndarray
    moduli: np.ndarray
    laws: list[Callable[[float], float]]
    limits: np.ndarray
    compliance: float

    @property
    def mean_modulus(self) -> float:
        return float(self.areas @ self.moduli)

    @property
    def follow_up(self) -> float:
        return 1 + self.compliance * self.mean_modulus

    def rates(self, stresses) -> np.ndarray:
        return np.array([law(s) for law, s in zip(self.laws, stresses, strict=True)])

    def stretch(self, starts, inelastic) -> float:
        """The change of strain at which the ends of section and spring have not moved."""
        load = self.areas @ starts

        def gap(strain: float) -> float:
            trial = starts + self.moduli * (strain - inelastic)
            return strain + self.compliance * (
                self.areas @ np.clip(trial, -self.limits, self.limits) - load
            )

        if np.isinf(self.limits).all():
            return -gap(0.0) / self.follow_up
        reach = 1.0
        while gap(-reach) > 0 or gap(reach) < 0:
            reach *= 2
        return brentq(gap, -reach, reach, xtol=1e-15, rtol=1e-15)

    def dwell(self, starts, steps: int, size: float = 0.02):
        """Yields the stresses, creep strains, plastic strains and strain after each time step.
        The creep rates are held in a step, whose largest creep strain is `size` elastic strains."""
        stresses = np.array(starts, dtype=float)
        creep, plastic = np.zeros_like(stresses), np.zeros_like(stresses)
        for _ in range(steps):
            rates = self.rates(stresses)
            fastest = np.max(np.abs(rates) * self.moduli)
            if fastest > 0:
                creep = creep + rates * size * np.max(np.abs(stresses)) / fastest
            strain = self.stretch(starts, creep + plastic)
            trial = starts + self.moduli * (strain - creep - plastic)
            stresses = np.clip(trial, -self.limits, self.limits)
            plastic = plastic + (trial - stresses) / self.moduli
            yield stresses, creep, plastic, strain


def any_law(rng: np.random.Generator, scale: float, forwards: bool) -> Callable[[float], float]:
    """A creep law, also one that falls with stress or creeps at zero stress. With `forwards` it
    does not creep backwards in tension."""
    n, rate = rng.uniform(0.3, 12), spread(rng, 1e-4, 1e2)
    kind = rng.integers(5)
    if kind == 0:
        return lambda s: 0.0
    if kind == 1:
        return lambda s: rate
    if kind == 2:
        return lambda s: rate * math.sin(5 * s / scale) ** (2 if forwards else 1)
    if kind == 3 and not forwards:
        return lambda s: -rate * math.tanh(s / scale)
    return lambda s: rate * math.copysign(abs(s / scale) ** n, s)


def any_section(rng: np.random.Generator, scale: float, forwards: bool, yields: bool) -> Section:
    """One to six slices of any size and modulus, with a rigid, a stiff or a soft spring."""
    count = int(rng.integers(1, 7))
    areas = rng.dirichlet(np.full(count, 0.5)) + 1e-6
    areas /= areas.sum()
    moduli = np.array([spread(rng, 0.1, 10) for _ in range(count)])
    laws = [any_law(rng, scale, forwards) for _ in range(count)]
    limits = np.full(count, np.inf)
    if yields:
        limits = scale * rng.uniform(0.2, 1.5, count)
    compliance = 0.0 if rng.random() < 0.2 else spread(rng, 1e-2, 1e3) / (areas @ moduli)
    return Section(areas, moduli, laws, limits, compliance)


# ---------------------------------------------------------------- the two rules of Section 2


def next_start(start: float, drop: float, limit: float, reach: float) -> float:
    """The next start-of-dwell stress as eq:map prints it; `reach` is R."""
    return limit if 2 * limit <= reach else max(start - drop, reach - limit)


def test_return_map():
    """Draws a yield stress, R from zero to ten yield stresses with 2 sigma_y = R among them, any
    start within yield, any drop, and with follow-up any growth of the strain in the dwell, which
    the unloading takes back, with an inelastic strain of either sign."""
    rng = np.random.default_rng(1)
    first = second = 0
    for case in range(4000):
        limit, modulus = spread(rng, 1e-2, 1e2), spread(rng, 1e-1, 1e2)
        reach = limit * rng.choice([0, 1, 2, rng.uniform(0, 3), rng.uniform(0, 10)])
        start = limit * rng.choice([1, 0, -1, rng.uniform(-1, 1)])
        end = rng.choice([start, -limit, rng.uniform(-limit, start)])
        growth = 0.0 if case % 2 else spread(rng, 1e-3, 1e1) * limit / modulus
        if growth:  # the slice may end higher than it started when the structure feeds strain in
            end = rng.uniform(-limit, min(limit, start + modulus * growth))
        inelastic = growth + (start - end) / modulus
        low, _ = strained(end, modulus, limit, in_steps(rng, -reach / modulus - growth))
        high, _ = strained(low, modulus, limit, in_steps(rng, reach / modulus))
        printed = next_start(start, modulus * inelastic, limit, reach)
        assert high == pytest.approx(printed, abs=1e-11 * (limit + reach + modulus * growth))
        first, second = first + (2 * limit <= reach), second + (2 * limit >= reach)
    assert min(first, second) > 500


def test_return_map_after_a_dwell_of_a_section():
    """Draws sections whose slices creep and yield in a dwell with follow-up, starts of any sign
    within yield, and the strain range on loading. The unloading takes the growth back as well. A
    section that has become shorter in the dwell, by creep in compression, has not grown."""
    rng = np.random.default_rng(2)
    yielded = 0
    for _ in range(200):
        section = any_section(rng, 1.0, forwards=True, yields=True)
        starts = section.limits * rng.uniform(-0.3, 1, len(section.limits))
        *_, (stresses, creep, plastic, growth) = section.dwell(starts, 60)
        loading = spread(rng, 1e-1, 1e1)
        if growth < 0:
            continue
        yielded += np.max(np.abs(plastic)) > 1e-6
        for i, modulus in enumerate(section.moduli):
            drop = modulus * (creep[i] + plastic[i])
            limit = section.limits[i]
            low, _ = strained(stresses[i], modulus, limit, in_steps(rng, -loading - growth))
            high, _ = strained(low, modulus, limit, in_steps(rng, loading))
            printed = next_start(starts[i], drop, limit, modulus * loading)
            assert high == pytest.approx(printed, abs=1e-9 * (1 + modulus * loading))
    assert yielded > 20


def test_return_map_needs_the_growth_taken_back():
    """Draws homogeneous sections with a spring, whose two ends move back and forth between fixed
    limits. The growth of the strain in the dwell then stays, and eq:map gives a lower start."""
    rng = np.random.default_rng(12)
    for _ in range(100):
        z, limit = 1 + spread(rng, 1e-1, 30), spread(rng, 1e-1, 1e1)
        start = limit * rng.uniform(0.5, 1)
        end = start * rng.uniform(0.3, 0.9)
        reach = limit * rng.uniform(0.1, 1)
        # nothing yields on the way, so equal and opposite moves of the ends undo each other
        low, squeezed = strained(end, 1.0, limit, [-reach])
        after, stretched = strained(low, 1.0, limit, [reach])
        assert squeezed == 0 and abs(stretched) < 1e-12 * limit
        assert next_start(start, z * (start - end), limit, reach) < after - 1e-3 * limit


def test_once():
    """Draws sigma_y from R upwards, a first start within yield, and up to 60 dwells under strain
    control, each of which ends at any stress from zero to yield, also above its start, as with a
    creep rate that is negative in tension."""
    rng = np.random.default_rng(3)
    for _ in range(400):
        modulus, reach = spread(rng, 1e-1, 1e2), spread(rng, 1e-2, 1e2)
        limit = reach * rng.choice([1, 1 + spread(rng, 1e-6, 1), spread(rng, 1, 1e3)])
        first = stress = limit * rng.choice([1, rng.uniform(0, 1)])
        drops = total_creep = 0.0
        for _ in range(int(rng.integers(1, 61))):
            start = stress
            lost = start * rng.choice([0, 1, rng.uniform(0, 1), rng.uniform(0, 0.05)])
            creep = rng.choice([lost, lost, lost, -rng.uniform(0, limit - start)]) / modulus
            end = max(start - modulus * creep, 0.0)
            low, squeezed = strained(end, modulus, limit, in_steps(rng, -reach / modulus))
            stress, _ = strained(low, modulus, limit, in_steps(rng, reach / modulus))
            assert abs(squeezed) * modulus <= 1e-12 * limit
            assert stress == pytest.approx(end, abs=1e-12 * limit)
            drops, total_creep = drops + start - end, total_creep + creep
        assert drops <= first + 1e-10 * limit
        assert total_creep <= first / modulus + 1e-10 * limit / modulus


def test_once_needs_strain_control():
    """Draws one dwell as in `test_once`, but with a follow-up factor above one and the growth of
    the strain taken back. The next dwell starts below the end of this one, also without yield."""
    rng = np.random.default_rng(10)
    yielded = 0
    for _ in range(200):
        z, reach = 1 + spread(rng, 1e-2, 30), spread(rng, 1e-1, 1e1)
        limit = reach * rng.choice([1, 1 + spread(rng, 1e-2, 1)])
        start = limit * rng.uniform(0.1, 1)
        end = start * rng.uniform(0.1, 0.9)
        growth = (z - 1) * (start - end)  # of the strain, for the modulus 1
        low, squeezed = strained(end, 1.0, limit, [-reach - growth])
        after, _ = strained(low, 1.0, limit, [reach])
        assert after < end - 1e-6 * limit
        yielded += squeezed < 0
    assert 20 < yielded < 180


# ---------------------------------------------------------------- a dwell with follow-up


def test_identity():
    """Draws sections in series with a spring, any sign of start and any creep law, also laws that
    creep backwards or do not rise with stress, without yield and with yield in the dwell."""
    rng = np.random.default_rng(4)
    yielded = 0
    for case in range(120):
        section = any_section(rng, 1.0, forwards=False, yields=case % 2 == 1)
        starts = np.minimum(section.limits, 1.5) * rng.uniform(-1, 1, len(section.moduli))
        z, mean_modulus = section.follow_up, section.mean_modulus
        for stresses, creep, plastic, _ in section.dwell(starts, 80):
            fall = section.areas @ (starts - stresses)
            inelastic = creep + plastic
            if case % 2 == 0:
                assert not plastic.any()
            printed = (z - 1) * fall / mean_modulus + (starts - stresses) / section.moduli
            size = 1e-9 * (1 / section.moduli.min() + np.max(np.abs(inelastic)))
            assert inelastic == pytest.approx(printed, abs=size)
            mean = (section.areas * section.moduli) @ inelastic / mean_modulus
            assert mean == pytest.approx(z * fall / mean_modulus, abs=size)
        yielded += np.max(np.abs(plastic)) > 1e-6
    assert yielded > 20


def test_excess():
    """Draws sections that start in tension or at zero stress, with creep laws that are not
    negative in tension but may fall with stress; a history ends when a slice leaves tension."""
    rng = np.random.default_rng(5)
    checked = yielded = close = 0
    for case in range(200):
        section = any_section(rng, 1.0, forwards=True, yields=case % 2 == 1)
        lowest = rng.choice([0, 0.5])
        starts = np.minimum(section.limits, 1.5) * rng.uniform(lowest, 1, len(section.moduli))
        z, mean_modulus = section.follow_up, section.mean_modulus
        weights = section.areas * section.moduli / mean_modulus
        own, load = starts / section.moduli, section.areas @ starts
        for stresses, creep, plastic, _ in section.dwell(starts, 150):
            if stresses.min() < 0:
                break
            inelastic, fall = creep + plastic, load - section.areas @ stresses
            mean = weights @ inelastic
            size = 1e-9 * (1 / section.moduli.min() + np.max(inelastic))
            excess = (starts - stresses) / section.moduli - fall / mean_modulus
            assert inelastic - mean == pytest.approx(excess, abs=size)
            assert np.all(excess <= own + size)
            assert np.all(inelastic <= (z - 1) * load / mean_modulus + own + size)
            if fall > 1e-6 * load:
                share = (inelastic - mean) / mean
                assert np.all(share <= own / (z * fall / mean_modulus) * (1 + 1e-6) + 1e-6)
            checked += 1
            yielded += plastic.max() > 1e-6
            close += np.max(excess / (own + size)) > 0.8
    assert checked > 5000 and yielded > 500 and close > 50


def test_excess_needs_its_conditions():
    """Three sections that break one condition each, and with it the bound: a slice that leaves
    tension, a slice that creeps backwards in tension, and a mean that is weighted by area only."""
    nothing, held = (lambda s: 0.0), np.full(2, np.inf)
    halves, equal = np.array([0.5, 0.5]), np.array([1.0, 1.0])

    leaves = Section(halves, equal, [lambda s: 1.0, nothing], held, 0.0)
    *_, (stresses, creep, _, _) = leaves.dwell(np.array([1.0, 1.0]), 150)
    assert stresses.min() < 0 and creep[0] - halves @ creep > 1

    backwards = Section(halves, equal, [lambda s: s, lambda s: -1.0], held, 0.0)
    *_, (stresses, creep, _, _) = backwards.dwell(np.array([1.0, 1.0]), 150)
    assert stresses.min() > 0 and creep[0] - halves @ creep > 1

    moduli = np.array([1.0, 10.0])
    unlike = Section(halves, moduli, [nothing, lambda s: s**4], held, 9 / (halves @ moduli))
    starts = np.array([0.1, 1.0])
    *_, (stresses, creep, _, _) = unlike.dwell(starts, 400)
    own = starts[1] / moduli[1]
    assert stresses.min() > 0 and creep[1] - halves @ creep > 2 * own
    assert creep[1] - halves * moduli @ creep / unlike.mean_modulus < own


def test_slice_rate():
    """Draws the creep rates of the slices at one instant, of any sign as long as their mean is
    not negative, some equal to the mean, and a spring from rigid to very soft."""
    rng = np.random.default_rng(6)
    faster = slower = rising = rigid = 0
    for _ in range(3000):
        section = any_section(rng, 1.0, forwards=False, yields=False)
        count, moduli = len(section.moduli), section.moduli
        rates = np.array([spread(rng, 1e-3, 1) for _ in range(count)])
        rates *= rng.choice([1, 1, 1, -1, 0], count)
        rates = np.full(count, rng.choice([0.0, 1.0])) if rng.random() < 0.05 else rates
        mean = section.areas * moduli @ rates / section.mean_modulus
        # the shared strain rate and the stress rates, from fixed ends of section and spring
        system = np.eye(count + 1)
        system[:count, count] = -moduli
        system[count, :count] = section.compliance * section.areas
        *stress_rates, strain_rate = np.linalg.solve(system, [*(-moduli * rates), 0.0])
        z, size = section.follow_up, 1e-9 * np.max(np.abs(rates))
        assert strain_rate - np.array(stress_rates) / moduli == pytest.approx(rates, abs=size)
        printed = moduli * ((1 - 1 / z) * mean - rates)
        assert stress_rates == pytest.approx(printed, abs=size * moduli.max())
        if mean < 0:
            continue
        for rate, stress_rate, modulus in zip(rates, stress_rates, moduli, strict=True):
            if rate <= 0:
                continue
            share = -stress_rate / (modulus * rate)  # 1 / Z_i
            slack = 1e-9 + size / rate
            if rate >= mean:
                assert 1 / z - slack <= share <= 1 + slack
                faster += 1
            elif share > slack:
                assert share <= 1 / z + slack
                slower += 1
            if rate < (1 - 1 / z) * mean - size:
                assert stress_rate > 0
                rising += 1
            if section.compliance == 0:
                assert share == pytest.approx(1, abs=slack)
                rigid += 1
    assert min(faster, slower, rising, rigid) > 200


def test_slice_rate_along_a_dwell():
    """Draws sections that creep without yield, starts of any sign and any creep law, and compares
    the change of stress in each short time step with eq:rate."""
    rng = np.random.default_rng(7)
    for _ in range(100):
        section = any_section(rng, 1.0, forwards=False, yields=False)
        before = np.array(rng.uniform(-1, 1, len(section.moduli)))
        creep_before, z = np.zeros_like(before), section.follow_up
        for stresses, creep, _, _ in section.dwell(before, 60):
            # the creep rates are held in a step, so their ratios are those of the increments
            rates = creep - creep_before
            mean = section.areas * section.moduli @ rates / section.mean_modulus
            printed = section.moduli * ((1 - 1 / z) * mean - rates)
            assert stresses - before == pytest.approx(printed, abs=1e-9)
            assert rates * np.max(np.abs(section.rates(before))) == pytest.approx(
                section.rates(before) * np.max(np.abs(rates)), abs=1e-9 * (1 + np.max(rates))
            )
            before, creep_before = stresses, creep


# ---------------------------------------------------------------- a slice against the bulk


def norton(modulus: float, factor: float, n: float, start: float, time: float):
    """The stress that is left at fixed strain in a slice with the rate `factor` s^n, and its creep
    strain. Below n = 1 the stress comes down to zero in a finite time."""
    age = modulus * factor * start ** (n - 1) * time
    if (n - 1) * age <= -1:
        return 0.0, start / modulus
    power = -age if n == 1 else -math.log1p((n - 1) * age) / (n - 1)
    return start * math.exp(power), -start * math.expm1(power) / modulus


def test_more():
    """Draws Norton creep with n from 0.3 to 15 and any k > 0, a modulus ratio up to k^(1/n), a
    start ratio from k^(1/n) upwards, both with equality, and dwells from very short to very long.
    Both start in tension, and each relaxes on its own, as strain control means."""
    rng = np.random.default_rng(8)
    for _ in range(4000):
        n = rng.choice([1.0, 2.0, 4.0, rng.uniform(0.3, 15)])
        k, factor = rng.choice([1.0, spread(rng, 1e-3, 1e6)]), spread(rng, 1e-6, 1e3)
        q = k ** (1 / n)
        bulk_modulus, bulk_start = spread(rng, 1e-1, 1e2), spread(rng, 1e-1, 1e1)
        modulus = bulk_modulus * q * rng.choice([1, spread(rng, 1e-3, 1)])
        start = bulk_start * q * rng.choice([1, 1 + spread(rng, 1e-6, 1), spread(rng, 1, 30)])
        pace = bulk_modulus * factor * bulk_start ** (n - 1)
        for age in np.logspace(-8, 8, 17):
            time = age / pace
            bulk, bulk_creep = norton(bulk_modulus, factor, n, bulk_start, time)
            stress, creep = norton(modulus, factor / k, n, start, time)
            assert factor / k * stress**n >= factor * bulk**n * (1 - 1e-9) - 1e-300
            assert creep >= bulk_creep * (1 - 1e-9)


def test_more_needs_the_slice_in_tension():
    """Draws an even exponent and a slice that starts in compression: eq:criterion holds, but the
    slice creeps backwards."""
    rng = np.random.default_rng(11)
    for _ in range(20):
        n, k = float(rng.choice([2, 4, 6])), spread(rng, 1, 1e2)
        ratio = -(k ** (1 / n)) * rng.uniform(1.01, 3)
        assert ratio**n >= k
        _, bulk_creep = norton(1.0, 1.0, n, 1.0, 1.0)
        _, squeeze = norton(1.0, 1 / k, n, -ratio, 1.0)
        assert -squeeze < 0 < bulk_creep


def test_more_needs_strain_control():
    """One section with Z = 10: the slice, a bulk twice as stiff with the same creep law and start,
    and a third slice that creeps faster and feeds strain into both."""
    laws = [lambda s: s**4, lambda s: s**4, lambda s: 100 * s**4]
    areas, moduli = np.array([0.1, 0.1, 0.8]), np.array([0.5, 1.0, 1.0])
    section = Section(areas, moduli, laws, np.full(3, np.inf), 9 / (areas @ moduli))
    assert section.follow_up == pytest.approx(10)
    *_, (_, creep, _, _) = section.dwell(np.ones(3), 60)
    assert 0 < creep[0] < 0.5 * creep[1]


def test_more_for_two_monotone_laws():
    """Draws monotone laws, a factor q, moduli and starts that meet the printed conditions of the
    general claim, with the law of the slice anywhere between its two printed bounds."""
    rng = np.random.default_rng(9)
    for _ in range(80):
        q, bulk_modulus = spread(rng, 1e-1, 1e1), spread(rng, 1e-1, 1e1)
        modulus = q * bulk_modulus * rng.choice([1, spread(rng, 1e-2, 1)])
        room = q * bulk_modulus / modulus
        knots = np.concatenate([[0], np.sort(rng.uniform(0, 1, 6)), [1]])
        heights = np.concatenate([[0], np.cumsum(rng.exponential(1, 7) * rng.integers(0, 2, 7))])
        others = np.concatenate([[0], np.cumsum(rng.exponential(2, 7) * rng.integers(0, 2, 7))])

        def bulk_law(s: float, knots=knots, heights=heights) -> float:
            """Zero up to zero stress, flat in places, and constant above one."""
            return float(np.interp(s, knots, heights))

        def slice_law(s: float, q=q, room=room, knots=knots, others=others) -> float:
            """Any monotone curve, held between f_B and `room` f_B at the stress s / q."""
            bulk = bulk_law(s / q)
            return min(max(bulk, float(np.interp(s / q, knots, others))), room * bulk)

        bulk_start = rng.uniform(0.05, 1)
        start = q * bulk_start * rng.choice([1, rng.uniform(1, 1.2), rng.uniform(1, 5)])
        end = spread(rng, 1e-2, 1e2) / bulk_modulus

        def slope(_, y, moduli=(modulus, bulk_modulus)):
            return [-moduli[0] * slice_law(y[0]), -moduli[1] * bulk_law(y[1])]

        path = solve_ivp(
            slope,
            (0, end),
            [start, bulk_start],
            method="LSODA",
            t_eval=np.linspace(0, end, 60),
            rtol=1e-9,
            atol=1e-11,
        )
        assert path.success
        for stress, bulk in path.y.T:
            assert stress >= q * bulk - 1e-7
            assert slice_law(stress) >= bulk_law(bulk) - 1e-5 * (1 + max(heights) / knots[1])
            assert (start - stress) / modulus >= (bulk_start - bulk) / bulk_modulus - 1e-6 / modulus


# ---------------------------------------------------------------- one dwell, and the steady cycle


class Pieces:
    """A monotone creep law of straight pieces. `below` and `above` are the limits of the rate at
    each knot. They differ where the law jumps. Outside the knots the rate is constant."""

    def __init__(self, knots, below, above):
        self.knots, self.below, self.above = map(np.asarray, (knots, below, above))

    def sides(self, stress):
        """The knots next to the stress, and the limits of the rate just below and above it."""
        i = np.searchsorted(self.knots, stress, side="left")
        j = np.searchsorted(self.knots, stress, side="right")
        inside = i == j and 0 < i < len(self.knots)
        if inside:
            left, right = self.knots[i - 1], self.knots[i]
            part = (stress - left) / (right - left)
            rate = self.above[i - 1] + part * (self.below[i] - self.above[i - 1])
            return i - 1, j, rate, rate
        if i == j:
            rate = self.below[0] if i == 0 else self.above[-1]
            return i - 1, j, rate, rate
        return i - 1, j, self.below[i], self.above[i]


def relaxed(law, modulus, stress, time):
    """The stress after a dwell at fixed strain, exactly: it solves d stress/dt = -modulus * rate
    piece by piece, on each of which the rate is linear in the stress."""
    while time > 0:
        i, j, below, above = law.sides(stress)
        if below <= 0 <= above:
            return stress
        down = below > 0
        rate = below if down else above
        outside = i < 0 if down else j >= len(law.knots)
        if outside:
            return stress - modulus * rate * time
        end, rate_at_end = (law.knots[i], law.above[i]) if down else (law.knots[j], law.below[j])
        slope = (rate - rate_at_end) / (stress - end)
        if slope * abs(stress - end) <= 1e-13 * abs(rate):
            needed = (stress - end) / (modulus * rate)
        elif rate * rate_at_end <= 0:
            needed = math.inf
        else:
            needed = math.log(rate / rate_at_end) / (modulus * slope)
        if needed > time:
            if slope == 0:
                return stress - modulus * rate * time
            return stress + rate / slope * math.expm1(-modulus * slope * time)
        stress, time = end, time - needed
    return stress


def climb(rng, count, start):
    """The limits of a rate that does not fall, at `count` knots after a value `start`. Some pieces
    are level and some knots jump."""
    steps = rng.lognormal(0, 1.5, (count, 2)) * (rng.random((count, 2)) < (0.8, 0.3))
    limits = start + np.cumsum(steps.ravel()).reshape(count, 2)
    return limits[:, 0], limits[:, 1]


def a_law(rng, top, jump=False, positive=False):
    """A monotone law that is zero at zero stress, with knots up to `top` in tension and in
    compression. With `positive` its rate is positive at every tensile stress."""
    count = int(rng.integers(1, 6))
    knots = np.sort(top * rng.uniform(0.02, 1, count))
    start = rng.lognormal() if jump else 0.0
    up = climb(rng, count, start)
    if positive and start == 0 and up[0][0] == 0:
        up = (up[0] + 0.1, up[1] + 0.1)
    pressed = rng.lognormal() if jump else 0.0
    down = climb(rng, count, pressed)
    return Pieces(
        np.concatenate([-knots[::-1], [0.0], knots]),
        np.concatenate([-down[1][::-1], [-pressed], up[0]]),
        np.concatenate([-down[0][::-1], [start], up[1]]),
    )


def norton_stress(modulus, factor, exponent, stress, time):
    """The stress after a dwell at fixed strain with the creep rate factor * stress^exponent, from
    a stress that is not negative."""
    if stress == 0:
        return 0.0
    if abs(exponent - 1) < 1e-12:
        return stress * math.exp(-modulus * factor * time)
    # the change of stress^(1 - n), as a share of its first value
    grown = 1 + (exponent - 1) * modulus * factor * time * stress ** (exponent - 1)
    return stress * grown ** (-1 / (exponent - 1)) if grown > 0 else 0.0


def slower(rng, law):
    """A monotone law that is zero at zero stress and nowhere faster in tension than `law`. In
    compression it is free."""
    zero = len(law.knots) // 2
    start = rng.lognormal() * rng.integers(0, 2)
    other = climb(rng, zero, start)
    below = np.concatenate([np.zeros(zero + 1), np.minimum(law.below[zero + 1 :], other[0])])
    above = np.concatenate([np.zeros(zero), np.minimum(law.above[zero:], [start, *other[1]])])
    below[zero] = -rng.lognormal() * rng.integers(0, 2)
    down = climb(rng, zero, -below[zero])
    below[:zero], above[:zero] = -down[1][::-1], -down[0][::-1]
    return Pieces(law.knots, below, above)


def test_more_for_laws_with_jumps():
    """Draws a monotone law of the bulk of straight pieces with jumps, at zero stress too in half of
    them, a law of the slice anywhere between its two printed bounds, q over four decades, a modulus
    up to the printed limit and a start from q times the bulk's upwards, both with equality."""
    rng = np.random.default_rng(58)
    for case in range(3000):
        q, e_bulk = spread(rng, 1e-2, 1e2), rng.lognormal()
        room = rng.choice([1.0, 1 + rng.exponential(), 50.0])  # q E_B / E_L
        bulk = a_law(rng, 1.5, jump=case % 2 == 0)
        zero = len(bulk.knots) // 2
        free = climb(rng, zero + 1, bulk.above[zero])
        below, above = bulk.below.copy(), bulk.above.copy()
        below[zero + 1 :] = np.clip(free[0][1:], below[zero + 1 :], room * below[zero + 1 :])
        above[zero:] = np.clip(free[1], above[zero:], room * above[zero:])
        slice_, e_slice = Pieces(q * bulk.knots, below, above), q * e_bulk / room
        bulk_start = rng.choice([1.0, rng.uniform(1e-3, 1.5)])
        slice_start = q * bulk_start * rng.choice([1.0, 1 + spread(rng, 1e-4, 10)])
        for time in 10 ** rng.uniform(-3, 3, 5) / e_bulk:
            on_bulk = relaxed(bulk, e_bulk, bulk_start, time)
            on_slice = relaxed(slice_, e_slice, slice_start, time)
            assert on_slice >= q * on_bulk - 1e-9 * slice_start
            lost, slice_lost = bulk_start - on_bulk, slice_start - on_slice
            assert slice_lost / e_slice >= lost / e_bulk - 1e-9 * slice_start / e_slice
            # the rates on the side of a jump that rounding could have crossed
            rate = slice_.sides(on_slice + 1e-9 * slice_start)[3]
            assert rate >= bulk.sides(on_bulk - 1e-9 * bulk_start)[2] * (1 - 1e-6)


def test_less():
    """Draws two monotone laws of straight pieces that are zero at zero stress, some with jumps,
    the slice's no faster in tension and free in compression, a slice at least as stiff, a bulk that
    starts in tension or at zero stress, and any start of the slice that is no higher."""
    rng = np.random.default_rng(51)
    for case in range(3000):
        bulk = a_law(rng, 1.5, jump=case % 3 == 0)
        slice_ = slower(rng, bulk)
        e_bulk = rng.lognormal()
        e_slice = e_bulk * rng.choice([1, 1 + rng.exponential(), 50])
        bulk_start = rng.choice([0.0, 1.0, rng.uniform(1e-3, 1.5)], p=[0.1, 0.4, 0.5])
        slice_start = rng.choice([bulk_start, rng.uniform(0, bulk_start), rng.uniform(-1.5, 0)])
        for time in 10 ** rng.uniform(-3, 3, 5):
            bulk_creep = (bulk_start - relaxed(bulk, e_bulk, bulk_start, time)) / e_bulk
            slice_creep = (slice_start - relaxed(slice_, e_slice, slice_start, time)) / e_slice
            assert slice_creep <= bulk_creep + 1e-9 * (1 + 1 / e_bulk)


def test_less_needs_a_slice_that_does_not_creep_at_zero_stress():
    """Shows that the condition at zero stress is needed. The bulk creeps at the rate 1 in tension
    and not at zero stress, and the slice at the rate 1/2 at every stress. From the stress 1, with
    the modulus 1, the bulk stops at the creep strain 1 and the slice has 2 at the time 4."""
    bulk = Pieces([0.0], [0.0], [1.0])
    slice_ = Pieces([0.0], [0.5], [0.5])
    assert 1 - relaxed(bulk, 1.0, 1.0, 4.0) == pytest.approx(1)
    assert 1 - relaxed(slice_, 1.0, 1.0, 4.0) == pytest.approx(2)


def norton_digits(modulus, factor, n, start, time):
    """The stress that is left at fixed strain in a slice with the rate `factor` s^n, n > 0, and its
    creep strain, both in the working precision, from a start in tension or at zero stress."""
    if start == 0:
        return mpf(0), mpf(0)
    age = modulus * factor * start ** (n - 1) * time
    if (n - 1) * age <= -1:
        return mpf(0), start / modulus
    power = -age if n == 1 else -mpmath.log1p((n - 1) * age) / (n - 1)
    return start * mpmath.exp(power), -start / modulus * mpmath.expm1(power)


def norton_time(modulus, factor, n, start, left):
    """The time in which the stress of that slice falls to `left` times its start."""
    pace = modulus * factor * start ** (n - 1)
    return -mpmath.log(left) / pace if n == 1 else (left ** (1 - n) - 1) / ((n - 1) * pace)


def any_exponent(rng: np.random.Generator, low: float) -> mpf:
    """An exponent from `low` to 40, some of them just above one, whole numbers or one itself."""
    just_above = 1 + spread(rng, max(low - 1, 1e-6), 1)
    whole = int(rng.integers(math.ceil(max(low, 1)), 13))
    return mpf(rng.choice([just_above, whole, spread(rng, low, 40), spread(rng, low, 40)]))


def test_norton_digits():
    """Draws 40 dwells, n from 0.3 to 12, and compares the slope of the creep strain with the creep
    rate at the stress that is left, and the stress after `norton_time` with the one asked for."""
    rng = np.random.default_rng(550)
    with mpmath.workdps(40):
        for case in range(40):
            n = mpf(1) if case == 0 else mpf(spread(rng, 0.3, 12))
            modulus, factor, start = (mpf(spread(rng, 0.1, 10)) for _ in range(3))
            left = mpf(rng.uniform(0.05, 0.95))
            time = norton_time(modulus, factor, n, start, left)
            stress, creep = norton_digits(modulus, factor, n, start, time)
            assert abs(stress / (left * start) - 1) < 1e-30
            assert abs(creep * modulus / (start - stress) - 1) < 1e-30
            step = time * mpf(10) ** -12
            after, before = (
                norton_digits(modulus, factor, n, start, time + d) for d in (step, -step)
            )
            assert abs((after[1] - before[1]) / (2 * step) / (factor * stress**n) - 1) < 1e-15


def test_complete():
    """Draws n from 0.05 to 40 with n = 1, k and the modulus ratio m over many decades, m equal to,
    below and above k^(1/n), and start ratios at, below, above and between the two limits, some
    starts at zero stress. The dwells leave from all but 10^-30 of each stress to 10^-12 of it."""
    rng = np.random.default_rng(55)
    seen = {"more": 0, "less": 0, "between": 0, "zero": 0, "n <= 1": 0}
    left = [1 - mpf(10) ** -30, *(mpf(x) for x in ("0.999", "0.9", "0.5", "0.1", "1e-3", "1e-12"))]
    tiny = mpf(10) ** -45
    with mpmath.workdps(60):
        for case in range(1500):
            n = any_exponent(rng, 0.05)
            strength = mpf(rng.choice([1.0, spread(rng, 1e-3, 1e3)]))
            m = strength * mpf(rng.choice([1.0, spread(rng, 0.5, 2), spread(rng, 1e-3, 1e3)]))
            k = strength**n
            factor, modulus, bulk = (mpf(spread(rng, 1e-3, 1e3)) for _ in range(3))
            low, high = min(m, k ** (1 / n)), max(m, k ** (1 / n))
            ratio = [
                low,
                high,
                low * mpf(rng.random()),
                high * (1 + mpf(rng.exponential())),
                low * (high / low) ** mpf(rng.uniform(0.1, 0.9)),
            ][case % 5]
            layer = ratio * bulk
            if case % 25 == 0:  # the slice at zero stress
                layer = ratio = mpf(0)
            if case % 25 == 1:  # the bulk at zero stress, with any slice
                bulk, layer = mpf(0), layer * int(rng.integers(2))
            pair = ((m * modulus, factor / k, n, layer), (modulus, factor, n, bulk))
            times = [norton_time(*slice_, x) for slice_ in pair if slice_[-1] > 0 for x in left]
            creeps = [[norton_digits(*slice_, time)[1] for slice_ in pair] for time in times]
            close = tiny * (bulk + layer / m) / modulus
            never_less = all(on_layer >= on_bulk - close for on_layer, on_bulk in creeps)
            never_more = all(on_layer <= on_bulk + close for on_layer, on_bulk in creeps)
            more = layer >= high * bulk * (1 - tiny)
            less = layer <= low * bulk * (1 + tiny)
            assert never_less or not more
            assert never_more or not less
            if n > 1 and bulk > 0 and layer > 0:
                assert never_less == more
                assert never_more == less
                # the two conditions as they are printed in words
                rate = (factor / k * layer**n) / (factor * bulk**n)
                strain = (layer / (m * modulus)) / (bulk / modulus)
                assert (min(rate, strain) >= 1 - 100 * n * tiny) == more
                assert (max(rate, strain) <= 1 + 100 * n * tiny) == less
            seen["more"] += more
            seen["less"] += less
            seen["between"] += n > 1 and not (more or less)
            seen["zero"] += bulk == 0 or layer == 0
            seen["n <= 1"] += n <= 1
    assert min(seen.values()) > 100, seen


def test_complete_needs_one_exponent():
    """A slice whose exponent is 3 against a bulk whose exponent is 1, both of modulus one. The
    slice starts with 1.1 times the elastic strain and 1.1 times the creep rate of the bulk, and
    still falls behind it for a time, because its creep rate drops faster with the stress."""
    leads = []
    for time in np.logspace(-3, 3, 200):
        _, bulk = norton(1.0, 1.0, 1.0, 1.0, time)
        _, slice_ = norton(1.0, 1.1**-2, 3.0, 1.1, time)
        leads.append(slice_ - bulk)
    assert leads[0] > 0
    assert min(leads) < 0


def test_crossover():
    """Draws n from 1.001 to 40, k over twelve decades, m from 10^-4 k^(1/n) to within 10^-8 of it,
    A and E, and both starts over many decades, above and below k^(1/n) and m times the bulk's, as
    near as 10^-12 below k^(1/n) times. It checks the four conclusions with 60 digits, at any time,
    around t_r and long after it."""
    rng = np.random.default_rng(56)
    seen = {"later": 0, "at once": 0, "ahead": 0}
    with mpmath.workdps(60):
        for case in range(1200):
            n = any_exponent(rng, 1.001)
            n = n if n > 1 else mpf("1.001")
            a, e, bulk = (mpf(spread(rng, 1e-3, 1e3)) for _ in range(3))
            k = mpf(spread(rng, 1e-6, 1e6))
            strength = k ** (1 / n)
            m = strength * mpf(rng.choice([spread(rng, 1e-4, 1), 1 - spread(rng, 1e-8, 0.5)]))
            assert 0 < m < strength
            ratio = [
                strength * mpf(spread(rng, 1e-2, 1e2)),
                m * (strength / m) ** mpf(rng.random()),
                m * mpf(spread(rng, 1e-2, 1)),
                strength * (1 - mpf(spread(rng, 1e-12, 0.1))),
                mpf(1),
            ][case % 5]
            layer = ratio * bulk
            t_r = (k ** ((n - 1) / n) * layer ** (1 - n) - bulk ** (1 - n)) / (
                (n - 1) * e * a * (1 - m * k ** (-1 / n))
            )
            assert (t_r > 0) == (layer < strength * bulk)
            seen["later" if t_r > 0 else "at once"] += 1
            unit = bulk ** (1 - n) / (e * a)
            times = [mpf(0), *(unit * mpf(spread(rng, 1e-10, 1e12)) for _ in range(3))]
            around = ("1e-6", "0.5", "0.999999999", "1", "1.000000001", "10")
            times += [abs(t_r) * mpf(x) for x in (*around, rng.random())]
            for time in times:
                on_layer, layer_creep = norton_digits(m * e, a / k, n, layer, time)
                on_bulk, bulk_creep = norton_digits(e, a, n, bulk, time)
                rate = (a / k * on_layer**n) / (a * on_bulk**n)
                if time == t_r:
                    assert abs(rate - 1) < mpf(10) ** -30
                else:
                    assert (rate >= 1) == (time >= t_r)
                if 0 < time <= t_r:
                    assert layer_creep < bulk_creep
            if layer > m * bulk:
                # by this time the elastic strain left in the slice is below its lead at the start
                long = (layer - m * bulk) ** (1 - n) * k / ((n - 1) * m * e * a)
                for time in [long * mpf(10) ** x for x in (0, 1, 5, 30)]:
                    layer_creep = norton_digits(m * e, a / k, n, layer, time)[1]
                    assert layer_creep > norton_digits(e, a, n, bulk, time)[1]
                seen["ahead"] += 1
    assert min(seen.values()) > 200, seen


def test_crossover_at_a_start_of_equal_creep_rates():
    """With n = 2, k = 4 and m = 1 the slice that starts at k^(1/n) = 2 times the bulk's stress has
    t_r = 0. By hand its stress is 2 / (1 + t / 2) and the bulk's 1 / (1 + t), so its creep rate is
    the higher one after the start, and its creep strain t / (1 + t / 2) exceeds t / (1 + t)."""
    assert (4 ** (1 / 2) * 2.0**-1 - 1.0**-1) / (1 - 4 ** (-1 / 2)) == 0
    for time in np.logspace(-6, 6, 25):
        stress, creep = norton(1.0, 1 / 4, 2.0, 2.0, time)
        bulk, bulk_creep = norton(1.0, 1.0, 2.0, 1.0, time)
        assert stress == pytest.approx(2 / (1 + time / 2))
        assert bulk == pytest.approx(1 / (1 + time))
        assert stress**2 / 4 > bulk**2
        assert creep > bulk_creep


def test_crossover_needs_a_slice_that_is_less_stiff_than_its_creep_strength():
    """With m = 2 and k^(1/n) = 1.5 the slice that starts at 1.6 times the bulk's stress creeps
    faster at first, relaxes faster in strain too, and in a long dwell has less creep strain."""
    n, k = 5.0, 1.5**5
    short, long = 1e-6, 1e9
    leads = [
        norton(2.0, 1 / k, n, 1.6, time)[1] - norton(1.0, 1.0, n, 1.0, time)[1]
        for time in (short, long)
    ]
    assert leads[0] > 0 > leads[1]


def test_scaled():
    """Draws a monotone law of straight pieces that is zero at zero stress, or Norton's, h from 1 to
    10^4, a yield stress, a modulus and dwells over six decades."""
    rng = np.random.default_rng(54)
    for case in range(3000):
        h = rng.choice([1.0, 1 + rng.exponential(), rng.uniform(1, 20), spread(rng, 1, 1e4)])
        modulus, bulk = rng.lognormal(), rng.uniform(0.01, 1.5)
        if case % 2:
            law = a_law(rng, 1.5, jump=case % 3 == 0)
            harder = Pieces(h * law.knots, law.below, law.above)
            after = partial(relaxed, law, modulus)
            slice_after = partial(relaxed, harder, modulus)
        else:
            n = rng.uniform(0.3, 15)
            after = partial(norton_stress, modulus, 1.0, n)
            slice_after = partial(norton_stress, modulus, h**-n, n)
        for time in 10 ** rng.uniform(-3, 3, 4):
            on_slice = slice_after(h * bulk, time)
            assert on_slice == pytest.approx(h * after(bulk, time / h), rel=1e-9, abs=1e-9)
            creep, slice_creep = bulk - after(bulk, time), h * bulk - on_slice
            assert creep - 1e-9 * h <= slice_creep <= h * creep + 1e-9 * h


def reversed_and_reloaded(end, unloading, loading, limit):
    """An elastic, perfectly plastic slice from the end of a dwell: down by one elastic range and up
    by another. Returns the next start, and the plastic strains in compression and in tension times
    the modulus."""
    low = max(end - unloading, -limit)
    high = min(low + loading, limit)
    return high, low - (end - unloading), (low + loading) - high


def a_dwell(rng, limit):
    """A creep law that is zero at zero stress, positive in tension and non-decreasing, or Norton's,
    as the stress after a dwell of a random fixed length."""
    modulus = rng.lognormal()
    if rng.random() < 0.3:
        n = rng.uniform(0.5, 15)
        length = 10 ** rng.uniform(-1, 9) * limit ** (1 - n) / modulus

        def after(stress):
            return math.copysign(norton_stress(modulus, 1.0, n, abs(stress), length), stress)

        return after
    law = a_law(rng, 1.5 * limit, jump=rng.random() < 0.3, positive=True)
    length = 10 ** rng.uniform(-1.5, 1.5) * limit / modulus
    return lambda stress: relaxed(law, modulus, stress, length)


def yields_and_range(rng):
    """A yield stress and an elastic stress range up to four times it, often at R = sigma_y or
    R = 2 sigma_y, and often below sigma_y."""
    limit = 10 ** rng.uniform(-1, 2)
    spans = [1.0, 2.0, rng.uniform(0.01, 4), rng.uniform(1, 2), rng.uniform(0.01, 1)]
    return limit, limit * rng.choice(spans)


def test_steady():
    """Draws a yield stress, a strain range, a creep law and a dwell length, and any first start
    that is not in compression. It cycles the slice until it has settled."""
    rng = np.random.default_rng(55)
    settled = to_zero = 0
    for _ in range(1500):
        limit, span = yields_and_range(rng)
        after = a_dwell(rng, limit)
        steady = max(0.0, min(limit, span - limit))
        assert steady <= span / 2
        assert (steady == span / 2) == (limit == span / 2)
        start = limit * rng.choice([1.0, 0.0, rng.random()])
        tiny = 1e-3 * limit
        # the starts lose at least this much in each dwell while they are above steady + tiny
        needed = 3 + limit / max(steady + tiny - after(steady + tiny), 1e-300)
        settled += needed < 2000
        to_zero += needed < 2000 and span < limit
        for cycle in range(2, 2 + int(min(needed, 2000))):
            last, start = start, reversed_and_reloaded(after(start), span, span, limit)[0]
            if cycle > 2 and 2 * limit >= span:
                assert start <= last + 1e-12 * limit
        if needed < 2000:
            assert abs(start - steady) <= 1.01 * tiny
    assert settled > 1000 and to_zero > 100


def test_steady_needs_a_first_dwell_that_is_not_in_compression():
    """Shows that the condition on the first dwell is needed, for sigma_y = 1 and R = 0.8, where the
    printed limit is zero. With Norton's law, n = 5, the starts rise from the second dwell on. With
    a law that does not creep in compression they stay at R - sigma_y = -0.2."""
    starts = [-0.5]
    for _ in range(5):
        end = -norton_stress(1.0, 1.0, 5.0, -starts[-1], 1.0)
        starts.append(reversed_and_reloaded(end, 0.8, 0.8, 1.0)[0])
    assert starts[1] == pytest.approx(-0.2)
    # by hand: 0.2^-4 + 4 = 629
    assert starts[2] == pytest.approx(-(629**-0.25))
    assert all(last < start for last, start in pairwise(starts[1:]))

    only_tension = Pieces([0.0, 1.0], [0.0, 1.0], [0.0, 1.0])
    start = -0.5
    for _ in range(100):
        end = relaxed(only_tension, 1.0, start, 1.0)
        start = reversed_and_reloaded(end, 0.8, 0.8, 1.0)[0]
    assert start == pytest.approx(-0.2)


def test_steady_with_follow_up():
    """Draws sections of three slices with their own moduli, yield stresses and Norton laws, and a
    follow-up factor from 1 to 10. It cycles them with dwells in which slices may yield, takes the
    growth of the strain back on unloading, and looks at every slice whose start repeats. R is the
    modulus of the slice times the strain range on loading."""
    rng = np.random.default_rng(57)
    shape = (400, 3)
    area = rng.dirichlet([1, 1, 1], shape[0])
    modulus = np.where(rng.random((shape[0], 1)) < 0.5, 1.0, rng.uniform(0.5, 2, shape))
    limit = 10 ** rng.uniform(-0.3, 0.5, shape)
    span = modulus * rng.uniform(0.3, 7, (shape[0], 1))
    factor, n = 10 ** rng.uniform(-1.5, 0, shape), rng.uniform(1, 6, shape)
    follow = rng.uniform(1, 10, (shape[0], 1)) - 1
    mean = np.sum(area * modulus, 1, keepdims=True)
    stress = np.minimum(span, limit)
    for _ in range(60):
        start, grown, inelastic = stress, 0.0, 0.0
        for _ in range(60):
            creep = 0.05 * factor * np.sign(stress) * np.abs(stress / limit) ** n * limit / modulus
            # the strain that the structure feeds in, by Newton's method on straight pieces
            fed = np.zeros((shape[0], 1))
            for _ in range(12):
                trial = stress + modulus * (fed - creep)
                new = np.clip(trial, -limit, limit)
                rest = fed + follow * np.sum(area * (new - stress), 1, keepdims=True) / mean
                slope = np.sum(area * modulus * (np.abs(trial) <= limit), 1, keepdims=True)
                fed = fed - rest / (1 + follow * slope / mean)
            assert np.max(np.abs(rest)) < 1e-10
            inelastic = inelastic + modulus * fed - (new - stress)
            grown, stress = grown + fed, new
        low = np.maximum(stress - span - modulus * grown, -limit)
        stress = np.minimum(low + span, limit)
    repeats = (np.abs(stress - start) < 1e-6 * inelastic) & (inelastic > 1e-6)
    assert np.sum(repeats & (2 * limit > span)) > 100
    assert np.sum(repeats & (2 * limit < span)) > 100
    expected = np.minimum(limit, span - limit)
    assert stress[repeats] == pytest.approx(expected[repeats], abs=1e-4)


def test_steady_with_follow_up_needs_one_strain_at_every_start():
    """Shows that every dwell has to start at the same strain, for sigma_y = 1 and R = 1.5. The
    section feeds a slice as much strain as it creeps, 0.3 with the modulus 1, so its stress stays
    in the dwell. If the unloading does not take this growth back, the start of 0.9 repeats. If it
    does, the starts settle to R - sigma_y = 0.5."""
    assert reversed_and_reloaded(0.9, 1.5, 1.5, 1.0)[0] == pytest.approx(0.9)
    starts = [0.9]
    for _ in range(3):
        starts.append(reversed_and_reloaded(starts[-1], 1.5 + 0.3, 1.5, 1.0)[0])
    assert starts == pytest.approx([0.9, 0.6, 0.5, 0.5])


def test_steady_cycle():
    """Draws a yield stress, a range between it and twice it, both ends included, a creep law and a
    dwell length, and takes the steady cycle that starts its dwells at R - sigma_y."""
    rng = np.random.default_rng(58)
    for _ in range(3000):
        limit = 10 ** rng.uniform(-1, 2)
        span = limit * rng.choice([1.0, 2.0, rng.uniform(1, 2)])
        start = span - limit
        end = a_dwell(rng, limit)(start)
        again, compressed, stretched = reversed_and_reloaded(end, span, span, limit)
        assert again == pytest.approx(start, abs=1e-12 * limit)
        assert end - span <= -limit + 1e-12 * limit
        assert compressed == pytest.approx(start - end, abs=1e-12 * limit)
        assert stretched == pytest.approx(0, abs=1e-12 * limit)


def test_steady_cycle_only_reaches_yield_when_the_range_is_the_yield_stress():
    """Takes sigma_y = R, the end of the printed range. The dwells start at zero stress, so the
    slice reaches its compressive yield stress and has no plastic strain there."""
    end = norton_stress(1.0, 1.0, 5.0, 0.0, 1.0)
    assert end - 1.0 == -1.0
    assert reversed_and_reloaded(end, 1.0, 1.0, 1.0) == (0.0, 0.0, 0.0)


def settled(modulus, factor, n, limit, reach, time):
    """The start of the dwell in the cycle that a perfectly plastic slice settles into, cycled from
    its first loading through the elastic stress range `reach`. None if 300 cycles are too few."""
    start = min(limit, reach)
    for _ in range(300):
        end, _ = norton_digits(modulus, factor, n, start, time)
        again = min(max(end - reach, -limit) + reach, limit)
        if again == start and end < start * (1 - mpf(10) ** -20):
            return start
        start = again
    return None


def steady_lead(sides, n, strain, time):
    """The steady starts of a slice and the bulk, each given by its modulus, creep factor and yield
    stress, and the creep strain per cycle of the slice less the bulk's. The dwell is `time` times
    as long as the faster of the two would need to relax at its first rate."""
    starts = []
    for modulus, _, limit in sides:
        start = min(limit, modulus * strain - limit)
        # a start of zero but for rounding is zero
        starts.append(start if start > mpf(10) ** -60 * limit else mpf(0))
    cases = [(e, a, n, start) for (e, a, _), start in zip(sides, starts, strict=True)]
    pace = max((e * a * start ** (n - 1) for e, a, _, start in cases if start > 0), default=1)
    layer, bulk = (norton_digits(*case, time / pace)[1] for case in cases)
    return starts, layer - bulk


def test_regions():
    """Draws n from 0.05 to 40, with n = 1 and n just above one among them, m and k^(1/n) over eight
    decades, equal, near each other or far apart, and a yield stress of the slice at each printed
    limit, just above it and up to 10^4 times above it. The strain ranges go from almost zero to the
    first one and from the second one to 10^4 times it, both ends and one and two bulk yield strains
    included, with a dwell of no length, one from 20 decades and one that is almost endless. Between
    the two ranges, for n > 1, a very short and a very long dwell must put the slice on different
    sides of the bulk. Every slice starts at eq:steady, which some cases also reach by cycling."""
    rng = np.random.default_rng(5012)
    seen = dict.fromkeys(("behind", "narrow", "no creep", "ahead", "between", "soft", "cycled"), 0)
    with mpmath.workdps(70):
        endless, rounding = mpf(10) ** 2000, mpf(10) ** -50
        for case in range(1500):
            n = any_exponent(rng, 0.05)
            strength = mpf(rng.choice([1.0, spread(rng, 1e-4, 1e4)]))
            m = strength * mpf(rng.choice([1.0, spread(rng, 0.5, 2), spread(rng, 1e-4, 1e4)]))
            k = strength**n
            low, high = min(m, k ** (1 / n)), max(m, k ** (1 / n))
            a, e, bulk = (mpf(spread(rng, 1e-3, 1e3)) for _ in range(3))
            unit = bulk / e  # the yield strain of the bulk
            harder = 1 + mpf(rng.choice([0.0, spread(rng, 1e-9, 1), spread(rng, 1, 1e4)]))
            times = mpf(0), mpf(10) ** rng.uniform(-10, 10), endless
            near = spread(rng, 1e-9, 1)
            shares = [mpf(share) for share in (near, 1 - near, rng.random())]

            # no more creep strain than the bulk up to the first range
            limit = (2 * m - low) * bulk * harder
            sides = (m * e, a / k, limit), (e, a, bulk)
            first = (limit / bulk + low) / m * unit
            corners = (unit, 2 * unit, unit * mpf(rng.uniform(1, 2)))
            for strain in (first, first * shares[case % 3], corners[case % 3]):
                if strain > first:
                    continue
                for time in times:
                    (start, _), lead = steady_lead(sides, n, strain, time)
                    assert lead <= rounding * (unit + start / (m * e))
                narrow = "narrow" if strain > unit else "no creep"
                seen["behind" if strain >= 2 * unit else narrow] += 1

            # at least the creep strain of the bulk from the second range on
            limit = high * bulk * harder
            sides = (m * e, a / k, limit), (e, a, bulk)
            first, second = ((limit / bulk + share) / m * unit for share in (low, high))
            for strain in (second, second * (1 + mpf(spread(rng, 1e-9, 1e4)))):
                for time in times:
                    (start, _), lead = steady_lead(sides, n, strain, time)
                    assert lead >= -rounding * (unit + start / (m * e))
                seen["ahead"] += 1

            # between the two the length of the dwell decides
            if n > 1 and harder > 1 and m != strength:
                for share in shares:
                    strain = first + (second - first) * share
                    leads = [
                        steady_lead(sides, n, strain, time)[1] for time in (mpf(10) ** -30, endless)
                    ]
                    assert min(leads) < 0 < max(leads)
                    seen["between" if strain >= 2 * unit else "soft"] += 1

            if case % 10 == 0:
                starts, _ = steady_lead(sides, n, strain, times[1])
                for (modulus, factor, own), start in zip(sides, starts, strict=True):
                    length = times[1] / (modulus * factor * own ** (n - 1))
                    found = settled(modulus, factor, n, own, modulus * strain, length)
                    if found is not None:
                        assert abs(found - start) < rounding * own
                        seen["cycled"] += 1
    assert min(seen.values()) > 100, seen


def test_regions_needs_strain_control():
    """A layer of a fifth of the section in five slices, graded to 2.73 times the yield stress, 1.31
    times the modulus and 1.37 times the creep strength of the bulk, n = 9.8, at three bulk yield
    strains. That is below the first printed range of 3.08 for the surface. From the steady starts
    the surface stays below the creep strain of the bulk with Z = 1. With Z = 30 its creep strain
    passes 1.5 times that of the bulk later in the same dwell."""
    share = np.array([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    limits, moduli, strengths = 1 + 1.73 * share, 1 + 0.31 * share, 1 + 0.37 * share
    areas = np.array([0.8, *[0.04] * 5])
    laws = [partial(lambda s, h: math.copysign(abs(s / h) ** 9.8, s), h=h) for h in strengths]
    starts = np.minimum(limits, 3 * moduli - limits)
    assert 3 < (2.73 + 1.31) / 1.31
    highest = {}
    for z in (1, 30):
        section = Section(areas, moduli, laws, limits, (z - 1) / (areas @ moduli))
        dwell = section.dwell(starts, 800, 0.005)
        highest[z] = max(creep[-1] / creep[0] for _, creep, _, _ in dwell)
    assert highest[1] < 1
    assert highest[30] > 1.5


def test_regions_leaves_a_softer_slice_open_between_the_two_ranges():
    """With m = 2, k = 1 and the yield stress 1.9 of the slice, below C = 2, the strain range of 1.7
    lies between the two printed ones, 1.45 and 1.95. The length of the dwell does not decide there:
    the slice starts at 1.5 and the bulk at 0.7, and the slice is ahead in every dwell."""
    first, second = (1.9 + 1) / 2, (1.9 + 2) / 2
    assert first < 1.7 < second
    layer, bulk = min(1.9, 2 * 1.7 - 1.9), min(1.0, 1.7 - 1.0)
    assert layer > 2 * bulk
    for time in np.logspace(-9, 12, 100):
        slice_creep = norton(2.0, 1.0, 5.0, layer, time)[1]
        assert slice_creep > norton(1.0, 1.0, 5.0, bulk, time)[1]


def test_regions_widens_with_the_yield_stress_only_on_its_conditions():
    """With m = 1 and k^(1/n) = 2 a slice with the yield stress 1 of the bulk starts every dwell
    where the bulk does and has no more creep strain at any strain range. With the yield stress 1.2,
    still below C = 2, it starts at 1.1 at the strain range 2.3 and has more in a long dwell. The
    higher yield stress has narrowed the range in which the slice does not exceed the bulk."""
    n, k = 5.0, 2.0**5
    for strain in np.linspace(1.01, 20, 200):
        start = min(1.0, strain - 1.0)
        for time in np.logspace(-6, 12, 10):
            slice_creep = norton(1.0, 1 / k, n, start, time)[1]
            assert slice_creep <= norton(1.0, 1.0, n, start, time)[1]
    layer, bulk = min(1.2, 2.3 - 1.2), min(1.0, 2.3 - 1.0)
    assert norton(1.0, 1 / k, n, layer, 1e12)[1] > norton(1.0, 1.0, n, bulk, 1e12)[1]


def test_regions_needs_a_slice_that_is_hard_enough():
    """With m = 2, k^(1/n) = 1 and the yield stress 2 of the slice, below (2 m - c) = 3, the printed
    range is 1.5 bulk yield strains. The slice starts there at 1 and the bulk at 0.5, and the slice
    has the higher creep rate."""
    assert min(2.0, 2 * 1.5 - 2.0) == 1.0
    _, slice_ = norton(2.0, 1.0, 5.0, 1.0, 1e-3)
    _, bulk = norton(1.0, 1.0, 5.0, 0.5, 1e-3)
    assert slice_ > bulk
