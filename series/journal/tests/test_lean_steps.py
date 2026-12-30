"""The steps that the articles add to the results of the technical papers, tried apart from their
Lean proofs in `lean/Journal`."""

from __future__ import annotations

import math
import re
from fractions import Fraction
from itertools import permutations
from pathlib import Path

import numpy as np
import pytest
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from part6 import growth

LEAN = Path(__file__).resolve().parents[1] / "lean" / "Journal"


@pytest.mark.parametrize("source", sorted(LEAN.glob("*.lean")), ids=lambda path: path.name)
def test_no_proof_is_missing(source: Path) -> None:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source.read_text("utf-8"))


def test_elastic_loading_gives_the_closed_form() -> None:
    share, layer, bulk, tension, steady = sp.symbols("phi E_L E_B P s", positive=True)
    start = tension * layer / (share * layer + (1 - share) * bulk)
    compliance = 1 / layer + share / ((1 - share) * bulk)
    excess = compliance * (start - tension) + (1 / bulk - 1 / layer) * (steady - tension)
    assert sp.simplify(excess - steady * (1 / bulk - 1 / layer)) == 0


def test_the_allowance_of_two_bars_is_the_elastic_strain_that_the_layer_sheds() -> None:
    share, layer, bulk, start, steady = sp.symbols("phi E_L E_B sigma_0 s", positive=True)
    beside = -share / (1 - share) * (start - steady)
    difference = (start - steady) / layer - beside / bulk
    compliance = 1 / layer + share / ((1 - share) * bulk)
    assert sp.simplify(difference - compliance * (start - steady)) == 0


def test_unloading_leaves_the_layer_that_formed_under_load_in_compression() -> None:
    share, layer, bulk, tension, change, beside = sp.symbols("phi E_L E_B P x y")
    unloaded = share * (tension + change) + (1 - share) * (tension + beside)
    found = sp.solve([unloaded, change / layer - beside / bulk], [change, beside], dict=True)[0]
    residual = -(1 - share) * (layer - bulk) / (share * layer + (1 - share) * bulk) * tension
    assert sp.simplify(tension + found[change] - residual) == 0


@pytest.mark.parametrize("share", [0, 1 / 12, 0.4])
def test_sections_with_the_same_ratios_have_the_same_normalised_history(share: float) -> None:
    def history(modulus: float, rate: float, tension: float) -> np.ndarray:
        n, slower, ratio = 5, 22, 1.3
        red = tension / (modulus * rate * tension**n)

        def stress_rate(_: float, stress: np.ndarray) -> np.ndarray:
            bulk = (tension - share * stress) / (1 - share)
            compliance = 1 / (ratio * modulus) + share / ((1 - share) * modulus)
            return rate * (bulk**n - stress**n / slower) / compliance

        times = np.linspace(0, 3 * red, 20)
        found = solve_ivp(stress_rate, (0, 3 * red), [tension], "LSODA", times, rtol=1e-10, atol=0)
        return found.y[0] / tension

    np.testing.assert_allclose(history(157e3, 3e-19, 120), history(1, 2, 0.7), rtol=1e-7)


def excess_and_bound(rng: np.random.Generator) -> tuple[float, float, bool] | None:
    """The most by which a layer that is present before loading creeps more than the section without
    a layer, its bound, and whether the bulk yields again. The bulk has the modulus 1 and the yield
    stress 1. As the layer sheds stress, the stress of the bulk only rises, and its plastic strain
    follows from it."""
    n, share, modulus, tension = (
        rng.uniform(*pair) for pair in ((1, 12), (0.01, 0.6), (0.8, 2), (0.3, 3))
    )
    hardening, slower, limit = 10 ** rng.uniform(-2, 1), 10 ** rng.uniform(0, 2), rng.uniform(1, 5)

    def bulk(stress: float) -> float:
        return (tension - share * stress) / (1 - share)

    def plastic(stress: float) -> float:
        return max(stress - 1, 0) / hardening

    def apart(stress: float) -> float:
        return stress / modulus - bulk(stress) - plastic(bulk(stress))

    top = min(limit, 0.999 * tension / share)
    start = top if apart(top) < 0 else brentq(apart, 0, top)
    if start < tension:
        return None
    ratio = slower ** (1 / n)
    least = min(start, ratio * tension / (1 - share + share * ratio))
    compliance = 1 / modulus + share / (1 - share)
    surface = max(1, bulk(start)) - 1e-12

    def rates(_: float, now: np.ndarray) -> list[float]:
        beside = bulk(now[0])
        layer = np.sign(now[0]) * abs(now[0] / tension) ** n / slower
        gap = np.sign(beside) * abs(beside / tension) ** n - layer
        yields = gap < 0 and beside >= surface
        return [gap / (compliance + share / (1 - share) / hardening * yields), layer]

    end = 3 * 10 ** rng.uniform(-3, 1.5) * (tension + plastic(tension))
    found = solve_ivp(
        rates, (0, end), [start, 0], "BDF", np.linspace(0, end, 40), rtol=1e-8, atol=1e-11
    )
    assert found.y[0].min() >= least - 1e-6
    bound = compliance * (start - least) + plastic(tension) - plastic(bulk(start))
    again = plastic(bulk(found.y[0, -1])) > plastic(bulk(start)) + 1e-9
    return float(np.max(found.y[1] - found.t)), bound, again


def test_the_bound_for_a_bulk_that_yields_holds_and_is_sharp() -> None:
    rng = np.random.default_rng(7)
    cases = [case for case in (excess_and_bound(rng) for _ in range(150)) if case]
    assert all(excess <= bound + 1e-6 for excess, bound, _ in cases)
    assert sum(again for *_, again in cases) > 20
    assert max(excess / bound for excess, bound, _ in cases if bound > 1e-3) > 0.9


def test_steps_on_crack_growth_with_numbers() -> None:
    """A crack that starts deeper stays deeper, and N equal dwells stay below N times one bound."""
    law, load = growth.GrowthLaw(), 40.0
    zones = [growth.Zone(0.14, 0.01, 1.37), growth.Zone(math.inf, 0.21)]
    starts = np.geomspace(0.005, 0.3, 12)
    ends = [growth.depth_after(load, start, zones, 9.82, 0.42, law) for start in starts]
    assert np.all(np.diff(ends) >= 0) and ends[-1] > ends[0]

    modulus, follow, first, hours, q = 146e3, 3.0, 300.0, 1000.0, law.exponent
    for exponent, rate in ((3.0, 1e-6), (9.82, 1e-7), (9.82, 1e-3)):

        def relax(_: float, now: np.ndarray, n: float = exponent, r: float = rate) -> list[float]:
            creep = r * (now[0] / first) ** n
            return [-modulus / follow * creep, (now[0] * creep) ** q]

        run = solve_ivp(relax, (0, hours), [first, 0], "LSODA", rtol=1e-9, atol=1e-12)
        last, found = run.y[:, -1]
        bound = (follow * (first**2 - last**2) / (2 * modulus)) ** q * hours ** (1 - q)
        whole = (follow * first**2 / (2 * modulus)) ** q * hours ** (1 - q)
        assert found <= bound <= whole


def test_a_creep_rate_independent_of_the_life_adds_to_the_scatter() -> None:
    """All pairs of 40 lives and 30 creep rates, for three curves of the damage with time."""
    rng = np.random.default_rng(6)
    life, rate = rng.lognormal(0, 0.5, 40), rng.lognormal(0, 0.8, 30)
    k, e = (values.ravel() for values in np.meshgrid(life, rate))
    for curve in (np.sqrt, lambda t: 1 - np.exp(-t), lambda t: t):
        time = 0.7
        damage = np.log(curve(e * time) / (k * e))
        parts = np.var(np.log(life)) + np.var(np.log(curve(rate * time) / rate))
        assert np.var(damage) == pytest.approx(parts)
        assert np.var(damage) >= np.var(np.log(life)) * (1 - 1e-12)


def test_a_section_that_yields_and_creeps_faster_repeats_the_same_history() -> None:
    """Two bars under a steady load, one of which is at its yield stress for a while."""
    modulus, yield_stress, area, load, exponent = 1.0, 1.0, 0.5, 0.9, 3.0
    slow = np.array([0.02, 1.0])

    def history(faster: float, times: np.ndarray) -> np.ndarray:
        def rates(_: float, now: np.ndarray) -> list[float]:
            first = min(now[0], yield_stress)
            stress = np.array([first, (load - area * first) / (1 - area)])
            creep = faster * slow * stress**exponent
            change = modulus * area * (creep[1] - creep[0])
            return [0.0 if now[0] >= yield_stress and change > 0 else change, creep[0]]

        run = solve_ivp(rates, (0, times[-1]), [0.9, 0.0], "RK45", times, rtol=1e-8, max_step=0.02)
        return np.minimum(run.y, [[yield_stress], [np.inf]])

    times = np.linspace(0, 4, 9)
    once = history(1.0, times)
    assert once[0, -1] == yield_stress and once[0, 0] < yield_stress
    assert history(2.5, times / 2.5) == pytest.approx(once, rel=1e-4)


def test_the_transient_and_the_stress_states_of_a_crack() -> None:
    """The transient by differences, the plane strain rate from its yield function."""
    creep, start, stress, power, time = 0.3, 1.7, 4.18, 0.421, 5.0

    def strain(at: float) -> float:
        return brentq(lambda e: e - creep * at**power * (start / e) ** stress, 1e-6, 1e3)

    rate = (strain(time * 1.0001) - strain(time * 0.9999)) / (2e-4 * time)
    share = start / strain(time) * rate / (start / time)
    assert share == pytest.approx(power / (stress + 1), rel=1e-5)

    def dissipation(along: float) -> float:
        """Of the stress along the front, at the unit stress across the crack."""
        across, side = 1.0, 0.0
        parts = (across - along) ** 2 + (along - side) ** 2 + (side - across) ** 2
        return math.sqrt(parts / 2) ** 10.82

    free = min(np.linspace(0, 1, 20001), key=dissipation)  # no strain rate along the front
    assert free == pytest.approx(0.5, abs=1e-3)
    assert dissipation(free) == pytest.approx((math.sqrt(3) / 2) ** 10.82)


def share_above(casts: list[tuple[float, float]], curves: list) -> Fraction:
    """The share of all orders of the casts in which the last one exceeds, on one of the damage
    curves at least, the highest factor of the others times the damage of their geometric mean."""
    above = 0
    orders = list(permutations(casts))
    for *tested, (life, ductility) in orders:
        mean = [math.prod(values) ** (1 / len(tested)) for values in zip(*tested, strict=True)]
        factor = max(max(mean[0] / k, mean[1] / y) for k, y in tested)
        damages = [
            (curve(ductility / life) / ductility, curve(mean[1] / mean[0]) / mean[1])
            for curve in curves
        ]
        above += any(cast > factor * reference * (1 + 1e-12) for cast, reference in damages)
    return Fraction(above, len(orders))


def test_a_reference_from_the_tests_serves_one_component_and_not_two() -> None:
    def constant_stress(time: float) -> float:
        return time

    def relaxed(_: float) -> float:
        return 1.0

    three = [(1.0, 1.0), (4.0, 1 / 4), (16.0, 1 / 16)]
    assert share_above(three, [constant_stress, relaxed]) == Fraction(2, 3)
    random = np.random.default_rng(5)
    reached = 0
    for _ in range(40):
        casts = [tuple(np.exp(pair)) for pair in random.normal(size=(5, 2))]
        for curve in (constant_stress, relaxed, math.sqrt, math.log1p):
            share = share_above(casts, [curve])
            assert share <= Fraction(1, 5)
            reached += share == Fraction(1, 5)
    assert reached > 0


def section_damage(law, ductility, factor: float) -> np.ndarray:
    """The damage of six fibres in tension with a small moment, free to extend and to bend, that
    creep `factor` times as fast as `law`."""
    depth = np.linspace(-1, 1, 6)
    plane = np.column_stack([np.ones(6), depth])
    keeps = np.eye(6) - plane @ np.linalg.pinv(plane)

    def rate(_: float, state: np.ndarray) -> np.ndarray:
        stress = 1 + 0.2 * depth - keeps @ state[:6]
        creep = factor * law(stress)
        return np.concatenate([creep, np.abs(creep) / ductility(stress)])

    solution = solve_ivp(rate, (0, 1), np.zeros(12), "LSODA", rtol=1e-9, atol=1e-12)
    return solution.y[6:, -1]


def test_the_highest_creep_rate_is_the_worst_case_for_one_cast_with_a_constant_factor() -> None:
    random = np.random.default_rng(11)
    for _ in range(10):
        exponent, hardest = random.uniform(1, 9), random.uniform(0.2, 0.9)

        def law(x: np.ndarray, n: float = exponent) -> np.ndarray:
            return np.abs(x) ** (n - 1) * x

        def ductility(x: np.ndarray, lost: float = hardest) -> np.ndarray:
            return 1 - lost * np.abs(x) / 1.5

        rising = np.array([section_damage(law, ductility, f) for f in (0.5, 0.8, 1.3, 2.0)])
        assert np.all(np.diff(rising, axis=0) > 0)


def test_the_highest_creep_rate_is_not_the_worst_case_for_another_stress_dependence() -> None:
    def law(x: np.ndarray) -> np.ndarray:
        return x**5

    def flatter(x: np.ndarray) -> np.ndarray:
        """Within a factor of 2 of the law above, and rising with stress."""
        return np.clip(1.78 * x**4, x**5 / 2, 2 * x**5)

    def even(x: np.ndarray) -> np.ndarray:
        return np.ones_like(x)

    assert section_damage(flatter, even, 1)[0] > 1.1 * section_damage(law, even, 2)[0]
