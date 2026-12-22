"""Checks of the Part VI models against exact results, and of its bounds against simulation."""

import math
from dataclasses import replace
from itertools import pairwise

import numpy as np
import pytest
from scipy.integrate import solve_ivp

from part1 import type_316h
from part1.dwell import simulate_dwell
from part6 import comparison, dwell, fracture
from part6.crack_fe import Crack, solve
from part6.growth import (
    EDGE_CRACK,
    GrowthLaw,
    Zone,
    crowded_length,
    depth_after,
    driving_length,
    growth_load,
    load_bound,
    shallow_factor,
)

N, Q = 9.82, 0.85


def test_single_crack_in_linear_material_is_the_edge_crack() -> None:
    assert solve(Crack(1.0, 40, 40)).driving_force == pytest.approx(EDGE_CRACK, rel=0.01)


@pytest.mark.parametrize("n", [1.0, 5.0, N])
def test_crowded_cracks_reach_the_energy_limit(n: float) -> None:
    assert solve(Crack(n, 0.5, 8)).driving_force == pytest.approx(crowded_length(1, n), rel=0.005)


@pytest.mark.parametrize("n", [1.0, 3.0, 5.0, 7.0, N, 12.0])
def test_shallow_factor_fits_the_finite_elements(n: float) -> None:
    assert solve(Crack(n, 40, 40)).driving_force == pytest.approx(shallow_factor(n), rel=0.01)


@pytest.mark.parametrize("gap", [1.0, 2.0, 4.0, 8.0, 16.0])
def test_the_smaller_limit_bounds_the_driving_length(gap: float) -> None:
    exact = solve(Crack(N, gap, max(8, 5 * gap))).driving_force
    assert 0.85 * driving_length(1, N, 2 * gap) < exact < 1.01 * driving_length(1, N, 2 * gap)


def test_unequal_cracks_join_the_two_equal_cases() -> None:
    alone, among_equals = solve(Crack(N, 2, 20)), solve(Crack(N, 1, 20))
    assert solve(Crack(N, 2, 20, neighbour=0.25)).driving_force == pytest.approx(
        alone.driving_force, rel=0.02
    )
    assert solve(Crack(N, 2, 20, neighbour=1.0)).driving_force == pytest.approx(
        among_equals.driving_force, rel=0.02
    )


def test_a_layer_as_strong_as_the_bulk_changes_nothing() -> None:
    plain, layered = solve(Crack(5.0, 20, 20)), solve(Crack(5.0, 20, 20, 1.6, 1.0))
    assert layered.driving_force == pytest.approx(plain.driving_force, rel=0.01)


def test_domain_independence_near_the_interface() -> None:
    assert solve(Crack(N, 20, 20, 1 / 0.9, 1.37)).spread < 0.01


@pytest.mark.parametrize("spacing", [0.4, math.inf])
def test_depth_agrees_with_integration(spacing: float) -> None:
    law, zones = GrowthLaw(), [Zone(0.14, 0.01, 1.37), Zone(math.inf, 0.21)]

    def growth(_: float, a: np.ndarray) -> list[float]:
        zone = zones[0] if a[0] < zones[0].depth else zones[1]
        length = driving_length(a[0], N, spacing)
        return [law.per_load(length, zone.ductility) * zone.stress_ratio**Q]

    run = solve_ivp(growth, (0, 3), [0.02], rtol=1e-8, atol=1e-10, max_step=1e-3)
    assert depth_after(3, 0.02, zones, N, spacing) == pytest.approx(run.y[0, -1], rel=1e-3)


@pytest.mark.parametrize("creep", ["with primary creep", "secondary only"])
@pytest.mark.parametrize("follow_up", [1.0, 3.0])
@pytest.mark.parametrize("hours", [10.0, 1000.0, 30000.0])
def test_dwell_bound_holds_for_any_creep_law(creep: str, follow_up: float, hours: float) -> None:
    material = type_316h.material()
    if creep == "secondary only":
        material = replace(material, creep=type_316h.secondary_creep_law())
    history = simulate_dwell(material, start_stress=300, hours=hours, follow_up=follow_up)
    step = np.diff(history.hours)
    stress = (history.stress[1:] + history.stress[:-1]) / 2
    load = growth_load(stress * np.diff(history.creep_strain) / step, history.hours, Q)
    scale = (300**2 / material.modulus) ** Q * hours ** (1 - Q)
    work = follow_up * (300**2 - history.stress[-1] ** 2) / (2 * material.modulus)
    assert load <= load_bound(work, hours, Q) * (1 + 1e-6)
    assert load / scale <= dwell.any_law(follow_up, Q)
    if creep == "secondary only":
        ratio = np.array([history.stress[-1] / 300])
        exact = dwell.norton(ratio, type_316h.secondary_creep_exponent(), follow_up, Q)[0]
        assert load / scale == pytest.approx(exact, rel=0.01)
        assert exact <= dwell.norton_worst(type_316h.secondary_creep_exponent(), follow_up, Q)[1]


def test_worst_relaxation_ratio_is_the_peak() -> None:
    ratio, peak = dwell.norton_worst(N, 1, Q)
    curve = dwell.norton(np.linspace(0.05, 0.99, 2000), N, 1, Q)
    assert curve.max() == pytest.approx(peak, rel=1e-4)
    assert dwell.norton(np.array([ratio]), N, 1, Q)[0] == pytest.approx(peak, rel=1e-6)


def test_published_tests_are_all_read() -> None:
    data = comparison.tests()
    assert len(data.strain) == 23
    assert (data.deepest > data.layer).sum() == 18


def test_thick_layer_cracks_lie_on_a_straight_line_that_starts_deep():
    data = comparison.tests()
    exact = comparison.straight_line(0.1 + 0.02 * comparison.loads(data), comparison.loads(data))
    assert exact["start"] == pytest.approx(0.1) and exact["slope"] == pytest.approx(0.02)
    line = comparison.straight_line(data.deepest[data.thick], comparison.loads(data)[data.thick])
    assert line["start"] > comparison.FIRST_DEPTH + 5 * line["start_error"]
    assert abs(line["curvature_over_error"]) < 1
    assert data.stress.max() <= 260  # no cracks in the layer from loading alone


def test_edge_crack_under_uniform_stress() -> None:
    assert fracture._edge_crack(2.0, 600) == pytest.approx(1.1215, rel=2e-3)


def test_stress_of_the_layer_counts_for_less_than_its_share_of_the_depth() -> None:
    """Statement F1 for an edge crack, and for the surface cracks in tubes of the workbook."""
    for share in np.linspace(0.05, 0.98, 25):
        assert fracture.layer_share(float(share)) < share
    for depth in fracture.TUBE:
        limit = 1.0 if depth <= 0.5 else 1.02
        assert max(fracture.falling_stress(depth)) < limit


@pytest.mark.parametrize("depth", [1.05, 1.5, 4.0])
def test_extra_depth_bounds_the_flow_of_a_strong_layer(depth: float) -> None:
    """Statement F2 is elastic. The same expression bounds J when both materials flow."""
    strength = 2.7
    layered = solve(Crack(N, layer=1 / depth, strength=strength)).driving_force
    alone = solve(Crack(N)).driving_force
    extra = fracture.extra_depth(strength, 1 / depth)
    assert 1.0 < layered / alone < (1 + extra) ** 2


@pytest.mark.parametrize("spacing", [math.inf, 0.42, 3.0])
def test_share_of_life_lies_between_the_two_ratios(spacing: float) -> None:
    """Statement F7, with the growth load of each step of depth integrated numerically."""
    start, middle, end = 0.1, 0.6, 2.0

    def load(low: float, high: float) -> float:
        x = np.linspace(low, high, 20001)
        y = np.array([driving_length(float(a), N, spacing) ** -Q for a in x])
        return float(np.trapezoid(y, x))

    share = load(middle, end) / load(start, end)
    assert math.log(end / middle) / math.log(end / start) - 1e-6 < share
    assert share < (end - middle) / (end - start) + 1e-6


@pytest.mark.parametrize("wall", [2.0, 10.0, 40.0])
def test_toughness_for_collapse_is_below_the_closed_bound(wall: float) -> None:
    """Statement F8, with the largest factor of the table."""
    modulus, proof = 144e3, 189.0
    needed = fracture.toughness_for_collapse(wall, modulus, proof)
    bound = 2 / (3 * math.sqrt(3)) * 1.783 * proof * math.sqrt(math.pi * wall * 1e-3)
    assert needed < bound / fracture.assessment_curve(1.0, modulus, proof)


def test_assessment_curve_starts_at_one_and_falls() -> None:
    values = [fracture.assessment_curve(x, 144e3, 189.0) for x in np.linspace(0, 1, 50)]
    assert values[0] == 1.0
    assert all(b < a for a, b in pairwise(values))


def test_wall_for_collapse_is_exact() -> None:
    """Statement F9 with the factors of the table: at the limit wall the worst crack lies on the
    curve, and the wall is in proportion to J."""
    modulus, proof = 144e3, 189.0
    for j in (15.0, 30.0, 395.0):
        k = fracture.toughness_from_j(j, modulus)
        wall = fracture.wall_for_collapse(k, modulus, proof)
        assert fracture.toughness_for_collapse(wall, modulus, proof) == pytest.approx(k, rel=1e-6)
        assert wall / j == pytest.approx(1.884, rel=1e-3)


def test_fracture_never_comes_first_in_a_thinner_wall() -> None:
    modulus, proof, wall = 144e3, 189.0, 30.0
    k = fracture.toughness_for_collapse(wall, modulus, proof)
    for ratio in np.linspace(0.2, 0.9, 15):
        stress = float(ratio) * proof
        collapse = 1 - float(ratio)
        thin = fracture.critical_depth(0.98 * wall, stress, k, modulus, proof) / (0.98 * wall)
        thick = fracture.critical_depth(3 * wall, stress, k, modulus, proof) / (3 * wall)
        assert thin == pytest.approx(collapse)
        assert thick < collapse


def test_layer_lowers_the_limit_wall_by_a_few_extra_depths() -> None:
    modulus, proof, extra = 144e3, 189.0, fracture.extra_depth(2.73, 0.2)
    for j in (15.0, 30.0, 395.0):
        k = fracture.toughness_from_j(j, modulus)
        bare = fracture.wall_for_collapse(k, modulus, proof)
        layered = fracture.wall_for_collapse(k, modulus, proof, extra)
        assert 2 * extra < bare - layered < 6 * extra
