"""Checks of the Part VI models against exact results, and of its bounds against simulation."""

import math
from dataclasses import replace
from itertools import pairwise

import numpy as np
import pytest
from scipy.integrate import quad, solve_bvp, solve_ivp
from scipy.optimize import brentq

from part1 import type_316h
from part1.dwell import simulate_dwell
from part1.materials import CreepLaw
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
    load_per_ductility,
    lost_life,
    shallow_factor,
    used_ductility,
)

N, Q = 9.82, 0.85


def test_single_crack_in_linear_material_is_the_edge_crack() -> None:
    assert solve(Crack(1.0, 40, 40)).driving_force == pytest.approx(EDGE_CRACK, rel=0.01)


@pytest.mark.parametrize("n", [1.0, 5.0, N])
def test_crowded_cracks_reach_the_energy_limit(n: float) -> None:
    assert solve(Crack(n, 0.5, 8)).driving_force == pytest.approx(crowded_length(1, n), rel=0.005)


@pytest.mark.parametrize("along", [-0.5, 0.5, 1.0])
def test_linear_material_does_not_feel_the_strain_along_the_front(along: float) -> None:
    """By superposition C* is that of plane strain at the same stress across the crack. The strain
    rate across it, and so the creep power, is smaller by the factor (2 + along)/2."""
    force = solve(Crack(1.0, 40, 40, along=along)).driving_force
    assert force == pytest.approx(EDGE_CRACK * (2 + along) / 2, rel=0.01)


@pytest.mark.parametrize("along", [-0.5, 1.0])
@pytest.mark.parametrize("n", [1.0, 5.0, N])
def test_crowded_cracks_release_all_but_the_work_along_the_front(n: float, along: float) -> None:
    """Far from the cracks both strain rates do work. Between them only that along the front does,
    at the stress of a bar."""
    whole = (4 / 3 * (1 + along + along**2)) ** ((1 + 1 / n) / 2)
    strip = abs(along) ** (1 + 1 / n)
    across = 2 / 3 * (2 + along) * (4 / 3 * (1 + along + along**2)) ** ((1 / n - 1) / 2)
    expected = n / (n + 1) * (whole - strip) / across
    found = solve(Crack(n, 0.5, 8, along=along)).driving_force
    assert found == pytest.approx(expected, rel=0.005)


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


def test_histories_with_one_growth_load_give_one_depth() -> None:
    """Statements G0 to G2. Creep power that rises, that falls and that jumps, through a layer."""
    law, zones = GrowthLaw(), [Zone(0.14, 0.01, 1.37), Zone(math.inf, 0.21)]
    histories = (lambda t: 0.4 + t, lambda t: 3 * math.exp(-t), lambda t: 0.2 if t < 1 else 1.9)
    for power in histories:

        def growth(t: float, a: np.ndarray, power=power) -> list[float]:
            zone = zones[0] if a[0] < zones[0].depth else zones[1]
            length = driving_length(a[0], N, 0.6)
            return [law.per_load(length, zone.ductility) * (zone.stress_ratio * power(t)) ** Q]

        run = solve_ivp(growth, (0, 2), [0.02], rtol=1e-8, atol=1e-10, max_step=1e-3)
        load = quad(lambda t, power=power: power(t) ** Q, 0, 2, points=[1])[0]
        assert run.y[0, -1] > 0.14
        assert depth_after(load, 0.02, zones, N, 0.6) == pytest.approx(run.y[0, -1], rel=1e-3)


def test_the_curve_of_depth_against_growth_load_bends_as_the_growth_function_does() -> None:
    """Statements G4 and G5. Past the turn at 0.05 mm a crack in the row has a growth function
    that is constant in the layer and lower beyond it."""
    layered = [Zone(0.14, 0.01, 1.37), Zone(math.inf, 0.21)]

    def bends(start: float, zones: list[Zone], spacing: float) -> np.ndarray:
        depths = [depth_after(x, start, zones, N, spacing) for x in np.linspace(0, 2, 60)]
        return np.diff(depths, 2)

    alone = bends(0.02, [Zone(math.inf, 0.21)], math.inf)
    row = bends(0.05, layered, 0.6)
    assert np.all(alone > 0)
    assert np.all(row < 1e-12) and row.min() < -1e-3
    both = bends(0.02, layered, math.inf)
    assert both.min() < 0 < both.max()


def test_only_a_growth_rate_that_falls_to_zero_stops_a_crack() -> None:
    """Statements G6 and G7. The first crack grows in primary creep, whose rate is infinite at the
    start, with a growth function that falls to zero at the depth 1."""
    start, scale = 0.2, 4.0

    def growth(t: float, a: np.ndarray) -> list[float]:
        return [scale * a[0] ** Q * (1 - a[0]) * t**-0.6]

    run = solve_ivp(growth, (1e-12, 1), [start], rtol=1e-10, atol=1e-13)
    load = run.t**0.4 / 0.4  # the integral of t^-0.6
    bound = 1 - (1 - start) * np.exp(-scale * load)
    assert np.all(run.y[0] <= bound + 1e-9)
    assert run.y[0, -1] > 0.99 and bound[-1] < 1

    slow = GrowthLaw().per_load(driving_length(0.05, N, 0.6), 0.4)  # the least on the way
    zones = [Zone(0.14, 0.01), Zone(math.inf, 0.4)]
    assert depth_after((0.5 - 0.05) / slow, 0.05, zones, N, 0.6) > 0.5


@pytest.mark.parametrize("spacing", [0.4, math.inf])
def test_used_ductility_agrees_with_a_crack_grown_in_time(spacing: float) -> None:
    """Statement L5: the creep strain when the crack arrives, for two ductilities."""
    law, rate, stress, start, end = GrowthLaw(), 2e-6, 300.0, 0.02, 0.14
    for ductility in (0.01, 0.05):

        def growth(_: float, a: np.ndarray, ductility=ductility) -> list[float]:
            return [
                law.per_load(driving_length(a[0], N, spacing), ductility) * (stress * rate) ** Q
            ]

        def arrives(_: float, a: np.ndarray, *__: float) -> float:
            return a[0] - end

        arrives.terminal = True
        run = solve_ivp(growth, (0, 1e8), [start], rtol=1e-9, atol=1e-12, events=arrives)
        used = rate * run.t[-1] / ductility
        assert used == pytest.approx(used_ductility(rate, stress, start, end, N, spacing), rel=1e-4)


def test_layer_and_bulk_at_one_creep_rate() -> None:
    """Statements L3 and L4. The stress of each is found from its own creep law."""
    bulk = CreepLaw.norton(1e-26, 8.0)
    layer = bulk.scaled(1 / comparison.SLOWER)
    rate, slower = 1e-6, comparison.SLOWER

    def stress(law: CreepLaw) -> float:
        return brentq(lambda s: law.rate(s) - rate, 1.0, 1e4, xtol=1e-10)

    power = stress(layer) * rate
    assert power / (stress(bulk) * rate) == pytest.approx(slower ** (1 / 8))
    assert power / (stress(bulk) * layer.rate(stress(bulk))) == pytest.approx(slower ** (1 + 1 / 8))


@pytest.mark.parametrize("spacing", [0.4, math.inf])
def test_one_mean_ductility_stands_for_a_graded_profile(spacing: float) -> None:
    law, start, end = GrowthLaw(), 0.02, 0.5

    def ductility(a: float) -> float:
        return 0.01 + 0.4 * a**2

    def weight(a: float) -> float:
        return 1 / law.per_load(driving_length(a, N, spacing), 1.0)

    turn = [crowded_length(spacing, N) / shallow_factor(N)] if spacing < 1 else None
    load = quad(lambda a: ductility(a) * weight(a), start, end, points=turn)[0]
    mean = load / load_per_ductility(start, end, N, spacing)
    assert ductility(start) < mean < ductility(end)
    assert depth_after(load, start, [Zone(math.inf, mean)], N, spacing) == pytest.approx(end)


@pytest.mark.parametrize("spacing", [0.4, math.inf])
@pytest.mark.parametrize("rate_power", [-0.3, 0.3])
def test_a_lower_bound_on_the_ductility_is_safe(spacing: float, rate_power: float) -> None:
    """The ductility changes with depth, time and creep rate, and never falls below 5 %."""
    law, least = GrowthLaw(), 0.05

    def power(t: float) -> float:
        return 1.5 + math.sin(7 * t)

    def growth(t: float, a: np.ndarray) -> list[float]:
        ductility = least * (1 + a[0] + math.cos(20 * t) ** 2) + 0.02 * power(t) ** rate_power
        return [law.per_load(driving_length(a[0], N, spacing), ductility) * power(t) ** Q]

    run = solve_ivp(growth, (0, 1), [0.02], rtol=1e-9, atol=1e-11, max_step=1e-2)
    for t, depth in zip(run.t[1::10], run.y[0, 1::10], strict=True):
        load = quad(lambda s: power(s) ** Q, 0, t)[0]
        assert depth < depth_after(load, 0.02, [Zone(math.inf, least)], N, spacing)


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


@pytest.mark.parametrize("elastic", [0.2, 1.0])
def test_transient_bound_holds_with_two_driving_lengths(elastic: float) -> None:
    """Statement W5 in units of stress²/modulus and of the dwell: Norton creep with a steady
    driving length of 1 and an elastic one of `elastic`."""
    for relaxation in (0.3, 0.7, 0.95):
        rate = (relaxation ** (1 - N) - 1) / (N - 1)

        def total(root: float, rate: float = rate) -> float:
            t = root ** (1 / (1 - Q))  # takes the steep start out of the integral
            stress = (1 + (N - 1) * rate * t) ** (-1 / (N - 1))
            steady = rate * stress ** (N + 1)
            return (steady * t + elastic / (N + 1)) ** Q / (1 - Q)

        load = quad(total, 0, 1)[0]
        assert load <= dwell.any_law(1, Q) + elastic**Q * dwell.transient(N, Q)


@pytest.mark.parametrize("elastic", [0.2, 0.38, 1.0])
def test_the_sum_is_never_below_the_interpolation(elastic: float) -> None:
    """Statement W6 for n = 8.2, a steady driving length of 1 and an elastic one of `elastic`. The
    ratio of total to elastic strain is the right variable only if the two are equal."""
    n = 8.2
    creep = np.geomspace(1e-5, 1e2, 400)  # creep strain over elastic strain
    total = 1 + elastic / ((n + 1) * creep)

    def interpolation(x: np.ndarray) -> np.ndarray:
        return x ** (n + 1) / (x ** (n + 1) - 1)

    joined = interpolation(1 + creep / elastic)
    assert np.all(joined <= total)
    assert joined[0] == pytest.approx(total[0], rel=1e-3)
    assert joined[-1] == pytest.approx(1, rel=1e-3)
    assert np.all(interpolation(1 + creep) <= total) == (elastic == 1)


@pytest.mark.parametrize("factor", [1.01, 1.27])
def test_error_in_the_driving_length_changes_the_growth_load_by_its_power(factor: float) -> None:
    """Statement G8 with an error that varies with depth between the two limits."""
    law, x = GrowthLaw(), np.linspace(0.1, 2, 4001)
    length = np.array([driving_length(float(a), N, 0.6) for a in x])
    wrong = length * factor ** np.sin(9 * x)
    load, estimate = (
        float(np.trapezoid([1 / law.per_load(float(r), 0.1) for r in lengths], x))
        for lengths in (length, wrong)
    )
    assert factor**-Q <= estimate / load <= factor**Q


def test_worst_relaxation_ratio_is_the_peak() -> None:
    ratio, peak = dwell.norton_worst(N, 1, Q)
    curve = dwell.norton(np.linspace(0.05, 0.99, 2000), N, 1, Q)
    assert curve.max() == pytest.approx(peak, rel=1e-4)
    assert dwell.norton(np.array([ratio]), N, 1, Q)[0] == pytest.approx(peak, rel=1e-6)


def test_the_fits_find_the_powers_that_made_the_data() -> None:
    data = comparison.tests()
    depth = np.array([0.5, 1.0, 2.0, 3.0])[data.condition] * comparison.loads(data, 0.7)
    assert comparison.fitted_exponent(depth, data)["q"] == pytest.approx(0.7, abs=1e-3)
    rate = data.strain / data.hours
    assert comparison.trend(rate, 3 * rate**0.4)["power"] == pytest.approx(0.4)


def test_mean_ratio_and_scatter_factor_by_hand() -> None:
    """Predictions of one and of four times the depth: a mean of two, times or over two."""
    found = comparison.against(np.array([1.0, 8.0]), np.array([1.0, 2.0]))
    assert found == pytest.approx({"mean": 2.0, "scatter": 2.0, "least": 1.0, "most": 4.0})


def test_growth_load_of_a_test_by_hand() -> None:
    """The first test: the creep work to the power q, times the time to the power 1 - q."""
    data = comparison.tests()
    work = data.stress[0] * data.strain[0]
    assert comparison.loads(data)[0] == pytest.approx(
        math.exp(Q * math.log(work) + (1 - Q) * math.log(data.hours[0]))
    )


def test_published_tests_are_all_read() -> None:
    data = comparison.tests()
    assert len(data.strain) == 23
    assert (data.deepest > data.layer).sum() == 18


@pytest.mark.parametrize("spacing", comparison.SPACINGS)
def test_the_implied_ductility_gives_the_measured_depth_back(spacing: float) -> None:
    data = comparison.tests()
    past, values = comparison.past_layer(data), comparison.implied_ductility(data, spacing)
    for index, value in zip(np.flatnonzero(past), values, strict=True):
        depth = comparison.predict(data, spacing, bulk=value)[index]
        assert depth == pytest.approx(data.deepest[index])


def test_thick_layer_cracks_lie_on_a_straight_line_that_starts_deep():
    data = comparison.tests()
    exact = comparison.straight_line(0.1 + 0.02 * comparison.loads(data), comparison.loads(data))
    assert exact["start"] == pytest.approx(0.1) and exact["slope"] == pytest.approx(0.02)
    line = comparison.straight_line(data.deepest[data.thick], comparison.loads(data)[data.thick])
    assert line["start"] > comparison.FIRST_DEPTH + 5 * line["start_error"]
    assert abs(line["curvature_over_error"]) < 1
    assert data.stress.max() <= 260  # no cracks in the layer from loading alone
    for q in np.linspace(0.1, 1.0, 19):  # the finding does not hang on the usual exponent
        load = comparison.loads(data, float(q))[data.thick]
        line = comparison.straight_line(data.deepest[data.thick], load)
        assert line["start"] > comparison.FIRST_DEPTH + 2 * line["start_error"]
        assert abs(line["curvature_over_error"]) < 2


def test_edge_crack_under_uniform_stress() -> None:
    assert fracture._edge_crack(2.0, 600) == pytest.approx(1.1215, rel=2e-3)


def test_stress_of_the_layer_counts_for_less_than_its_share_of_the_depth() -> None:
    """Statement F1 for an edge crack, and for the surface cracks in tubes of the workbook."""
    for share in np.linspace(0.05, 0.98, 25):
        assert fracture.layer_share(float(share)) < share
    for depth in fracture.TUBE:
        limit = 1.0 if depth <= 0.5 else 1.02
        assert max(fracture.falling_stress(depth)) < limit


def test_weight_of_an_edge_crack_passes_its_mean_once() -> None:
    """The hypothesis of statements F1 and F12. The weight is flat to a fifth of the depth and then
    rises. The fit of the handbook of Tada, Paris and Irwin has the same shape."""
    x, weight = fracture.edge_weight()
    assert np.count_nonzero(np.diff(weight > 1)) == 1
    assert np.interp(1.0, weight[x > 0.5], x[x > 0.5]) == pytest.approx(0.79, abs=0.01)
    inside = (x > 0.05) & (x < 0.95)
    assert np.all(np.diff(weight[inside]) > -1e-3)
    fit = 2 * (1.3 - 0.3 * x**1.25) / (math.pi * 1.1215 * np.sqrt(1 - x**2))
    assert weight[inside] == pytest.approx(fit[inside], rel=0.02)


@pytest.mark.parametrize("depth", [1.05, 1.5, 4.0])
def test_extra_depth_bounds_the_flow_of_a_strong_layer(depth: float) -> None:
    """Statement F2 is elastic. The same expression bounds J when both materials flow."""
    strength = 2.7
    layered = solve(Crack(N, layer=1 / depth, strength=strength)).driving_force
    alone = solve(Crack(N)).driving_force
    extra = fracture.layer_delta(strength, 1 / depth)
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


def test_only_the_upper_limit_holds_for_a_crack_deep_in_the_wall() -> None:
    """Statement F7 for the tabulated crack in a tube. Its factor rises with depth, so the driving
    length rises faster than the depth and the lower limit of F7b fails."""

    def load(low: float, high: float) -> float:
        return quad(lambda x: (fracture.tube_factor(x) ** 2 * x) ** -1.0, low, high, points=[0.5])[
            0
        ]

    start, middle, end = 0.2, 0.5, 0.8
    share = load(middle, end) / load(start, end)
    assert share < (end - middle) / (end - start)
    assert share < math.log(end / middle) / math.log(end / start)


def test_life_lost_by_fracture() -> None:
    """The value for one crack against the integral of its growth function, between its limits."""
    critical, collapse, start = 0.3, 0.5, 0.01

    def load(low: float, high: float) -> float:
        return quad(lambda x: 1 / GrowthLaw().per_load(shallow_factor(N) * x, 0.21), low, high)[0]

    lost = lost_life(critical, collapse, start)
    assert lost["single"] == pytest.approx(load(critical, collapse) / load(start, collapse))
    assert lost["logarithms"] < lost["single"] < lost["lengths"]
    assert lost["lengths"] == pytest.approx(0.2 / 0.49)
    assert lost["logarithms"] == pytest.approx(math.log(5 / 3) / math.log(50))


def test_an_assessment_with_bulk_properties_is_safe() -> None:
    """Statement F4 for an elastic edge crack in a wall of 10 mm that has crossed a layer of
    0.2 mm. The true K comes from the integral equation, the true limit load from the ligament."""
    modulus, proof, wall, layer = 144e3, 189.0, 10.0, 0.2
    passed = failed = 0
    for depth in (0.21, 0.4, 1.0, 3.0):
        share = fracture.layer_share(layer / depth)
        for strength in (1.4, 2.7):
            for stress in proof * np.linspace(0.1, 0.99, 12) * (1 - depth / wall):
                needed = fracture.toughness_needed(
                    depth,
                    wall,
                    stress,
                    modulus,
                    proof,
                    fracture.layer_delta(strength, layer),
                    lambda _: 1.1215,
                )
                root = math.sqrt(math.pi * depth * 1e-3)
                intensity = 1.1215 * stress * root * (1 + (strength - 1) * share)
                ratio = stress / (proof * (1 - depth / wall))
                for toughness in (0.5 * needed, needed, 2 * needed):
                    safe = intensity / toughness <= fracture.assessment_curve(ratio, modulus, proof)
                    passed += safe
                    failed += not safe
                    assert safe or toughness < needed
    assert passed and failed


def test_arrest_at_the_edge_of_the_layer() -> None:
    """Statement F5. The crack runs from half the depth of a layer without any toughness. K comes
    from the integral equation, at 1.5 times its static value."""
    layer, stress = 0.2, 516.0
    needed = fracture.toughness_for_arrest(layer, stress)
    factor = fracture._edge_crack(2.0, 600)

    def stops_at(bulk: float) -> float:
        for depth in np.linspace(0.5, 3, 2501) * layer:
            share = min(1.0, layer / depth)  # the bound of F2 with no stress in the bulk
            running = 1.5 * factor * stress * share * math.sqrt(math.pi * depth * 1e-3)
            if running < (0.0 if depth < layer - 1e-9 else bulk):
                return depth
        return math.inf

    assert stops_at(1.003 * needed) == pytest.approx(layer)
    assert stops_at(0.99 * needed) > 1.01 * layer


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
    assert values[-1] == pytest.approx(0.5586, abs=1e-4)  # by hand, with the exponent 0.6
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


@pytest.mark.parametrize("radius", [4.5, 10.5])
def test_length_that_holds_a_crack_round_a_tube(radius: float) -> None:
    """Statement F13a in units of the wall: the thin tube is solved numerically as a beam that the
    hoop stiffness pushes back, with a unit moment at the crack."""
    poisson, end = 0.3, 12 * math.sqrt(radius)
    bending = 1 / (12 * (1 - poisson**2))  # over the modulus

    def beam(_: np.ndarray, w: np.ndarray) -> np.ndarray:
        return np.vstack([w[1], w[2] / bending, w[3], -w[0] / radius**2])

    def ends(near: np.ndarray, far: np.ndarray) -> np.ndarray:
        return np.array([near[2] - 1, near[3], far[0], far[1]])

    z = np.linspace(0, end, 400)
    found = solve_bvp(beam, ends, z, np.zeros((4, z.size)), tol=1e-8, max_nodes=100000)
    assert found.success
    assert -found.y[1, 0] * bending == pytest.approx(fracture.held_round(radius, poisson), rel=1e-5)


def test_length_that_holds_a_crack_along_a_tube() -> None:
    """Statement F14a: half of a ring as a frame of straight, stiff-in-tension beams, turned by a
    unit moment at the crack. Both ends stay on the plane of symmetry."""
    radius, parts, tension = 10.5, 400, 1e6
    angle = np.linspace(0, math.pi, parts + 1)
    x, y = radius * np.cos(angle), radius * np.sin(angle)
    stiffness = np.zeros((3 * parts + 3, 3 * parts + 3))
    for i in range(parts):
        dx, dy = x[i + 1] - x[i], y[i + 1] - y[i]
        size = math.hypot(dx, dy)
        c, s = dx / size, dy / size
        stretch = np.array([-c, -s, 0, c, s, 0])
        lean = np.array([s, -c, 0, -s, c, 0]) / size  # rotation of the chord
        first, second = lean - np.eye(6)[2], lean - np.eye(6)[5]
        part = tension / size * np.outer(stretch, stretch) + 4 / size * (
            np.outer(first, first) + np.outer(second, second)
        )
        part += 2 / size * (np.outer(first, second) + np.outer(second, first))
        stiffness[3 * i : 3 * i + 6, 3 * i : 3 * i + 6] += part
    held = {1, 3 * parts, 3 * parts + 1, 3 * parts + 2}
    free = [i for i in range(3 * parts + 3) if i not in held]
    moment = np.zeros(3 * parts + 3)
    moment[2] = 1.0
    turned = np.linalg.solve(stiffness[np.ix_(free, free)], moment[free])[free.index(2)]
    assert turned == pytest.approx(fracture.held_along(radius), rel=1e-3)


def _handbook(depth: float) -> tuple[float, float]:
    """The factors for tension and bending of an edge-cracked strip that hold for every depth, from
    the handbook of Tada, Paris and Irwin."""
    a = math.pi * depth / 2
    tail = math.sqrt(math.tan(a) / a) / math.cos(a)
    tension = 0.752 + 2.02 * depth + 0.37 * (1 - math.sin(a)) ** 3
    bending = 0.923 + 0.199 * (1 - math.sin(a)) ** 4
    return tail * tension, tail * bending


def _turned_back(depth: float, held: float) -> tuple[float, float]:
    """The factors for tension and bending when the strip is held straight at `held`. The crack
    turns the wall, and the strip up to `held` turns it back."""

    def turning(x: float) -> float:
        tension, bending = _handbook(x)
        return 6 * math.pi * x * tension * bending

    def giving(x: float) -> float:
        return 36 * math.pi * x * _handbook(x)[1] ** 2

    turn, give = (quad(share, 0, depth)[0] for share in (turning, giving))
    tension, bending = _handbook(depth)
    stiffness = give + 12 * held
    return tension - 6 * turn / stiffness * bending, bending * 12 * held / stiffness


@pytest.mark.parametrize("held", [fracture.held_round(10.5), fracture.held_along(10.5)])
@pytest.mark.parametrize("depth", [0.2, 0.55, 0.7, 0.8])
def test_long_crack_agrees_with_a_line_spring(held: float, depth: float) -> None:
    estimate = _turned_back(depth, held)[0]
    assert fracture.long_crack(depth, held) == pytest.approx(estimate, rel=0.015)


def test_a_wall_that_can_turn_breaks_the_condition_on_the_weight() -> None:
    """The weight then falls towards the tip of a deep crack. The two forms of the handbook differ
    by up to 2.2 % in a factor and by up to 5 % in the ratio, and both say so."""
    for depth in (0.3, 0.4, 0.5, 0.6):
        assert fracture.strip_factors(depth) == pytest.approx(_handbook(depth), rel=0.025)
        for held in (fracture.held_round(10.5), fracture.held_along(10.5), 1e9):
            tension, bending = _turned_back(depth, held)
            other = 2 * (1 + (bending / tension - 1) / (2 * depth))
            found = fracture.falling_stress_when_held(depth, held)
            assert found == pytest.approx(other, rel=0.05)
    assert fracture.falling_stress_when_held(0.3) < 0.95
    assert fracture.falling_stress_when_held(0.5) > 1.03
    assert fracture.falling_stress_when_held(0.6, fracture.held_along(10.5)) > 1.05


def test_longer_cracks_need_a_thinner_wall() -> None:
    """Statement F10: the limit wall is (f(1)·K/(m·proof stress))²/π for each factor, and m rises
    with the length of the crack and with the radius of the tube."""
    modulus, proof = 144e3, 189.0
    k = fracture.toughness_from_j(15.0, modulus)
    curve = fracture.assessment_curve(1.0, modulus, proof)
    peaks = []
    for held in (fracture.held_round(10.5), fracture.held_along(10.5)):
        factor = fracture.long_factor(held)
        peaks.append(fracture.greatest(factor)[0])
        wall = fracture.wall_for_collapse(k, modulus, proof, factor=factor)
        assert wall == pytest.approx(
            (curve * k / (peaks[-1] * proof)) ** 2 / math.pi * 1e3, rel=1e-4
        )
    assert fracture.greatest(fracture.tube_factor)[0] < peaks[0] < peaks[1]
    for held in (fracture.held_round, fracture.held_along):
        thick, thin = (fracture.greatest(fracture.long_factor(held(r)))[0] for r in (4.5, 10.5))
        assert thick < thin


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
    modulus, proof, extra = 144e3, 189.0, fracture.layer_delta(2.73, 0.2)
    for j in (15.0, 30.0, 395.0):
        k = fracture.toughness_from_j(j, modulus)
        bare = fracture.wall_for_collapse(k, modulus, proof)
        layered = fracture.wall_for_collapse(k, modulus, proof, extra)
        assert 2 * extra < bare - layered < 6 * extra
