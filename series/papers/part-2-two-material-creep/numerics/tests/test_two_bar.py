"""The two-bar solver against the closed forms and the proved statements."""

import itertools
import math

import numpy as np
import pytest

from part1 import CreepLaw, Ductility, Material, simulate_dwell
from part2 import (
    Bar,
    RambergOsgood,
    TwoBar,
    loading_mismatch,
    matching_modulus_ratio,
    norton_steady_stresses,
    proof_stress,
    rate_reduction,
    strain_per_time_constant,
    strength_ratio_needed,
    tensile_ratio_needed,
    thin_layer_clock,
)
from part2 import carburised_316h as steel

N = steel.CREEP_EXPONENT


def carburised(layer_share: float, **layer_options: float) -> TwoBar:
    return TwoBar(
        Bar(steel.bulk(), 1.0 - layer_share), Bar(steel.layer(**layer_options), layer_share)
    )


def coefficients(reduction: float = steel.CREEP_RATE_REDUCTION) -> tuple[float, float]:
    return (steel.BULK_CREEP_COEFFICIENT, steel.BULK_CREEP_COEFFICIENT / reduction)


def test_start_of_dwell_is_the_elastic_split() -> None:
    structure = carburised(0.1)
    bulk_stress, layer_stress = structure.stresses(200.0, (0.0, 0.0))
    mean_modulus = 0.9 * steel.BULK_MODULUS + 0.1 * steel.LAYER_MODULUS
    assert layer_stress == pytest.approx(200.0 * steel.LAYER_MODULUS / mean_modulus)
    assert bulk_stress == pytest.approx(200.0 * steel.BULK_MODULUS / mean_modulus)


@pytest.mark.parametrize("layer_share", [0.025, 0.1, 0.57])
def test_steady_state_matches_closed_form_and_is_approached(layer_share: float) -> None:
    structure = carburised(layer_share)
    shares = (1.0 - layer_share, layer_share)
    closed = norton_steady_stresses(260.0, shares, coefficients(), N)
    assert structure.steady_stresses(260.0) == pytest.approx(closed, rel=1e-10)
    history = structure.simulate(260.0, 1e5)
    assert history.stress[:, -1] == pytest.approx(closed, rel=1e-6)


def test_the_thesis_specimen_creeps_as_slowly_as_measured() -> None:
    """The layer coefficient was fitted to this test with the steady-state formula, so this
    is a check of the formula against the thesis, not an independent prediction."""
    shares = (1.0 - steel.SPECIMEN_LAYER_SHARE, steel.SPECIMEN_LAYER_SHARE)
    bulk_stress, _ = norton_steady_stresses(steel.SPECIMEN_STRESS, shares, coefficients(), N)
    slower_by = (steel.SPECIMEN_STRESS / bulk_stress) ** N
    assert slower_by == pytest.approx(steel.SPECIMEN_RATE_REDUCTION, rel=0.03)


@pytest.mark.parametrize("mismatch", [0.0, -4e-4, 6e-4])
@pytest.mark.parametrize("layer_share", [0.05, 0.57])
def test_creep_strains_differ_by_the_follow_up_strain(layer_share: float, mismatch: float) -> None:
    """Statement R1, at every sampled instant."""
    structure = carburised(layer_share)
    history = structure.simulate(200.0, 3e4, mismatch)
    follow_up_strain = (
        structure.follow_up() / steel.LAYER_MODULUS * (history.stress[1, 0] - history.stress[1])
    )
    assert history.creep_strain[1] - history.creep_strain[0] == pytest.approx(
        follow_up_strain, abs=1e-12
    )


@pytest.mark.parametrize("mismatch", [-6e-4, -2e-4, 0.0, 3e-4])
def test_stress_moves_one_way_and_strain_stays_near_the_steady_line(mismatch: float) -> None:
    """Statements S1 and S2, for starts above and below the steady state."""
    structure = carburised(0.1)
    load, hours = 220.0, 2e4
    history = structure.simulate(load, hours, mismatch)
    steady = norton_steady_stresses(load, (0.9, 0.1), coefficients(), N)
    steady_rate = steel.BULK_CREEP_COEFFICIENT * steady[0] ** N
    line = steady_rate * history.hours
    sheds = 1 if history.stress[1, 0] >= steady[1] else 0  # the bar that starts above
    gains = 1 - sheds
    assert np.all(np.diff(history.stress[sheds]) <= 1e-9)
    assert np.all(np.diff(history.stress[gains]) >= -1e-9)
    assert np.all(history.stress[sheds] >= steady[sheds] - 1e-9)
    modulus = structure.bars[sheds].material.modulus
    allowance = structure.follow_up(sheds) / modulus * (history.stress[sheds, 0] - steady[sheds])
    tolerance = 1e-12
    assert np.all(history.creep_strain[sheds] >= line - tolerance)
    assert np.all(history.creep_strain[sheds] <= line + allowance + tolerance)
    assert np.all(history.creep_strain[gains] <= line + tolerance)
    assert np.all(history.creep_strain[gains] >= line - allowance - tolerance)


@pytest.mark.parametrize("mismatch", [-6e-4, -2e-4, 0.0, 3e-4])
def test_faster_partner_in_tension_raises_the_stress(mismatch: float) -> None:
    """Statements S5 and S5a: bar 1 starts in tension under a tensile load and stays in tension,
    and a bar 1 that creeps faster leaves more stress in bar 2 at every instant."""
    load, stresses = 220.0, []
    for factor in (1.0, 3.0, 100.0):
        structure = TwoBar(Bar(steel.bulk(creep_factor=factor), 0.9), Bar(steel.layer(), 0.1))
        history = structure.simulate(load, 2e4, mismatch)
        assert np.all(history.stress[0] > 0.0)
        stresses.append(history.stress[1])
    assert all(np.all(later >= earlier - 1e-9) for earlier, later in itertools.pairwise(stresses))
    assert stresses[-1][-1] > stresses[0][-1] + 1.0  # and not by a rounding error


@pytest.mark.parametrize("mismatch", [0.0, 3e-4])
def test_single_point_equation_is_a_lower_bound_for_the_bar_that_gains(mismatch: float) -> None:
    """Statements S8 and S9: the layer starts below its steady-state stress."""
    structure = carburised(0.1)
    load, hours = 220.0, 5e3
    history = structure.simulate(load, hours, mismatch)
    steady = norton_steady_stresses(load, (0.9, 0.1), coefficients(), N)[1]
    assert history.stress[1, 0] < steady
    stress, creep, damage = structure.single_point(1, history.stress[1, 0], steady, hours)
    assert np.all(stress <= history.stress[1] + 1e-9)
    assert np.all(history.stress[1] <= steady + 1e-9)
    assert np.max(history.stress[1] - stress) > 0.1  # and not by a rounding error
    steady_rate = steel.layer().creep.rate(steady, 0.0)
    assert creep[-1] <= history.creep_strain[1, -1] <= steady_rate * hours
    steady_damage = structure.second.damage_rate(steady) * hours
    assert damage[-1] <= history.damage[1, -1] <= steady_damage


def test_single_point_agrees_with_the_solver_of_part_1() -> None:
    structure = carburised(0.1)
    stress, creep, damage = structure.single_point(1, 420.0, 300.0, 5e3)
    single = simulate_dwell(
        steel.layer(),
        start_stress=420.0,
        hours=5e3,
        follow_up=structure.follow_up(),
        primary_stress=300.0,
    )
    assert stress == pytest.approx(single.stress, rel=1e-8)
    assert creep == pytest.approx(single.creep_strain, rel=1e-7, abs=1e-14)
    assert damage[-1] == pytest.approx(single.total_damage, rel=1e-7)


def test_single_point_equation_with_primary_load_is_an_upper_bound() -> None:
    """Statement S3: the layer, over-stressed at the start, against the single-point dwell
    whose primary-load stress is the layer's steady-state stress."""
    structure = carburised(0.1)
    load, hours, mismatch = 220.0, 5e3, -6e-4
    history = structure.simulate(load, hours, mismatch)
    steady_layer = norton_steady_stresses(load, (0.9, 0.1), coefficients(), N)[1]
    assert history.stress[1, 0] > steady_layer
    single = simulate_dwell(
        steel.layer(),
        start_stress=history.stress[1, 0],
        hours=hours,
        follow_up=structure.follow_up(),
        primary_stress=steady_layer,
    )
    assert np.all(history.stress[1] <= single.stress + 1e-9)
    assert np.max(single.stress - history.stress[1]) > 1.0  # and not by a rounding error
    assert history.damage[1, -1] <= single.total_damage


def test_matching_moduli_leave_nothing_to_redistribute() -> None:
    """Statement N3: at E2/E1 = (A1/A2)^(1/n) the elastic stresses are the steady ones."""
    ratio = matching_modulus_ratio(coefficients(), N)
    assert ratio == pytest.approx(22.0 ** (1.0 / 10.18))
    steady = norton_steady_stresses(200.0, (0.9, 0.1), coefficients(), N)
    for factor, compare in ((1.0, None), (1.05, np.greater), (0.95, np.less)):
        structure = carburised(0.1, modulus=steel.BULK_MODULUS * ratio * factor)
        start = structure.stresses(200.0, (0.0, 0.0))
        if compare is None:
            assert start == pytest.approx(steady, rel=1e-12)
        else:
            assert compare(start[1], steady[1])


def test_time_constant_of_the_approach() -> None:
    """Near the steady state the gap closes exponentially, and the steady creep strain per
    time constant is the closed form that contains no creep coefficient."""
    shares, load = (0.9, 0.1), 220.0
    structure = carburised(0.1)
    steady = norton_steady_stresses(load, shares, coefficients(), N)
    steady_rate = steel.BULK_CREEP_COEFFICIENT * steady[0] ** N
    strain = strain_per_time_constant(
        load, shares, (steel.BULK_MODULUS, steel.LAYER_MODULUS), coefficients(), N
    )
    time_constant = strain / steady_rate
    history = structure.simulate(load, 30.0 * time_constant)
    gap = steady[1] - history.stress[1]
    late = (history.hours > 8.0 * time_constant) & (history.hours < 12.0 * time_constant)
    slope = np.polyfit(history.hours[late], np.log(gap[late]), 1)[0]
    assert -1.0 / slope == pytest.approx(time_constant, rel=2e-3)


def test_thin_layer_follows_the_closed_form_clock() -> None:
    share = 1e-6
    structure = carburised(share)
    load = 200.0
    steady = norton_steady_stresses(load, (1.0 - share, share), coefficients(), N)
    steady_rate = steel.BULK_CREEP_COEFFICIENT * steady[0] ** N
    history = structure.simulate(load, 5.0 * steady[1] / (steel.LAYER_MODULUS * steady_rate))
    ratio = history.stress[1] / steady[1]
    keep = ratio < 0.999
    clock = steel.LAYER_MODULUS * steady_rate * history.hours[keep] / steady[1]
    closed = np.array([thin_layer_clock(y, N) for y in ratio[keep]])
    assert closed - thin_layer_clock(ratio[0], N) == pytest.approx(clock, abs=2e-6)


def test_displacement_control_is_a_single_point_dwell() -> None:
    """Statements N4 and N5: no load, stresses from a mismatch strain alone."""
    rate_exponent, stress_exponent = 0.28, 0.0
    ductility = Ductility(coefficient=0.5, rate_exponent=rate_exponent)
    a_1, a_2 = coefficients()
    first = Material(steel.BULK_MODULUS, CreepLaw.norton(a_1, N), ductility)
    second = Material(steel.LAYER_MODULUS, CreepLaw.norton(a_2, N), ductility)
    shares = (0.7, 0.3)
    structure = TwoBar(Bar(first, shares[0]), Bar(second, shares[1]))
    hours, mismatch = 1e4, -1.5e-3
    history = structure.simulate(0.0, hours, mismatch)
    start = history.stress[1, 0]
    assert start > 0.0 > history.stress[0, 0]
    effective = a_2 + a_1 * (shares[1] / shares[0]) ** N
    single = simulate_dwell(
        Material(steel.LAYER_MODULUS, CreepLaw.norton(effective, N), ductility),
        start_stress=start,
        hours=hours,
        follow_up=structure.follow_up(),
    )
    assert history.stress[1] == pytest.approx(single.stress, rel=1e-7)
    factor = (a_2 / effective) ** (1.0 - rate_exponent)
    assert history.damage[1, -1] == pytest.approx(factor * single.total_damage, rel=1e-6)
    assert stress_exponent == 0.0


def test_faster_partner_lowers_layer_damage_under_displacement_control() -> None:
    """Statements N9 and S5b: with no load the partner is in compression, and one that creeps
    faster leaves less stress in the layer and less damage."""
    ductility = Ductility(coefficient=0.5, rate_exponent=0.28)
    a_1, a_2 = coefficients()
    damages, stresses = [], []
    for partner_factor in (0.0, 1.0, 30.0, 1e3):
        creep = CreepLaw.norton(a_1 * partner_factor, N) if partner_factor else CreepLaw(())
        first = Material(steel.BULK_MODULUS, creep, ductility)
        second = Material(steel.LAYER_MODULUS, CreepLaw.norton(a_2, N), ductility)
        structure = TwoBar(Bar(first, 0.5), Bar(second, 0.5))
        history = structure.simulate(0.0, 1e4, -1.5e-3)
        assert np.all(history.stress[0] < 0.0)
        damages.append(history.damage[1, -1])
        stresses.append(history.stress[1])
    assert all(later < earlier for earlier, later in itertools.pairwise(damages))
    assert all(np.all(later <= earlier) for earlier, later in itertools.pairwise(stresses))


def test_plastic_loading_overstresses_the_layer() -> None:
    """Loading along the two tensile curves leaves the layer carrying more than the elastic
    split, and the bars in equilibrium."""
    shares, load = (0.9, 0.1), 260.0
    mismatch = loading_mismatch(load, shares, (steel.BULK_TENSILE, steel.LAYER_TENSILE))
    structure = carburised(0.1)
    plastic = structure.stresses(load, (0.0, 0.0), mismatch)
    elastic = structure.stresses(load, (0.0, 0.0))
    assert plastic[1] > elastic[1]
    assert shares[0] * plastic[0] + shares[1] * plastic[1] == pytest.approx(load)
    strain_bulk = plastic[0] / steel.BULK_MODULUS + steel.BULK_TENSILE.plastic_strain(plastic[0])
    strain_layer = plastic[1] / steel.LAYER_MODULUS + steel.LAYER_TENSILE.plastic_strain(plastic[1])
    assert strain_bulk == pytest.approx(strain_layer, rel=1e-9)
    assert math.isfinite(mismatch)


@pytest.mark.parametrize("mismatch", [-6e-4, -2e-4])
def test_the_allowance_bounds_the_time_to_a_creep_strain(mismatch: float) -> None:
    """Statements S2a and S2b, for a layer that starts above its steady-state stress."""
    shares, load = (0.9, 0.1), 220.0
    structure = carburised(0.1)
    steady = norton_steady_stresses(load, shares, coefficients(), N)
    rate = steel.BULK_CREEP_COEFFICIENT * steady[0] ** N
    start = structure.stresses(load, (0.0, 0.0), mismatch)[1]
    follow_up = 1 + 0.1 * steel.LAYER_MODULUS / (0.9 * steel.BULK_MODULUS)
    allowance = follow_up * (start - steady[1]) / steel.LAYER_MODULUS
    assert allowance > 0
    history = structure.simulate(load, 1e4, mismatch)
    line = rate * history.hours
    assert np.all(np.abs(history.creep_strain - line) <= allowance * (1 + 1e-6))
    late = history.creep_strain[1] > allowance
    strain = history.creep_strain[1][late]
    ratio = history.hours[late] / (strain / rate)
    assert np.all(ratio >= 1 - allowance / strain - 1e-6)
    assert np.all(ratio <= 1 + 1e-6)


@pytest.mark.parametrize("mismatch", [0.0, 3e-4])
def test_a_layer_that_gains_stress_takes_longer(mismatch: float) -> None:
    """Statement S2c, for a layer that starts below its steady-state stress."""
    shares, load = (0.9, 0.1), 220.0
    structure = carburised(0.1)
    steady = norton_steady_stresses(load, shares, coefficients(), N)
    rate = steel.BULK_CREEP_COEFFICIENT * steady[0] ** N
    history = structure.simulate(load, 1e4, mismatch)
    allowance = structure.follow_up() * (steady[1] - history.stress[1, 0]) / steel.LAYER_MODULUS
    assert allowance > 0
    strain = history.creep_strain[1, 1:]
    ratio = history.hours[1:] / (strain / rate)
    assert np.all(ratio >= 1 - 1e-6)
    assert np.all(ratio <= (1 + allowance / strain) * (1 + 1e-6))


def test_time_constant_of_a_thin_layer() -> None:
    """Statement N8b: steady creep accumulates one n-th of the layer's elastic strain."""
    share, load = 1e-7, 220.0
    steady = norton_steady_stresses(load, (1.0 - share, share), coefficients(), N)
    strain = strain_per_time_constant(
        load, (1.0 - share, share), (steel.BULK_MODULUS, steel.LAYER_MODULUS), coefficients(), N
    )
    assert strain == pytest.approx(steady[1] / steel.LAYER_MODULUS / N, rel=1e-5)


def test_a_layer_lowers_the_rate_by_the_mean_strength() -> None:
    """Statements N6 and L1."""
    shares, load = (0.8, 0.2), 150.0
    a_1, a_2 = coefficients()
    steady = norton_steady_stresses(load, shares, (a_1, a_2), N)
    ratio = (a_1 / a_2) ** (1 / N)
    assert steady[1] == pytest.approx(ratio * steady[0])
    reduction = (shares[0] + shares[1] * ratio) ** N
    assert a_1 * load**N / (a_1 * steady[0] ** N) == pytest.approx(reduction)


def test_the_strength_ratio_inverts_the_reduction() -> None:
    """Statement L1a, against the section rule of statement M4 and a hand-worked case: a layer of
    a tenth of the section that halves the rate at n = 1 is eleven times as strong."""
    assert strength_ratio_needed(0.1, 2.0, 1.0) == pytest.approx(11.0)
    ratio = strength_ratio_needed(0.077, 5.0, 9.8)
    assert rate_reduction(np.array([0.923, 0.077]), np.array([1.0, ratio]), 9.8) == pytest.approx(
        5.0
    )


def test_the_tensile_ratio_is_read_from_the_proof_stress_of_the_specimen() -> None:
    """The specimen's curve is computed from the curves of its two bars. The bulk hardens little,
    so its stress at the specimen's proof stress is its own proof stress."""
    share, modulus = 0.1, 150e3
    bulk = RambergOsgood(modulus, 200.0, 100.0)
    layer = RambergOsgood(modulus, 1000.0, 8.0)
    specimen = proof_stress((1.0 - share, share), (bulk, layer))
    strain = 0.002 + specimen / modulus
    ratio = layer.stress(strain) / bulk.stress(strain)
    assert ratio > 1.5
    metal = proof_stress((1.0,), (bulk,))
    assert tensile_ratio_needed(share, specimen, metal) == pytest.approx(ratio, rel=5e-3)
