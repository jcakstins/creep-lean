"""A round bar with a layer, with its radial and hoop stresses: the solver against the proved
statements of Part T and against bars in parallel."""

import numpy as np
import pytest

from part2 import (
    HardnessProfile,
    RambergOsgood,
    load_together,
    norton_steady,
)
from part3 import (
    creep_round_bar,
    load_round_bar,
    round_bar_rings,
)

N = 9.8
RADIUS, LOAD = 3.5, 240.0
MODULUS, POISSON = 146e3, 0.3
BULK_COEFFICIENT = 1e-27
PROFILE = HardnessProfile(peak_ratio=2.3, depth=0.14, shape="erfc")


def bar(layer_rings: int = 30, core_rings: int = 15):
    edges, ratios = round_bar_rings(RADIUS, PROFILE, layer_rings, core_rings)
    coefficients = BULK_COEFFICIENT * ratios**-N
    shares = np.diff(edges**2) / RADIUS**2
    steady = norton_steady(LOAD, shares, coefficients, N)
    return edges, coefficients, steady, float(coefficients[0] * steady[0] ** N)


def test_rings_cover_the_bar_and_follow_the_profile():
    edges, ratios = round_bar_rings(RADIUS, PROFILE, 30, 15)
    assert edges[0] == 0.0 and edges[-1] == RADIUS and np.all(np.diff(edges) > 0)
    assert np.all(ratios[:15] == 1.0) and np.all(np.diff(ratios[15:]) > 0)
    assert ratios[-1] == pytest.approx(PROFILE.ratio(0.5 * (edges[-1] - edges[-2])))


def test_a_bar_of_one_material_stays_uniaxial():
    edges = np.linspace(0.0, RADIUS, 12)
    rate = BULK_COEFFICIENT * LOAD**N
    history = creep_round_bar(edges, MODULUS, POISSON, N, np.full(11, BULK_COEFFICIENT), LOAD, 50.0)
    assert np.allclose(history.axial, LOAD, rtol=1e-9)
    assert np.abs(history.radial).max() < 1e-7 and np.abs(history.hoop).max() < 1e-7
    assert np.allclose(history.axial_creep_strain[:, -1], rate * 50.0, rtol=1e-6)
    assert np.allclose(history.triaxiality, 1.0 / 3.0)


def test_the_steady_state_is_uniaxial_and_that_of_bars_in_parallel():
    # statement T2, and M4 for the axial stresses
    edges, coefficients, steady, rate = bar()
    history = creep_round_bar(edges, MODULUS, POISSON, N, coefficients, LOAD, 0.2 / rate)
    assert np.abs(history.hoop[:, -1]).max() < 1e-3 * LOAD
    assert np.abs(history.radial[:, -1]).max() < 1e-3 * LOAD
    assert np.allclose(history.axial[:, -1], steady, rtol=2e-3)
    # on the way there the layer is in hoop compression and the core in slight tension
    assert history.hoop[-1].min() < -0.1 * LOAD and history.radial[0].max() > 0.0


def test_no_sideways_stress_when_elastic_strain_keeps_its_volume():
    # with Poisson's ratio near one half nothing sets the slices against each other
    edges, coefficients, _, rate = bar()
    history = creep_round_bar(edges, MODULUS, 0.4999, N, coefficients, LOAD, 0.01 / rate)
    assert np.abs(history.hoop).max() < 2e-3 * LOAD


def test_hoop_stress_of_a_thin_layer_after_plastic_loading():
    # statement T4: a thin uniform layer that stayed elastic on a core that yielded
    depth, plastic = 0.01, 1e-3
    edges = np.concatenate((np.linspace(0.0, RADIUS - depth, 30), [RADIUS - depth / 2, RADIUS]))
    layer = np.arange(len(edges) - 1) >= 29
    sideways = -0.5 * np.outer(np.where(layer, 0.0, plastic), [1.0, 1.0])
    coefficients = np.full(len(edges) - 1, BULK_COEFFICIENT)
    history = creep_round_bar(edges, MODULUS, POISSON, N, coefficients, LOAD, 1e-9, sideways)
    carried = history.axial[-1, 0] - history.axial[0, 0]
    expected = (1.0 - POISSON / 2.0) / (1.0 - POISSON**2) * MODULUS * plastic
    assert carried == pytest.approx(expected, rel=0.01)
    ratio = -(1.0 - 2.0 * POISSON) / (2.0 - POISSON)
    assert history.hoop[-1, 0] == pytest.approx(ratio * carried, rel=0.01)
    assert abs(history.radial[0, 0]) < 0.01 * abs(history.hoop[-1, 0])


TENSILE_STRENGTH, HARDENING = 374.3, 8.7873


def loaded(edges, strengths, load, poisson=POISSON):
    """The plastic strain from loading, and the axial, hoop and radial stress it leaves."""
    plastic = load_round_bar(edges, MODULUS, poisson, strengths, HARDENING, load)
    no_creep = np.full(len(edges) - 1, BULK_COEFFICIENT)
    start = creep_round_bar(edges, MODULUS, poisson, N, no_creep, load, 1e-12, plastic)
    return plastic, start.axial[:, 0], start.hoop[:, 0], start.radial[:, 0]


def test_loading_a_bar_of_one_material_follows_its_tensile_curve():
    plastic, axial, hoop, _ = loaded(np.linspace(0.0, RADIUS, 12), np.full(11, 374.3), LOAD)
    assert np.allclose(plastic, -0.5 * (LOAD / TENSILE_STRENGTH) ** HARDENING, rtol=1e-9)
    assert np.allclose(axial, LOAD, rtol=1e-9) and np.abs(hoop).max() < 1e-7


def test_loading_is_that_of_bars_in_parallel_when_elastic_strain_keeps_its_volume():
    edges, ratios = round_bar_rings(RADIUS, PROFILE, 30, 15)
    plastic, axial, hoop, _ = loaded(edges, TENSILE_STRENGTH * ratios, LOAD, poisson=0.4999)
    curves = [RambergOsgood(MODULUS, TENSILE_STRENGTH * ratio, HARDENING) for ratio in ratios]
    _, stress, strain = load_together(LOAD, np.diff(edges**2) / RADIUS**2, curves)
    assert np.allclose(axial, stress, rtol=1e-3)
    assert np.allclose(-plastic.sum(axis=1), strain, rtol=5e-3)
    assert np.abs(hoop).max() < 1e-3 * LOAD


def test_a_layer_that_stays_elastic_has_the_hoop_stress_of_statement_t4_after_loading():
    depth = 0.01
    edges = np.concatenate((np.linspace(0.0, RADIUS - depth, 30), [RADIUS - depth / 2, RADIUS]))
    strengths = np.where(np.arange(len(edges) - 1) >= 29, 1e2, 1.0) * TENSILE_STRENGTH
    plastic, axial, hoop, _ = loaded(edges, strengths, 180.0)
    assert np.abs(plastic[-1]).max() < 1e-12 and plastic[0, 0] < -5e-4
    ratio = -(1.0 - 2.0 * POISSON) / (2.0 - POISSON)
    assert hoop[-1] == pytest.approx(ratio * (axial[-1] - axial[0]), rel=0.01)


def test_plastic_flow_of_all_rings_leaves_little_sideways_stress():
    # as in statement T5: rings that flow at one axial rate have no radial or hoop stress
    edges, ratios = round_bar_rings(RADIUS, PROFILE, 30, 15)
    plastic, axial, hoop, radial = loaded(edges, TENSILE_STRENGTH * ratios, 300.0)
    assert -plastic.sum(axis=1).min() > 0.05
    assert np.abs(hoop).max() < 0.01 * axial.max() and np.abs(radial).max() < 0.01 * axial.max()
    assert np.allclose(axial / axial[0], ratios, rtol=0.02)


def test_a_stiffer_layer_carries_more_when_loaded_and_forms_free_of_stress_after():
    # Poisson's ratio is the same, so elastic loading leaves uniaxial stress in proportion to
    # the moduli; stiffness that forms after loading changes no stress and no shape
    edges, coefficients, steady, rate = bar()
    moduli = MODULUS * np.where(np.arange(len(edges) - 1) >= 15, 1.31, 1.0)
    before = creep_round_bar(edges, moduli, POISSON, N, coefficients, LOAD, 0.2 / rate)
    shares = np.diff(edges**2) / RADIUS**2
    assert np.allclose(before.axial[:, 0], LOAD * moduli / (shares @ moduli), rtol=1e-9)
    assert np.abs(before.hoop[:, 0]).max() < 1e-7 and np.abs(before.radial[:, 0]).max() < 1e-7
    after = creep_round_bar(
        edges, moduli, POISSON, N, coefficients, LOAD, 0.2 / rate, loading_modulus=MODULUS
    )
    assert np.allclose(after.axial[:, 0], LOAD, rtol=1e-9)
    assert after.axial_strain[0] == pytest.approx(LOAD / MODULUS)
    for history in (before, after):
        assert np.allclose(history.axial[:, -1], steady, rtol=2e-3)
        assert np.allclose(shares @ history.axial, LOAD, rtol=1e-6)
    # what follows is the response of the stiffer bar: the elastic strain that each ring gains
    # in the axial direction is that of its change of stress at its own modulus
    change = [part[:, -1] - part[:, 0] for part in (after.axial, after.hoop, after.radial)]
    elastic = (change[0] - POISSON * (change[1] + change[2])) / moduli
    gained = after.axial_strain[-1] - after.axial_strain[0]
    assert np.allclose(elastic + after.axial_creep_strain[:, -1], gained, rtol=1e-6)


def test_the_axis_must_be_the_first_edge():
    with pytest.raises(ValueError, match="axis"):
        creep_round_bar([1.0, 2.0], MODULUS, POISSON, N, [BULK_COEFFICIENT], LOAD, 1.0)
