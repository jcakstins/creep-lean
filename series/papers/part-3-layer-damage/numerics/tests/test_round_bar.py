"""A round bar with a layer, with its radial and hoop stresses: the solver against the proved
statements of Part T and against bars in parallel."""

import numpy as np
import pytest

from part2 import (
    HardnessProfile,
    norton_steady,
)
from part3 import (
    creep_round_bar,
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
    inelastic = np.where(layer, 0.0, plastic)
    coefficients = np.full(len(edges) - 1, BULK_COEFFICIENT)
    history = creep_round_bar(edges, MODULUS, POISSON, N, coefficients, LOAD, 1e-9, inelastic)
    carried = history.axial[-1, 0] - history.axial[0, 0]
    expected = (1.0 - POISSON / 2.0) / (1.0 - POISSON**2) * MODULUS * plastic
    assert carried == pytest.approx(expected, rel=0.01)
    ratio = -(1.0 - 2.0 * POISSON) / (2.0 - POISSON)
    assert history.hoop[-1, 0] == pytest.approx(ratio * carried, rel=0.01)
    assert abs(history.radial[0, 0]) < 0.01 * abs(history.hoop[-1, 0])


def test_the_axis_must_be_the_first_edge():
    with pytest.raises(ValueError, match="axis"):
        creep_round_bar([1.0, 2.0], MODULUS, POISSON, N, [BULK_COEFFICIENT], LOAD, 1.0)
