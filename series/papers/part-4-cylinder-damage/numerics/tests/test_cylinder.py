"""A pressurised cylinder with a graded wall: the closed-form steady state against the proved
statements of Part C, and the solver against Lamé's elastic solution and the steady state."""

import itertools

import numpy as np
import pytest
from scipy.integrate import quad

from part2 import HardnessProfile
from part3 import spindler_factor
from part4 import (
    creep_cylinder,
    outer_layer_rings,
    ring_weights,
    spindler_free_surface,
    steady_cylinder,
)

N = 9.8
INNER, OUTER = 10.0, 12.0
PRESSURE, OUTSIDE = 30.0, 4.0
PROFILE = HardnessProfile(peak_ratio=2.3, depth=0.14, shape="erfc")
MODULUS, POISSON = 146e3, 0.3
BULK_COEFFICIENT = 1e-30


def graded(layer_rings: int = 200, bulk_rings: int = 50):
    edges, ratios, layer = outer_layer_rings(INNER, OUTER, PROFILE, layer_rings, bulk_rings)
    return edges, ratios, layer, steady_cylinder(edges, ratios, N, PRESSURE, OUTSIDE)


def test_the_radial_stress_meets_the_pressures_and_the_ends_are_closed() -> None:
    edges, _, _, steady = graded(40, 10)
    assert steady.radial(INNER) == pytest.approx(-PRESSURE)
    assert steady.radial(OUTER) == pytest.approx(-OUTSIDE)
    # statement C1: the axial force over pi is that of the pressures on the end caps
    force = sum(
        quad(lambda r: 2.0 * r * steady.axial(r), a, b)[0] for a, b in itertools.pairwise(edges)
    )
    assert force == pytest.approx(PRESSURE * INNER**2 - OUTSIDE * OUTER**2, rel=1e-6)


def test_the_ring_shares_are_the_integrals_of_the_reduced_radius() -> None:
    edges, _, _, _ = graded(20, 5)
    for (a, b), weight in zip(itertools.pairwise(edges), ring_weights(edges, N), strict=True):
        assert weight == pytest.approx(quad(lambda r: r ** (-1.0 - 2.0 / N), a, b)[0])
    thin = np.array([100.0, 100.01, 100.03])
    assert ring_weights(thin, N) * 100.0 ** (1.0 + 2.0 / N) == pytest.approx(
        np.diff(thin), rel=1e-3
    )


def test_a_power_law_grading_gives_the_earlier_closed_form() -> None:
    power = 3.0  # A = A_0 (r / a)^power, so the strength goes as r^(-power / N)
    edges = np.linspace(INNER, OUTER, 4001)
    middle = 0.5 * (edges[:-1] + edges[1:])
    steady = steady_cylinder(edges, (middle / INNER) ** (-power / N), N, PRESSURE, OUTSIDE)
    k = (power + 2.0) / N
    radius = np.linspace(INNER, OUTER, 9)[1:-1]
    earlier = (
        0.5
        * np.sqrt(3.0)
        * (PRESSURE - OUTSIDE)
        * k
        * (INNER / radius) ** k
        / (1.0 - (INNER / OUTER) ** k)
    )
    assert steady.equivalent(radius) == pytest.approx(earlier, rel=1e-4)


def test_the_uniform_layer_with_the_weighted_mean_strength_is_equivalent() -> None:
    edges, ratios, layer, steady = graded()
    weights = ring_weights(edges, N)
    mean = float(weights[layer] @ ratios[layer] / weights[layer].sum())
    uniform = steady_cylinder(edges, np.where(layer, mean, ratios), N, PRESSURE, OUTSIDE)
    assert uniform.reference == pytest.approx(steady.reference)
    bulk = np.linspace(INNER, edges[:-1][~layer][-1], 7)
    assert uniform.equivalent(bulk) == pytest.approx(steady.equivalent(bulk))
    assert uniform.radial(bulk) == pytest.approx(steady.radial(bulk))
    # the stress at the surface is higher than the uniform layer's by peak over mean
    surface = OUTER - 1e-9
    assert steady.equivalent(surface) / uniform.equivalent(surface) == pytest.approx(
        ratios[-1] / mean
    )


def test_the_creep_rate_goes_as_the_inverse_square_of_the_radius() -> None:
    _, _, _, steady = graded()
    radius = np.linspace(INNER, OUTER, 5)
    assert steady.equivalent_rate(radius) * radius**2 == pytest.approx(steady.rate_constant)
    assert steady.outer_hoop_rate() == pytest.approx(
        0.5 * np.sqrt(3.0) * steady.equivalent_rate(OUTER)
    )


def test_a_free_surface_has_one_triaxiality_and_the_lowest_ductility_factor() -> None:
    edges, ratios, _, _ = graded()
    with_layer = steady_cylinder(edges, ratios, N, PRESSURE)
    without = steady_cylinder(edges, np.ones_like(ratios), N, PRESSURE)
    for steady in (with_layer, without):
        assert steady.triaxiality(OUTER) == pytest.approx(1.0 / np.sqrt(3.0))
        assert steady.principal_ratio(OUTER) == pytest.approx(2.0 / np.sqrt(3.0))
    for p, q in ((2.38, 1.04), (0.15, 1.25), (0.0, 1.0)):
        radius = np.linspace(INNER, OUTER, 400)
        factor = spindler_factor(
            with_layer.principal_ratio(radius), with_layer.triaxiality(radius), p, q
        )
        assert factor[-1] == pytest.approx(spindler_free_surface(p, q))
        assert np.all(factor >= spindler_free_surface(p, q) - 1e-12)
    # statement C7: a layer that hardens towards the surface lowers the triaxiality within it
    inside = np.linspace(OUTER - PROFILE.depth, OUTER, 50)
    assert np.all(with_layer.triaxiality(inside) <= without.triaxiality(inside) + 1e-12)
    uniform_ring = -N / np.sqrt(3.0) * (1.0 - (inside / OUTER) ** (2.0 / N))
    assert without.triaxiality(inside) - 1.0 / np.sqrt(3.0) == pytest.approx(uniform_ring)


def test_the_solver_starts_at_lame_and_ends_in_the_steady_state() -> None:
    edges, ratios, _ = outer_layer_rings(INNER, OUTER, PROFILE, 20, 30)
    steady = steady_cylinder(edges, BULK_COEFFICIENT ** (-1.0 / N) * ratios, N, PRESSURE, OUTSIDE)
    hours = 0.05 / steady.equivalent_rate(OUTER)
    history = creep_cylinder(
        edges, MODULUS, POISSON, N, BULK_COEFFICIENT * ratios**-N, PRESSURE, OUTSIDE, hours
    )
    r, span = history.middle, OUTER**2 - INNER**2
    drop = (PRESSURE - OUTSIDE) * INNER**2 * OUTER**2 / (span * r**2)
    level = (PRESSURE * INNER**2 - OUTSIDE * OUTER**2) / span
    assert history.radial[:, 0] == pytest.approx(level - drop, abs=2e-3)
    assert history.hoop[:, 0] == pytest.approx(level + drop, abs=2e-3)
    assert history.axial[:, 0] == pytest.approx(level, abs=1e-6)
    assert history.equivalent[:, -1] == pytest.approx(steady.equivalent(r), rel=2e-3)
    assert history.radial[:, -1] == pytest.approx(steady.radial(r), abs=0.05)
    # statement C2 in the steady state: the diameter records the creep rate at every depth
    moved = history.displacement[-1]
    surface_rate = (moved[-1] - moved[-2]) / (history.hours[-1] - history.hours[-2]) / OUTER
    assert surface_rate == pytest.approx(steady.outer_hoop_rate(), rel=1e-3)


def test_the_steady_state_meets_the_full_equations() -> None:
    """Statements C5a, C5b and C2a: equilibrium and the flow rule, checked by differences."""
    edges, ratios, _ = outer_layer_rings(INNER, OUTER, PROFILE, 40, 10)
    steady = steady_cylinder(edges, ratios, N, PRESSURE)
    radius = 0.5 * (edges[:-1] + edges[1:])
    step = 1e-4 * np.diff(edges).min()
    slope = (steady.radial(radius + step) - steady.radial(radius - step)) / (2.0 * step)
    radial, hoop, axial = steady.radial(radius), steady.hoop(radius), steady.axial(radius)
    assert radius * slope == pytest.approx(hoop - radial, rel=1e-5)
    mises = np.sqrt(((radial - hoop) ** 2 + (hoop - axial) ** 2 + (axial - radial) ** 2) / 2.0)
    assert mises == pytest.approx(steady.equivalent(radius))
    mean = (radial + hoop + axial) / 3.0
    factor = 1.5 * (mises / ratios) ** N / mises
    assert factor * (axial - mean) == pytest.approx(0.0, abs=1e-9 * float(factor.max()))
    hoop_rate = factor * (hoop - mean)
    assert hoop_rate == pytest.approx((OUTER / radius) ** 2 * steady.outer_hoop_rate())
    assert factor * (radial - mean) == pytest.approx(-hoop_rate)


def test_the_time_to_surface_damage_with_and_without_a_layer() -> None:
    """Statement C8, from the damage rates themselves."""
    edges, ratios, _ = outer_layer_rings(INNER, OUTER, PROFILE, 40, 10)
    ductility, times = 0.02, []
    for strengths, uniaxial in ((ratios, ductility), (np.ones_like(ratios), 25.0 * ductility)):
        steady = steady_cylinder(edges, strengths, N, PRESSURE)
        factor = spindler_factor(
            steady.principal_ratio(OUTER), steady.triaxiality(OUTER), 2.38, 1.04
        )
        times.append(uniaxial * factor / steady.equivalent_rate(OUTER))
    shares = ring_weights(edges, N)
    expected = (float(shares @ ratios) / shares.sum()) ** N / 25.0
    assert times[0] / times[1] == pytest.approx(expected)
