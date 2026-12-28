"""A pressurised cylinder with a graded wall: the closed-form steady state against the proved
statements of Part C, and the solver against Lamé's elastic solution and the steady state."""

import itertools
import math

import numpy as np
import pytest
from scipy.integrate import quad

from part2 import HardnessProfile
from part3 import spindler_factor
from part4 import (
    PUBLISHED,
    cocks_ashby,
    creep_cylinder,
    diffusion_factors,
    kim,
    manjoine_first,
    manjoine_second,
    outer_layer_rings,
    ring_weights,
    spindler_free_surface,
    steady_cylinder,
    surface_strain,
    wen_tu,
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
    assert uniform.hoop(bulk) == pytest.approx(steady.hoop(bulk))
    # the stress at the surface is higher than the uniform layer's by peak over mean
    surface = OUTER - 1e-9
    assert steady.equivalent(surface) / uniform.equivalent(surface) == pytest.approx(
        ratios[-1] / mean
    )


def test_a_stronger_ring_carries_the_greater_reduced_stress_but_not_always_the_greater() -> None:
    """Statement C5c. The rings are thick and nearly of one strength, so the fall of the stress
    with the radius outweighs the strength."""
    steady = steady_cylinder([1.0, 1.8, 2.0], [1.0, 1.05], N, PRESSURE)
    weaker, stronger = np.linspace(1.0, 1.799, 9), np.linspace(1.801, 2.0, 9)
    assert steady.equivalent(1.0) > steady.equivalent(stronger).max()
    assert steady.equivalent(1.801) > steady.equivalent(1.799)
    reduced = [steady.equivalent(r) * r ** (2.0 / N) for r in (weaker, stronger)]
    assert reduced[1] / reduced[0] == pytest.approx(1.05)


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
    # statement C7a: a layer that hardens towards the surface lowers the triaxiality within it
    inside = np.linspace(OUTER - PROFILE.depth, OUTER, 50)
    assert np.all(with_layer.triaxiality(inside[:-1]) < without.triaxiality(inside[:-1]))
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


def test_a_stiffer_layer_changes_the_transient_and_not_the_steady_state() -> None:
    edges, ratios, _ = outer_layer_rings(INNER, OUTER, PROFILE, 20, 30)
    moduli = MODULUS * np.where(ratios > 1.2, 1.31, 1.0)
    steady = steady_cylinder(edges, BULK_COEFFICIENT ** (-1.0 / N) * ratios, N, PRESSURE, OUTSIDE)
    hours = 0.05 / steady.equivalent_rate(OUTER)
    settings = POISSON, N, BULK_COEFFICIENT * ratios**-N, PRESSURE, OUTSIDE
    same = creep_cylinder(edges, MODULUS, *settings, hours)
    before = creep_cylinder(edges, moduli, *settings, hours)
    after = creep_cylinder(edges, moduli, *settings, hours, loading_modulus=MODULUS)
    # stiffness that forms after loading is free of stress; before loading it attracts stress
    assert after.hoop[:, 0] == pytest.approx(same.hoop[:, 0])
    assert after.displacement[:, 0] == pytest.approx(same.displacement[:, 0])
    assert before.hoop[-1, 0] > 1.2 * same.hoop[-1, 0]
    middle, length = same.middle, np.diff(edges)
    for history in (same, before, after):
        assert history.equivalent[:, -1] == pytest.approx(steady.equivalent(middle), rel=2e-3)
        # the hoop stress carries the pressures at every instant
        carried = length @ history.hoop
        assert carried == pytest.approx(np.full(len(carried), PRESSURE * INNER - OUTSIDE * OUTER))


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


def test_the_strain_of_the_surface_tells_the_creep_strain_of_a_depth() -> None:
    """Statement C2b against the solver: late in a run the hoop strain of the outer surface
    grows with the creep strain of every ring as it says."""
    edges, ratios, _ = outer_layer_rings(INNER, OUTER, PROFILE, 20, 30)
    steady = steady_cylinder(edges, BULK_COEFFICIENT ** (-1.0 / N) * ratios, N, PRESSURE)
    hours = 0.05 / steady.equivalent_rate(OUTER)
    history = creep_cylinder(
        edges, MODULUS, POISSON, N, BULK_COEFFICIENT * ratios**-N, PRESSURE, 0.0, hours
    )
    late = int(np.searchsorted(history.hours, 0.5 * hours))
    moved = history.displacement[-1]
    recorded = (moved[-1] - moved[late]) / OUTER
    grown = history.equivalent_creep_strain[:, -1] - history.equivalent_creep_strain[:, late]
    predicted = [
        surface_strain(OUTER, OUTER - r, strain)
        for r, strain in zip(history.middle, grown, strict=True)
    ]
    assert grown[0] / grown[-1] > 1.4  # the bore has crept further than the surface
    assert predicted == pytest.approx(np.full(len(predicted), recorded), rel=1e-3)


def test_the_published_factors_at_hand_worked_stress_states() -> None:
    """In uniaxial tension the triaxiality is 1/3 and a factor is one, but for Kim's. The values
    at a triaxiality of one are worked by hand for n = 19/2, where k = 9/10."""
    for name, factor in PUBLISHED.items():
        expected = 1.609 * math.exp(-0.5) + 0.162 if name == "Kim et al." else 1.0
        assert factor(1.0 / 3.0, 9.5) == pytest.approx(expected)
    assert manjoine_first(1.0, 9.5) == pytest.approx(1.0 / 3.0)
    assert manjoine_second(1.0, 9.5) == pytest.approx(1.0 / 4.0)
    assert wen_tu(1.0, 9.5) == pytest.approx(0.301194, rel=1e-5)  # exp(-1.2)
    assert cocks_ashby(1.0, 9.5) == pytest.approx(0.636654 / 2.942174, rel=1e-5)
    assert kim(1.0, 9.5) == pytest.approx(0.521018, rel=1e-5)
    # the form of Wen and Tu is that of Cocks and Ashby at a high triaxiality, but for a constant
    ratio = cocks_ashby(6.0, 9.5) / wen_tu(6.0, 9.5)
    assert ratio == pytest.approx(1.0 - math.exp(-1.2), rel=1e-6)
    # cavity growth by diffusion: in uniaxial and in equal biaxial tension
    assert diffusion_factors(1.0, 1.0 / 3.0) == pytest.approx((1.0, 1.0))
    assert diffusion_factors(1.0, 2.0 / 3.0) == pytest.approx((1.0, 2.0))


def test_no_published_factor_is_lower_inside_the_wall_than_at_the_surface() -> None:
    """Statements C4b and C4c, where the triaxiality is positive."""
    edges, ratios, _, _ = graded()
    steady = steady_cylinder(edges, ratios, N, PRESSURE)
    radius = np.linspace(INNER, OUTER, 200)
    triaxiality = steady.triaxiality(radius)
    assert np.all(steady.radial(radius) <= 1e-9)
    assert triaxiality.min() > 0.0
    for factor in PUBLISHED.values():
        inside = np.array([factor(float(t), N) for t in triaxiality])
        assert np.all(inside >= factor(1.0 / math.sqrt(3.0), N) - 1e-12)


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
