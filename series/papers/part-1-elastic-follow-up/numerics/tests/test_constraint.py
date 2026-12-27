"""Dwell damage with a held mean stress, against the dwell solver, which integrates the dwell
in time and knows nothing of the closed forms (statements H1 to H4 in
`lean/Part1/Constraint.lean`).
"""

import math
from itertools import pairwise

import pytest
from scipy.special import expi

from part1 import (
    ConstrainedDuctility,
    CreepLaw,
    Ductility,
    Material,
    constrained_master_curve,
    constrained_reference_damage,
    constraint_ratio,
    critical_constraint,
    master_curve,
    monotone_constraint,
    simulate_dwell,
    triaxiality_sensitivity,
    turning_points,
    type_316h,
    worst_relaxation_ratio,
)

MODULUS = 180e3
CONDITIONS = dict(start_stress=250.0, hours=2000.0, follow_up=3.0)
RATE_ONLY = (8.2, Ductility(0.5, rate_exponent=0.28))
STRESS_MODIFIED = (6.1, Ductility(0.5, rate_exponent=0.8366, stress_exponent=4.334))


def creep_coefficient_for(relaxation_ratio, exponent):
    """The Norton coefficient that relaxes the stress to `relaxation_ratio` of its start
    value by the end of the dwell (from the closed-form relaxation, statement A4)."""
    n, stress = exponent, CONDITIONS["start_stress"]
    strain = CONDITIONS["follow_up"] * stress / MODULUS
    return strain * stress**-n * (relaxation_ratio ** (1 - n) - 1) / ((n - 1) * CONDITIONS["hours"])


def solver_damage(coefficient, exponent, ductility, constraint):
    held = ConstrainedDuctility(ductility, constraint * CONDITIONS["start_stress"])
    material = Material(MODULUS, CreepLaw.norton(coefficient, exponent), held)
    return simulate_dwell(material, **CONDITIONS)


@pytest.mark.parametrize(("exponent", "ductility"), [RATE_ONLY, STRESS_MODIFIED])
@pytest.mark.parametrize("constraint", [0.0, 0.2, 1.31, 2.6])
@pytest.mark.parametrize("ratio", [0.9, 0.6, 0.4])
def test_solver_damage_lies_on_the_constrained_master_curve(exponent, ductility, constraint, ratio):
    history = solver_damage(creep_coefficient_for(ratio, exponent), exponent, ductility, constraint)
    assert history.end_stress / CONDITIONS["start_stress"] == pytest.approx(ratio, rel=1e-7)
    reference = constrained_reference_damage(
        MODULUS, ductility, constraint=constraint, **CONDITIONS
    )
    predicted = reference * constrained_master_curve(ratio, exponent, ductility, constraint)
    assert history.total_damage == pytest.approx(predicted, rel=1e-6)


@pytest.mark.parametrize("ratio", [0.95, 0.5, 0.1])
def test_constrained_master_curve_where_its_integral_has_a_closed_form(ratio):
    # With q = 1 + m1 - n n1 the integral of s^(q - 1) exp(a (1/s - 1)) from x to 1 is known for
    # q = -1 and for q = 0 (symbolic/constrained_dwell.py, step 8).
    n, n1, a = 5.0, 0.4, 0.7
    factor = ((ratio ** (1 - n) - 1) / (n - 1)) ** -n1
    minus_one = factor * (math.exp(a / ratio - a) - 1) / a
    assert constrained_master_curve(
        ratio, n, Ductility(0.5, n1, stress_exponent=0.0), a
    ) == pytest.approx(minus_one, rel=1e-10)
    zero = factor * math.exp(-a) * (expi(a / ratio) - expi(a))
    assert constrained_master_curve(
        ratio, n, Ductility(0.5, n1, stress_exponent=1.0), a
    ) == pytest.approx(zero, rel=1e-10)


def test_without_constraint_it_is_the_master_curve():
    exponent, ductility = RATE_ONLY
    for ratio in (0.95, 0.5, 0.2):
        assert constrained_master_curve(ratio, exponent, ductility, 0.0) == pytest.approx(
            master_curve(ratio, exponent, ductility), rel=1e-10
        )
    assert turning_points(exponent, ductility, 0.0) == pytest.approx(
        [worst_relaxation_ratio(exponent, ductility)], rel=1e-9
    )
    assert constrained_master_curve(1.0, exponent, ductility, 0.5) == 0.0


@pytest.mark.parametrize(("exponent", "ductility"), [RATE_ONLY, STRESS_MODIFIED])
def test_from_the_proved_constraint_on_faster_creep_always_adds_damage(exponent, ductility):
    """Statement H2, over ten decades of the creep coefficient."""
    proved = monotone_constraint(ductility)
    middle = creep_coefficient_for(0.6, exponent)
    for constraint in (proved, 1.5 * proved):
        damages = [
            solver_damage(middle * 10.0**k, exponent, ductility, constraint).total_damage
            for k in range(-5, 6)
        ]
        assert all(low < high for low, high in pairwise(damages))
        assert turning_points(exponent, ductility, constraint) == []


@pytest.mark.parametrize(("exponent", "ductility"), [RATE_ONLY, STRESS_MODIFIED])
def test_critical_constraint_separates_curves_with_and_without_turning_points(exponent, ductility):
    critical = critical_constraint(exponent, ductility)
    assert 0.0 < critical < monotone_constraint(ductility)
    assert turning_points(exponent, ductility, 1.02 * critical, smallest_ratio=1e-3) == []
    below = turning_points(exponent, ductility, 0.98 * critical, smallest_ratio=1e-3)
    assert len(below) == 2  # a local maximum, and below it a local minimum
    maximum, minimum = below
    at = [
        constrained_master_curve(x, exponent, ductility, 0.98 * critical)
        for x in (maximum, minimum, 0.5 * minimum)
    ]
    assert at[0] > at[1] < at[2]


def test_critical_constraints_of_the_published_exponents():
    assert critical_constraint(*RATE_ONLY) == pytest.approx(0.1976, abs=1e-4)
    assert critical_constraint(*STRESS_MODIFIED) == pytest.approx(3.1020, abs=1e-4)


def test_any_held_mean_stress_removes_the_bound():
    """Statement H3: with a constraint as small as 0.05 the damage, over its reference value,
    passes the peak of the unconstrained curve once the stress has relaxed far enough."""
    exponent, ductility = RATE_ONLY
    peak = master_curve(worst_relaxation_ratio(exponent, ductility), exponent, ductility)
    values = [constrained_master_curve(x, exponent, ductility, 0.05) for x in (0.01, 0.005, 0.0025)]
    assert peak < values[0] < values[1] < values[2]


def test_sensitivity_of_the_published_multiaxial_ductility_factors():
    assert triaxiality_sensitivity(*type_316h.MULTIAXIAL_DUCTILITY_RATE_DEPENDENT) == (
        pytest.approx(3.94)
    )
    assert triaxiality_sensitivity(*type_316h.MULTIAXIAL_DUCTILITY_RATE_INDEPENDENT) == (
        pytest.approx(2.025)
    )
    assert triaxiality_sensitivity(*type_316h.MULTIAXIAL_DUCTILITY_RICE_TRACEY) == 1.5
    assert constraint_ratio(100.0, 300.0, 3.94) == pytest.approx(3.94 / 3)
    with pytest.raises(ValueError, match="compressive"):
        constraint_ratio(-1.0, 300.0, 3.94)


def test_constrained_ductility_is_the_uniaxial_one_times_the_exponential_factor():
    uniaxial = type_316h.ductility()
    held = ConstrainedDuctility(uniaxial, 120.0)
    assert held.at(1e-5, 240.0) == pytest.approx(uniaxial.at(1e-5, 240.0) * math.exp(-0.5))
    assert held.is_rate_dependent(1e-4, 240.0) == uniaxial.is_rate_dependent(1e-4, 240.0)
