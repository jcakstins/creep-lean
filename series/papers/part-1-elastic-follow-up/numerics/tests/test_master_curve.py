"""The master curve of dwell damage and the bound that follows from it, against the dwell
solver. The solver integrates the dwell in time and knows nothing of these closed forms
(statements F9 to F12 in `lean/Part1/CreepScatter.lean`).
"""

import math
from dataclasses import replace

import pytest

from part1 import (
    CreepLaw,
    Ductility,
    Material,
    damage_bound,
    longest_useful_dwell,
    master_curve,
    reference_damage,
    simulate_dwell,
    type_316h,
    worst_relaxation_ratio,
)

MODULUS = 180e3
POWER_LAW = Ductility(coefficient=0.5, rate_exponent=0.28)  # no shelves


def creep_coefficient_for(relaxation_ratio, exponent, *, start_stress, hours, follow_up):
    """The Norton coefficient that relaxes the stress to `relaxation_ratio` of its start
    value by the end of the dwell (from the closed-form relaxation, statement A4)."""
    n = exponent
    return (
        follow_up
        * start_stress ** (1 - n)
        * (relaxation_ratio ** (1 - n) - 1)
        / ((n - 1) * MODULUS * hours)
    )


@pytest.mark.parametrize(
    ("exponent", "rate_exponent", "stress_exponent", "ratio"),
    [
        (8.2, 0.28, 0.0, 0.9),
        (8.2, 0.28, 0.0, 0.45),
        (5.0, 0.5, 1.0, 0.3),
        (5.0, 0.4, 1.0, 0.6),  # q = 1 + 1 - 5 * 0.4 = 0, the logarithmic case
        (3.0, 0.9, 0.0, 0.2),
        (10.0, 0.0, 2.0, 0.7),  # rate-independent ductility
    ],
)
def test_solver_damage_lies_on_the_master_curve(exponent, rate_exponent, stress_exponent, ratio):
    conditions = dict(start_stress=250.0, hours=2000.0, follow_up=3.0)
    ductility = Ductility(0.5, rate_exponent=rate_exponent, stress_exponent=stress_exponent)
    coefficient = creep_coefficient_for(ratio, exponent, **conditions)
    material = Material(MODULUS, CreepLaw.norton(coefficient, exponent), ductility)
    history = simulate_dwell(material, **conditions)
    assert history.end_stress / conditions["start_stress"] == pytest.approx(ratio, rel=1e-7)
    predicted = reference_damage(MODULUS, ductility, **conditions) * master_curve(
        ratio, exponent, ductility
    )
    assert history.total_damage == pytest.approx(predicted, rel=1e-7)


def test_master_curve_of_a_constant_ductility_is_the_lower_shelf_estimate():
    constant = Ductility.constant(0.02)
    assert master_curve(0.35, 8.2, constant) == pytest.approx(1 - 0.35)
    assert master_curve(1.0, 8.2, constant) == 0.0


def test_worst_relaxation_ratio_is_where_the_master_curve_peaks():
    worst = worst_relaxation_ratio(8.2, POWER_LAW)
    assert worst == pytest.approx(0.453953, abs=1e-6)
    peak = master_curve(worst, 8.2, POWER_LAW)
    assert all(master_curve(k / 200, 8.2, POWER_LAW) <= peak for k in range(1, 200))


def test_worst_relaxation_ratio_does_not_depend_on_the_ductility_coefficient():
    scaled = replace(POWER_LAW, coefficient=40 * POWER_LAW.coefficient)
    assert worst_relaxation_ratio(8.2, scaled) == worst_relaxation_ratio(8.2, POWER_LAW)


def test_worst_relaxation_ratio_refuses_exponents_outside_the_theorem():
    with pytest.raises(ValueError, match="rate exponent"):
        worst_relaxation_ratio(8.2, Ductility.constant(0.02))


@pytest.mark.parametrize("follow_up", [1.0, 3.0, 10.0])
@pytest.mark.parametrize("hours", [100.0, 1500.0, 20000.0])
def test_no_creep_coefficient_beats_the_bound(follow_up, hours):
    """Norton creep with the shelved 316H ductility: the bound must hold for every creep
    coefficient, here over nine decades."""
    ductility = type_316h.ductility()
    exponent = type_316h.secondary_creep_exponent(550)
    conditions = dict(start_stress=300.0, hours=hours, follow_up=follow_up)
    bound = damage_bound(MODULUS, ductility, exponent, **conditions)
    base = Material(MODULUS, type_316h.secondary_creep_law(550), ductility)
    damages = [
        simulate_dwell(base.with_creep_scaled(10.0**k), **conditions).total_damage
        for k in range(-4, 6)
    ]
    assert max(damages) <= bound
    assert max(damages) > 0.5 * bound  # and the bound is not idle: some law comes close


def test_bound_falls_back_to_the_lower_shelf_for_long_dwells():
    ductility = type_316h.ductility()
    conditions = dict(start_stress=300.0, follow_up=3.0)
    strain = 3.0 * 300.0 / MODULUS
    long_dwell = damage_bound(MODULUS, ductility, 8.2, hours=1e6, **conditions)
    assert long_dwell == pytest.approx(strain / ductility.lower_shelf)
    assert damage_bound(MODULUS, ductility, 8.2, hours=100.0, **conditions) < long_dwell
    assert math.isfinite(damage_bound(MODULUS, POWER_LAW, 8.2, hours=100.0, **conditions))


@pytest.mark.parametrize("stress_exponent", [0.0, 1.0])
def test_the_bound_improves_on_the_lower_shelf_up_to_the_longest_useful_dwell(stress_exponent):
    ductility = type_316h.ductility(stress_exponent=stress_exponent)
    conditions = dict(start_stress=300.0, follow_up=3.0)
    longest = longest_useful_dwell(MODULUS, ductility, 8.2, **conditions)
    lower_shelf_estimate = 3.0 * 300.0 / MODULUS / ductility.lower_shelf

    def bound(hours):
        return damage_bound(MODULUS, ductility, 8.2, hours=hours, **conditions)

    assert bound(0.99 * longest) < lower_shelf_estimate * (1 - 1e-6)
    assert bound(longest) == pytest.approx(lower_shelf_estimate, rel=1e-9)
    assert bound(1.01 * longest) == pytest.approx(lower_shelf_estimate, rel=1e-12)
