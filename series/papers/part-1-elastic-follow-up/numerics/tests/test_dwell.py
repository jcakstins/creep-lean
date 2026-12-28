"""The dwell model against exact solutions of its equation.

The closed forms are the ones proved in Lean (`lean/Part1`): Norton relaxation
(A4), creep strain from the stress drop (A3, D4) and the damage integral (E2).
"""

import math

import numpy as np
import pytest

from part1 import CreepLaw, Ductility, Material, simulate_dwell, type_316h

MODULUS = 180e3
COEFFICIENT, EXPONENT = 1e-17, 5.0  # Norton: 3.2e-6 per hour at 200 MPa
START, HOURS = 200.0, 1000.0
NORTON = Material(MODULUS, CreepLaw.norton(COEFFICIENT, EXPONENT), Ductility.constant(0.02))


def norton_relaxed_stress(follow_up: float) -> float:
    """Exact end-of-dwell stress for Norton creep with constant follow-up."""
    n = EXPONENT
    return (START ** (1 - n) + (n - 1) * (MODULUS * COEFFICIENT / follow_up) * HOURS) ** (
        1 / (1 - n)
    )


@pytest.mark.parametrize("follow_up", [1.0, 3.0, 10.0])
def test_norton_relaxation_matches_the_exact_solution(follow_up):
    history = simulate_dwell(NORTON, start_stress=START, hours=HOURS, follow_up=follow_up)
    exact = norton_relaxed_stress(follow_up)
    assert history.end_stress == pytest.approx(exact, rel=1e-8)
    # every unit of stress lost has become follow_up / modulus units of creep strain
    assert history.total_creep_strain == pytest.approx(
        follow_up * (START - exact) / MODULUS, rel=1e-7
    )
    assert history.total_damage == pytest.approx(history.total_creep_strain / 0.02, rel=1e-9)


def test_history_runs_from_the_start_to_the_end_of_the_dwell():
    history = simulate_dwell(NORTON, start_stress=START, hours=HOURS, follow_up=3.0)
    assert history.hours[0] == 0.0
    assert history.hours[-1] == HOURS
    assert history.stress[0] == START
    assert np.all(np.diff(history.hours) > 0)
    assert np.all(np.diff(history.stress) <= 0)
    assert np.all(np.diff(history.damage) >= 0)


def test_damage_with_rate_and_stress_dependent_ductility_matches_the_exact_integral():
    c, n1, m1 = 380.0, 0.3, 1.0  # ductility = c * rate^n1 / stress: a few per cent here
    material = Material(MODULUS, NORTON.creep, Ductility(c, n1, m1))
    follow_up = 3.0
    history = simulate_dwell(material, start_stress=START, hours=HOURS, follow_up=follow_up)
    q = 1 + m1 - EXPONENT * n1
    end = norton_relaxed_stress(follow_up)
    exact = follow_up / (MODULUS * c * COEFFICIENT**n1) * (START**q - end**q) / q
    assert history.total_damage == pytest.approx(exact, rel=1e-7)
    # no shelves, so all of the damage accumulates where the ductility depends on the rate
    assert history.total_rate_dependent_damage == pytest.approx(history.total_damage, rel=1e-12)


def test_infinite_follow_up_is_a_creep_test_at_constant_stress():
    # Primary creep from zero strain, where the rate is unbounded: the strain must follow
    # the creep curve the law was built from.
    c, p, q = 2.96e-14, 4.18, 0.42131
    material = Material(MODULUS, CreepLaw.from_creep_curve(c, p, q), Ductility.constant(0.02))
    history = simulate_dwell(material, start_stress=300.0, hours=HOURS, follow_up=math.inf)
    assert history.end_stress == 300.0
    assert history.total_creep_strain == pytest.approx(c * 300.0**p * HOURS**q, rel=1e-7)


def test_prior_creep_strain_continues_the_creep_curve_from_where_it_left_off():
    # With strain hardening, a material that has already crept by `prior` behaves as if it
    # had been on the creep curve for the time that strain takes.
    c, p, q = 2.96e-14, 4.18, 0.42131
    material = Material(MODULUS, CreepLaw.from_creep_curve(c, p, q), Ductility.constant(0.02))
    prior = 0.001
    time_already_served = (prior / (c * 300.0**p)) ** (1 / q)
    history = simulate_dwell(
        material, start_stress=300.0, hours=HOURS, follow_up=math.inf, prior_creep_strain=prior
    )
    expected = c * 300.0**p * (time_already_served + HOURS) ** q - prior
    assert history.total_creep_strain == pytest.approx(expected, rel=1e-7)


def test_stress_relaxes_towards_the_primary_stress_and_not_below():
    primary, follow_up = 120.0, 2.0
    history = simulate_dwell(
        NORTON, start_stress=START, hours=2e6, follow_up=follow_up, primary_stress=primary
    )
    assert history.end_stress == pytest.approx(primary, rel=1e-4)
    assert np.all(history.stress >= primary * (1 - 1e-9))  # down to the solver's tolerance
    # creep strain = forward creep at the primary stress + follow_up * stress drop / modulus
    forward = COEFFICIENT * primary**EXPONENT * 2e6
    relaxed = follow_up * (START - history.end_stress) / MODULUS
    assert history.total_creep_strain == pytest.approx(forward + relaxed, rel=1e-7)


def test_damage_on_the_lower_shelf_is_creep_strain_over_the_shelf():
    always_on_shelf = Ductility.from_knee(lower_shelf=0.01, knee_rate=1.0, rate_exponent=0.3)
    material = Material(MODULUS, NORTON.creep, always_on_shelf)
    history = simulate_dwell(material, start_stress=START, hours=HOURS, follow_up=3.0)
    assert history.total_damage == pytest.approx(history.total_creep_strain / 0.01, rel=1e-9)
    assert history.total_rate_dependent_damage == 0.0


def test_with_a_primary_load_the_rule_for_the_transition_region_selects_the_wrong_law():
    # Without a primary load the highest creep rate of a band is the most damaging one only if it
    # leaves the stress at or above x* of its start. Norton creep, a ductility without shelves.
    mean = Material(
        type_316h.YOUNGS_MODULUS,
        type_316h.secondary_creep_law(550),
        type_316h.ductility().without_shelves(),
    )
    turning = 0.454  # x* for n = 8.2, n1 = 0.28, m1 = 0
    band = (0.17, 0.3, 1.0, 3.0, 6.0)

    def dwells(primary):
        return [
            simulate_dwell(
                mean.with_creep_scaled(factor),
                start_stress=400.0,
                hours=10_000.0,
                follow_up=1.0,
                primary_stress=primary,
            )
            for factor in band
        ]

    # every law of the band relaxes the stress beyond x*, so that the rule selects the slowest
    without, with_load = dwells(0.0), dwells(150.0)
    assert all(h.end_stress < turning * 400.0 for h in without + with_load)
    damage = [h.total_damage for h in without]
    assert damage == sorted(damage, reverse=True)
    damage = [h.total_damage for h in with_load]
    assert damage == sorted(damage)
    assert damage[-1] > 2.0 * damage[0]


@pytest.mark.parametrize(
    "conditions",
    [
        pytest.param(dict(start_stress=300.0, hours=1500.0, follow_up=3.0), id="relaxation"),
        pytest.param(
            dict(start_stress=300.0, hours=1500.0, follow_up=1.0, primary_stress=60.0),
            id="with primary load",
        ),
    ],
)
def test_sensitivity_of_damage_to_the_creep_rate(conditions):
    # Multiplying every creep rate by A runs the same dwell on a faster clock, apart from the
    # ductility's dependence on rate. That gives the identity
    #   A dD/dA = hours * (end damage rate) - rate_exponent * (rate-dependent damage).
    material = type_316h.material(550)
    step = 1e-3
    faster = simulate_dwell(material.with_creep_scaled(1 + step), **conditions).total_damage
    slower = simulate_dwell(material.with_creep_scaled(1 - step), **conditions).total_damage
    history = simulate_dwell(material, **conditions)
    identity = (
        conditions["hours"] * history.end_damage_rate
        - material.ductility.rate_exponent * history.total_rate_dependent_damage
    )
    assert (faster - slower) / (2 * step) == pytest.approx(identity, rel=1e-3)


def test_more_follow_up_never_means_less_damage_for_316h():
    material = type_316h.material(550)
    damages = [
        simulate_dwell(
            material, start_stress=300.0, hours=1500.0, follow_up=z, primary_stress=60.0
        ).total_damage
        for z in (1.0, 1.5, 2.0, 3.0, 5.0, 10.0, math.inf)
    ]
    assert damages == sorted(damages)


def test_more_follow_up_can_mean_less_damage_with_a_primary_load_and_hardening():
    # Statement G10: creep rate stress^2 / strain, that is strain = stress * (2 t)^(1/2) at
    # constant stress, and a ductility equal to the creep rate between 1 and 100.
    law = CreepLaw.from_creep_curve(math.sqrt(2.0), 1.0, 0.5)
    assert law.rate(3.0, 0.5) == pytest.approx(18.0)  # 9 / 0.5
    material = Material(100.0, law, Ductility(1.0, 1.0, lower_shelf=1.0, upper_shelf=100.0))
    conditions = dict(start_stress=201.0, hours=240.0, primary_stress=1.0)
    assert simulate_dwell(material, follow_up=1.0, **conditions).total_damage >= 19.0
    assert simulate_dwell(material, follow_up=10.0, **conditions).total_damage < 15.0


@pytest.mark.parametrize(
    "conditions",
    [
        pytest.param(dict(follow_up=0.5), id="follow-up below 1"),
        pytest.param(dict(follow_up=3.0, primary_stress=250.0), id="primary above start stress"),
        pytest.param(dict(follow_up=3.0, primary_stress=-1.0), id="negative primary stress"),
    ],
)
def test_conditions_the_model_does_not_cover_are_refused(conditions):
    with pytest.raises(ValueError, match="must be"):
        simulate_dwell(NORTON, start_stress=START, hours=HOURS, **conditions)
