"""Dwell damage without a creep coefficient: the master curve and the bound that follows.

For Norton creep (rate proportional to stress^n, no hardening), a ductility that is a power
law in creep rate and stress, constant follow-up and no primary load, the creep damage of a
dwell is

    damage = reference_damage * master_curve(end stress / start stress).

`reference_damage` contains no creep law, and the creep coefficient enters only through how
far the stress relaxes. The curve has one maximum, at `worst_relaxation_ratio`, so its peak
bounds the damage of the dwell whatever the creep coefficient: `damage_bound`.

These are statements F9 to F14 of `lean/Part1/CreepScatter.lean`. The functions
take the creep exponent n and a `Ductility`; they never take a creep coefficient.
"""

from __future__ import annotations

import math

from scipy.optimize import brentq

from .materials import Ductility


def master_curve(relaxation_ratio: float, creep_exponent: float, ductility: Ductility) -> float:
    """Dwell damage divided by `reference_damage`, for a dwell whose stress ends at
    `relaxation_ratio` times its start value (between 0 and 1).

    Only the exponents of `ductility` are used. For a ductility that depends on neither rate
    nor stress the curve is `1 - relaxation_ratio`, which is the lower-shelf estimate of R5.
    """
    x = relaxation_ratio
    if x >= 1.0:
        return 0.0  # no relaxation, no creep strain
    n, n1 = creep_exponent, ductility.rate_exponent
    return ((x ** (1.0 - n) - 1.0) / (n - 1.0)) ** -n1 * _stress_integral(x, n, ductility)


def worst_relaxation_ratio(creep_exponent: float, ductility: Ductility) -> float:
    """The relaxation ratio at which `master_curve` peaks. The creep coefficient that gives
    the most damage per dwell is the one that relaxes the stress to this fraction of its
    start value, whatever the modulus, follow-up factor, start stress and dwell length.

    Needs a ductility that rises with creep rate (rate exponent strictly between 0 and 1,
    stress exponent not negative) and a creep exponent above 1, as the theorem does.
    """
    n, n1, m1 = creep_exponent, ductility.rate_exponent, ductility.stress_exponent
    if not (n > 1.0 and 0.0 < n1 < 1.0 and m1 >= 0.0):
        raise ValueError(
            "the worst case is proved for a creep exponent above 1, a rate exponent of the "
            f"ductility between 0 and 1 and a stress exponent of at least 0; got {n}, {n1}, {m1}"
        )
    q = 1.0 + m1 - n * n1

    def slope_sign(x: float) -> float:
        # Positive while a faster creep law still adds damage; zero at the worst case.
        return x**q * (1.0 - x ** (n - 1.0)) - n1 * (n - 1.0) * _stress_integral(x, n, ductility)

    return brentq(slope_sign, 1e-6, 1.0 - 1e-9, xtol=1e-15)


def reference_damage(
    modulus: float, ductility: Ductility, *, start_stress: float, hours: float, follow_up: float
) -> float:
    """The damage if all the strain that relaxation could release, follow_up * start_stress /
    modulus, were used up at the ductility of the start stress and of the creep rate that
    spreads that strain evenly over the dwell. The ductility's shelves are ignored."""
    strain = follow_up * start_stress / modulus
    return strain / ductility.without_shelves().at(strain / hours, start_stress)


def damage_bound(
    modulus: float,
    ductility: Ductility,
    creep_exponent: float,
    *,
    start_stress: float,
    hours: float,
    follow_up: float,
) -> float:
    """An upper bound on the creep damage of a dwell that holds for every creep coefficient.

    It is the smaller of two bounds. On the lower shelf the ductility is never less than the
    shelf value, so the damage is at most the releasable strain over the shelf value. Between
    the shelves the damage is at most the peak of the master curve times `reference_damage`,
    plus what the upper shelf can add.

    Proved for Norton creep without hardening, constant follow-up and no primary load.
    """
    strain = follow_up * start_stress / modulus
    on_lower_shelf = strain / ductility.lower_shelf if ductility.lower_shelf > 0.0 else math.inf
    peak = master_curve(
        worst_relaxation_ratio(creep_exponent, ductility), creep_exponent, ductility
    )
    reference = reference_damage(
        modulus, ductility, start_stress=start_stress, hours=hours, follow_up=follow_up
    )
    return min(on_lower_shelf, peak * reference + strain / ductility.upper_shelf)


def longest_useful_dwell(
    modulus: float,
    ductility: Ductility,
    creep_exponent: float,
    *,
    start_stress: float,
    follow_up: float,
) -> float:
    """The dwell length in hours below which the master curve gives a smaller bound than the
    lower shelf does, so that `damage_bound` improves on the lower-shelf estimate.

    The two bounds are equal when the ductility of the rising part of the curve, at the start
    stress and at the creep rate that spreads the releasable strain evenly over the dwell, is
    `peak / (1 - lower shelf / upper shelf)` times the lower shelf (statement F14).
    """
    peak = master_curve(
        worst_relaxation_ratio(creep_exponent, ductility), creep_exponent, ductility
    )
    needed = peak * ductility.lower_shelf / (1.0 - ductility.lower_shelf / ductility.upper_shelf)
    rate = (needed * start_stress**ductility.stress_exponent / ductility.coefficient) ** (
        1.0 / ductility.rate_exponent
    )
    return follow_up * start_stress / (modulus * rate)


def _stress_integral(x: float, creep_exponent: float, ductility: Ductility) -> float:
    """The integral of s^(q - 1) from x to 1, with q = 1 + stress exponent - n * rate exponent.
    It is (1 - x^q) / q, written so that it stays accurate as q passes through zero."""
    q = 1.0 + ductility.stress_exponent - creep_exponent * ductility.rate_exponent
    log_x = math.log(x)
    return -log_x if q == 0.0 else -math.expm1(q * log_x) / q
