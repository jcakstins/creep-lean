"""Dwell damage when part of the mean (hydrostatic) stress does not relax.

Creep changes shape and not volume, so it relaxes the equivalent stress and leaves a mean
stress that the surrounding material holds in place. The ratio of mean to equivalent stress
then rises through the dwell, and a multiaxial ductility of the exponential kind falls with
it. Along a dwell whose stress keeps its direction, such a ductility is

    ductility = uniaxial ductility(rate, stress) * exp(-sensitivity * held mean stress / stress)

up to a constant factor, where `stress` is the equivalent stress. The damage of the dwell is
again a reference damage times a curve of the relaxation ratio, but the curve now depends on
one more number, the constraint ratio

    constraint = sensitivity * held mean stress / start stress.

With no held mean stress the constraint ratio is zero and everything here reduces to
`master_curve`. These are statements H1 to H6 of `lean/Part1/Constraint.lean` and
`ConstraintThreshold.lean`.
Whether a component holds a mean stress in place is a question for a structural analysis;
this module only says what follows if it does.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

from .master_curve import reference_damage
from .materials import Ductility


@dataclass(frozen=True)
class ConstrainedDuctility:
    """A ductility lowered by a mean stress that is held while the equivalent stress relaxes:
    `uniaxial` at the same rate and stress, times exp(-held / stress), where `held` is the
    sensitivity of the multiaxial ductility times the held mean stress, in MPa. It can take
    the place of a `Ductility` in a `Material`, so that the dwell solver can integrate it."""

    uniaxial: Ductility
    held: float

    def at(self, rate: float, stress: float) -> float:
        """Ductility at creep strain rate `rate` (per hour) and equivalent stress `stress`."""
        return self.uniaxial.at(rate, stress) * math.exp(-self.held / stress)

    def is_rate_dependent(self, rate: float, stress: float) -> bool:
        """Whether the uniaxial ductility is between its shelves at this rate and stress."""
        return self.uniaxial.is_rate_dependent(rate, stress)


def triaxiality_sensitivity(p: float, q: float) -> float:
    """How strongly an exponential multiaxial ductility factor

        exp(p * (1 - max principal stress / equivalent stress)
            + q * (1/2 - 3 * mean stress / (2 * equivalent stress)))

    responds to a mean stress that is added without changing the stress deviator: the factor
    is multiplied by exp(-sensitivity * added mean stress / equivalent stress), with
    sensitivity = p + 3q/2. (The added mean stress raises the maximum principal stress by the
    same amount.) Rice and Tracey's void-growth factor has p = 0 and q = 1.
    """
    return p + 1.5 * q


def constraint_ratio(held_mean_stress: float, start_stress: float, sensitivity: float) -> float:
    """The one number through which a held mean stress enters the damage of a dwell."""
    if held_mean_stress < 0.0:
        raise ValueError(f"the held mean stress must not be compressive, got {held_mean_stress}")
    return sensitivity * held_mean_stress / start_stress


def constrained_master_curve(
    relaxation_ratio: float, creep_exponent: float, ductility: Ductility, constraint: float
) -> float:
    """Dwell damage divided by `constrained_reference_damage`, for a dwell whose equivalent
    stress ends at `relaxation_ratio` times its start value while a mean stress is held.

    With `constraint = 0` this is `master_curve`. Only the exponents of `ductility` are used.
    """
    x = relaxation_ratio
    if x >= 1.0:
        return 0.0
    n, n1 = creep_exponent, ductility.rate_exponent
    return ((x ** (1.0 - n) - 1.0) / (n - 1.0)) ** -n1 * _stress_integral(
        x, n, ductility, constraint
    )


def constrained_reference_damage(
    modulus: float,
    ductility: Ductility,
    *,
    start_stress: float,
    hours: float,
    follow_up: float,
    constraint: float,
) -> float:
    """`reference_damage` with the ductility lowered by the held mean stress as it is at the
    start of the dwell, that is by the factor exp(-constraint)."""
    return math.exp(constraint) * reference_damage(
        modulus, ductility, start_stress=start_stress, hours=hours, follow_up=follow_up
    )


def monotone_constraint(ductility: Ductility) -> float:
    """A constraint ratio from which the damage of a dwell is proved to rise with the creep
    coefficient without limit: 1 + stress exponent - rate exponent (statement H2). The
    fastest creep law is then the worst case whatever the creep exponent, and the turning
    point of `master_curve` is gone. The condition is sufficient, not necessary: see
    `critical_constraint`."""
    return 1.0 + ductility.stress_exponent - ductility.rate_exponent


def turning_points(
    creep_exponent: float, ductility: Ductility, constraint: float, *, smallest_ratio: float = 0.02
) -> list[float]:
    """The relaxation ratios between `smallest_ratio` and 1 at which
    `constrained_master_curve` turns, largest first. Found numerically.

    Without constraint there is one: the worst-case relaxation ratio. With a small constraint
    there are two, a local maximum and below it a local minimum, beyond which the damage
    rises without limit as the stress relaxes further. From `critical_constraint` on there
    are none.
    """
    ratios = np.linspace(1.0 - 1e-6, smallest_ratio, 4000)
    signs = [_slope_sign(x, creep_exponent, ductility, constraint) for x in ratios]
    return [
        brentq(_slope_sign, low, high, args=(creep_exponent, ductility, constraint), xtol=1e-12)
        for high, low, at_high, at_low in zip(ratios, ratios[1:], signs, signs[1:], strict=False)
        if at_high * at_low < 0.0
    ]


def critical_constraint(creep_exponent: float, ductility: Ductility) -> float:
    """The smallest constraint ratio from which `constrained_master_curve` has no turning
    point, so that a faster creep law always gives more damage. That there is one, never above
    `monotone_constraint`, is statement H6; its value is found numerically."""
    n, n1 = creep_exponent, ductility.rate_exponent
    proved = monotone_constraint(ductility)
    if not (n > 1.0 and 0.0 < n1 < 1.0 and ductility.stress_exponent >= 0.0):
        raise ValueError(
            "needs a creep exponent above 1, a rate exponent of the ductility between 0 and 1 "
            f"and a stress exponent of at least 0; got {n}, {n1}, {ductility.stress_exponent}"
        )

    def lowest_slope_sign(constraint: float) -> float:
        # The slope sign is positive near both ends of (0, 1) once there is any constraint.
        # In between it has one local minimum, where `_slope_sign_gradient` crosses zero
        # from below coming down from a ratio of 1. No such crossing: no turning point.
        ratios = np.geomspace(1.0 - 1e-6, 1e-5, 4000)
        gradient = [_slope_sign_gradient(x, n, ductility, constraint) for x in ratios]
        crossings = [
            (low, high)
            for high, low, at_high, at_low in zip(
                ratios, ratios[1:], gradient, gradient[1:], strict=False
            )
            if at_high > 0.0 >= at_low
        ]
        if not crossings:
            return 1.0
        low, high = crossings[0]
        lowest = brentq(_slope_sign_gradient, low, high, args=(n, ductility, constraint))
        return _slope_sign(lowest, n, ductility, constraint)

    return brentq(lowest_slope_sign, 1e-3 * proved, proved, xtol=1e-10)


def _scaled_stress_integral(
    x: float, creep_exponent: float, ductility: Ductility, constraint: float
) -> float:
    """The integral of s^(q - 1) * exp(constraint * (1/s - 1/x)) from x to 1, with
    q = 1 + stress exponent - n * rate exponent. The exponential is at most 1 here, so the
    value stays finite however far the stress has relaxed.

    Computed in the variable w = 1/x - 1/s, in which the exponential decays from the lower
    end at the rate `constraint`.
    """
    q = 1.0 + ductility.stress_exponent - creep_exponent * ductility.rate_exponent
    length = 1.0 / x - 1.0
    decayed = 40.0 / constraint if constraint > 0.0 else math.inf
    value, _ = quad(
        lambda w: (1.0 / x - w) ** (-q - 1.0) * math.exp(-constraint * w),
        0.0,
        length,
        points=[decayed] if decayed < length else None,
        epsabs=0.0,
        epsrel=1e-11,
        limit=200,
    )
    return value


def _stress_integral(
    x: float, creep_exponent: float, ductility: Ductility, constraint: float
) -> float:
    """The integral of s^(q - 1) * exp(constraint * (1/s - 1)) from x to 1. Infinite where it
    is too large for a floating-point number."""
    try:
        held = math.exp(constraint * (1.0 / x - 1.0))
    except OverflowError:
        return math.inf
    return held * _scaled_stress_integral(x, creep_exponent, ductility, constraint)


def _slope_sign(x: float, creep_exponent: float, ductility: Ductility, constraint: float) -> float:
    """Positive where a faster creep law (a smaller relaxation ratio x) adds damage, zero at
    a turning point. It is the derivative of the damage with respect to the creep
    coefficient, times a positive factor that keeps it finite: exp(-constraint / x) among
    others."""
    n, n1 = creep_exponent, ductility.rate_exponent
    q = 1.0 + ductility.stress_exponent - n * n1
    return x**q * (1.0 - x ** (n - 1.0)) - n1 * (n - 1.0) * _scaled_stress_integral(
        x, n, ductility, constraint
    )


def _slope_sign_gradient(
    x: float, creep_exponent: float, ductility: Ductility, constraint: float
) -> float:
    """Where `_slope_sign` rises and falls, before its scaling: the derivative with respect
    to x of exp(constraint / x) * `_slope_sign`, divided by the positive factor
    x^(q - 2) * exp(constraint / x). `numerics/symbolic/constrained_dwell.py` derives this."""
    n, n1, m1 = creep_exponent, ductility.rate_exponent, ductility.stress_exponent
    return (1.0 - x ** (n - 1.0)) * ((1.0 + m1 - n1) * x - constraint) - (n - 1.0) * (
        1.0 - n1
    ) * x**n
