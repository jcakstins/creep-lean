"""Published values for Type 316H stainless steel in the creep range, and where each one
comes from.

These are mean values from public documents, good for showing the size of an effect. They are
not assessment data: the ductility curve is read off a published figure by eye, and the
elastic constants are round numbers.
"""

from __future__ import annotations

import math

from .materials import CreepLaw, Ductility, Material, effective_modulus

# RCC-MR creep deformation law for 316, 316H and 316LN, by temperature in °C:
# (C1, C2, n1, C, n) in
#     creep strain in per cent = C1 * t^C2 * stress^n1                      (primary creep)
#     then, after the transition, growing at 100 * C * stress^n per hour    (secondary creep)
# with t in hours and stress in MPa. Source: Coules et al., "Full-tensor measurement of
# multiaxial creep stress relaxation in Type 316H stainless steel", UKAEA-CCFE-PR(20)132,
# Equations 4 to 7 and Table 3, where the coefficients are attributed to the R66 materials
# data handbook. The table's 425 and 450 °C rows have no secondary term and are left out.
_RCC_MR_COEFFICIENTS = {
    475: (8.73e-13, 0.36121, 4.0057, 5.83e-33, 9.78),
    500: (1.21e-12, 0.38054, 4.0722, 2.05e-32, 9.97),
    525: (1.88e-12, 0.40053, 4.125, 4.15e-29, 9.06),
    550: (2.96e-12, 0.42131, 4.18, 5.28e-26, 8.2),
    575: (1.81e-12, 0.46417, 4.3952, 3.66e-25, 8.2),
}

# The temperatures in °C for which there is a creep law.
TEMPERATURES = tuple(_RCC_MR_COEFFICIENTS)

# Round numbers for 316H near 550 °C. Assumed here, not taken from a source.
YOUNGS_MODULUS = 160e3
POISSON_RATIO = 0.3

_PER_SECOND = 3600.0  # multiply a rate per second by this to get a rate per hour

# Creep ductility of ex-service 316H at 525 to 575 °C against creep strain rate, read by eye
# off the published plot credited to R66 in R. Bradford's tutorial notes, session 23, Fig. 8b.
# The mean line has a lower shelf near 2.3 % below about 3e-9 per second, rises with a slope
# near 0.28 and meets an upper shelf near 40 %. The lower 97.5 % line has a lower shelf near
# 0.9 %. These are approximate read-offs.
MEAN_LOWER_SHELF = 0.023
LOWER_BOUND_LOWER_SHELF = 0.009
KNEE_RATE = 3e-9 * _PER_SECOND
_RATE_EXPONENT = 0.28
_UPPER_SHELF = 0.40
_KNEE_STRESS = 300.0  # a stress-dependent variant agrees with the published curve here


def ductility(
    *,
    lower_shelf: float = MEAN_LOWER_SHELF,
    knee_rate: float = KNEE_RATE,
    rate_exponent: float = _RATE_EXPONENT,
    stress_exponent: float = 0.0,
    upper_shelf: float = _UPPER_SHELF,
) -> Ductility:
    """The published mean ductility curve, or a variant of it for a what-if study.

    `lower_shelf` moves the whole curve down or up (`LOWER_BOUND_LOWER_SHELF` gives the
    published lower 97.5 % line). `knee_rate` moves the rate at which the curve leaves its
    lower shelf, and `rate_exponent` turns the rising part about that knee. `stress_exponent`
    above zero makes the ductility fall with stress, as the stress-modified ductility method
    does; the variant agrees with the published curve at 300 MPa. `upper_shelf` caps the
    curve (`math.inf` for no cap). The variants show sensitivities and nothing more.
    """
    return Ductility.from_knee(
        lower_shelf=lower_shelf,
        knee_rate=knee_rate,
        rate_exponent=rate_exponent,
        upper_shelf=upper_shelf,
        stress_exponent=stress_exponent,
        knee_stress=_KNEE_STRESS,
    )


# Creep ductility of Type 316H cast BQ: the mean fits of M. W. Spindler, "An improved method
# to calculate the creep-fatigue endurance of Type 316H stainless steel", Materials for
# Advanced Power Engineering 2006 (8th Liège Conference), pp. 1673-1682. Strain is a fraction,
# strain rate is per hour, stress is in MPa and temperature in kelvin.
#   Eq. (3), against the average creep strain rate:
#       min(0.5, max(0.0604, 1.0496 * rate^0.3258))
#   Eqs (9) and (10), the stress-modified form, fitted to tests at 570 to 700 °C:
#       exp(7.1065 + 18748 / T) * rate^0.8366 * stress^-4.334
#   The rate exponent 0.8366 was set to (n - 1) / n with n = 6.1 and not fitted, and the paper
#   gives no shelves for this form.
_CAST_BQ_RATE_FIT = (1.0496, 0.3258, 0.0604, 0.5)  # coefficient, exponent, lower, upper shelf
_CAST_BQ_STRESS_MODIFIED_FIT = (7.1065, 18748.0, 0.8366, 4.334)  # ln A1, Q, n1, m1
_KELVIN = 273.15


def cast_bq_rate_ductility() -> Ductility:
    """The published mean ductility of cast BQ against creep strain rate, with its shelves."""
    coefficient, exponent, lower_shelf, upper_shelf = _CAST_BQ_RATE_FIT
    return Ductility(coefficient, exponent, 0.0, lower_shelf, upper_shelf)


def cast_bq_stress_modified_ductility(temperature: float = 550) -> Ductility:
    """The published mean stress-modified ductility of cast BQ at `temperature` (°C). It has
    no shelves, as published. Below 570 °C the temperature term is an extrapolation; it sets
    the level of the curve and not its exponents."""
    log_coefficient, activation, rate_exponent, stress_exponent = _CAST_BQ_STRESS_MODIFIED_FIT
    coefficient = math.exp(log_coefficient + activation / (temperature + _KELVIN))
    return Ductility(coefficient, rate_exponent, stress_exponent)


# Multiaxial creep ductility of austenitic stainless steels: M. W. Spindler, "The multiaxial
# creep ductility of austenitic stainless steels", Fatigue & Fracture of Engineering Materials
# & Structures 27 (2004) 273-281, Eq. (14):
#     ductility = uniaxial ductility * exp(p * (1 - max principal stress / equivalent stress)
#                                          + q * (1/2 - 3 * mean stress / (2 * equivalent stress)))
# The paper recommends p = 2.38, q = 1.04 where the uniaxial ductility depends on strain rate
# and p = 0.15, q = 1.25 where it does not. Both were fitted to biaxial tests with the ratio
# of the principal stresses between -1.15 and 1, so a mean stress above two thirds of the
# equivalent stress is an extrapolation. Rice and Tracey's void-growth factor is p = 0, q = 1.
MULTIAXIAL_DUCTILITY_RATE_DEPENDENT = (2.38, 1.04)
MULTIAXIAL_DUCTILITY_RATE_INDEPENDENT = (0.15, 1.25)
MULTIAXIAL_DUCTILITY_RICE_TRACEY = (0.0, 1.0)


def creep_law(temperature: int = 550) -> CreepLaw:
    """The mean RCC-MR creep law at `temperature` (°C; one of 475, 500, 525, 550, 575), with
    strain hardening. Primary creep gives way to secondary creep where the two rates are
    equal, which is the transition time of the published law."""
    if temperature not in _RCC_MR_COEFFICIENTS:
        raise ValueError(
            f"no creep law at {temperature} °C; choose from {sorted(_RCC_MR_COEFFICIENTS)}"
        )
    return CreepLaw.fastest_of(primary_creep_law(temperature), secondary_creep_law(temperature))


def primary_creep_law(temperature: int = 550) -> CreepLaw:
    """The primary branch of the RCC-MR law on its own, with strain hardening."""
    c1, c2, n1, _, _ = _RCC_MR_COEFFICIENTS[temperature]
    return CreepLaw.from_creep_curve(c1 / 100.0, n1, c2)  # per cent to fraction


def secondary_creep_law(temperature: int = 550) -> CreepLaw:
    """The secondary branch of the RCC-MR law on its own: Norton creep with no hardening,
    which is the creep law of the closed-form results."""
    _, _, _, c, _ = _RCC_MR_COEFFICIENTS[temperature]
    return CreepLaw.norton(c, secondary_creep_exponent(temperature))


def secondary_creep_exponent(temperature: int = 550) -> float:
    """The stress exponent n of secondary creep in the RCC-MR law."""
    return _RCC_MR_COEFFICIENTS[temperature][4]


def creep_exponents(temperature: int = 550) -> tuple[float, float, float]:
    """The exponents (n, m, k) of the RCC-MR law with strain hardening, whose creep rate is the
    larger of A * stress^n / strain^m (primary creep) and B * stress^k (secondary creep)."""
    _, time_exponent, stress_exponent, _, k = _RCC_MR_COEFFICIENTS[temperature]
    return stress_exponent / time_exponent, (1.0 - time_exponent) / time_exponent, k


def material(temperature: int = 550) -> Material:
    """Mean 316H at `temperature` in the form R5 uses for stress relaxation: von Mises
    equivalent stress and strain, hence the effective modulus."""
    return Material(
        modulus=effective_modulus(YOUNGS_MODULUS, POISSON_RATIO),
        creep=creep_law(temperature),
        ductility=ductility(),
    )
