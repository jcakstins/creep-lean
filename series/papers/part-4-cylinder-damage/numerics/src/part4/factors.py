"""Published factors from uniaxial to multiaxial ductility that depend on the triaxiality alone.

Spindler's factor, which also contains the largest principal stress, and with p = 0 and q = 1 that
of Rice and Tracey, are `part3.spindler_factor`. None of the factors rises with a positive
triaxiality (statement C4c), so inside the wall none is lower than at the free surface (statement
C4b). The forms are as given in the review of Wen, Tu et al. (2016), and the last one is from Kim
et al. (2012).
"""

from __future__ import annotations

import math
from collections.abc import Callable


def cavity_growth_constant(exponent: float) -> float:
    """`k = (n − 1/2)/(n + 1/2)`, the constant of the forms for the growth of a cavity by creep."""
    return (exponent - 0.5) / (exponent + 0.5)


def cocks_ashby(triaxiality: float, exponent: float) -> float:
    k = cavity_growth_constant(exponent)
    return math.sinh(2.0 * k / 3.0) / math.sinh(2.0 * k * triaxiality)


def manjoine_first(triaxiality: float, exponent: float) -> float:
    return 1.0 / (3.0 * triaxiality)


def manjoine_second(triaxiality: float, exponent: float) -> float:
    return 2.0 ** (1.0 - 3.0 * triaxiality)


def wen_tu(triaxiality: float, exponent: float) -> float:
    k = cavity_growth_constant(exponent)
    return math.exp(2.0 * k / 3.0 - 2.0 * k * triaxiality)


def kim(triaxiality: float, exponent: float) -> float:
    """Fitted to a fracture toughness test. Not one in uniaxial tension."""
    return 1.609 * math.exp(-1.5 * triaxiality) + 0.162


PUBLISHED: dict[str, Callable[[float, float], float]] = {
    "Cocks and Ashby": cocks_ashby,
    "Manjoine, first form": manjoine_first,
    "Manjoine, second form": manjoine_second,
    "Wen and Tu": wen_tu,
    "Kim et al.": kim,
}


def diffusion_factors(principal_ratio: float, triaxiality: float) -> tuple[float, float]:
    """The two forms for the growth of cavities by diffusion: the von Mises stress over the largest
    principal stress, and two thirds of the von Mises stress over the largest principal stress less
    the mean stress."""
    return 1.0 / principal_ratio, 2.0 / (3.0 * (principal_ratio - triaxiality))
