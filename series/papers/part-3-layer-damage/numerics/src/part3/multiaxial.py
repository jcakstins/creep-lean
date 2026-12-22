"""Spindler's factor from uniaxial to multiaxial ductility."""

from __future__ import annotations

import numpy as np


def spindler_factor(
    principal_ratio: float | np.ndarray,
    triaxiality: float | np.ndarray,
    p: float,
    q: float,
) -> np.ndarray:
    """Spindler's multiaxial ductility over the uniaxial ductility:
    `exp(p(1 − σ₁/σ̄) + q(1/2 − 3σₘ/(2σ̄)))`. One for uniaxial tension."""
    return np.exp(
        p * (1.0 - np.asarray(principal_ratio)) + q * (0.5 - 1.5 * np.asarray(triaxiality))
    )
