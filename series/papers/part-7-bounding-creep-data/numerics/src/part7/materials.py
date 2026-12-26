"""Creep curves, the band between a slow and a fast one, and materials inside the band."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

import numpy as np

Rate = Callable[[np.ndarray, float, np.ndarray], np.ndarray]
"""The creep rate at each point from the stress, the time and the creep strain."""


@dataclass(frozen=True)
class Band:
    """Every material that creeps between `1 / factor` and `factor` times as fast as `middle` times
    Norton's law with the given exponent. Factor and middle may differ from point to point."""

    exponent: float
    factor: float | np.ndarray
    middle: float | np.ndarray = 1.0

    def mean(self, stress: np.ndarray) -> np.ndarray:
        return self.middle * np.abs(stress) ** (self.exponent - 1) * stress

    def slope(self, stress: np.ndarray) -> np.ndarray:
        return self.middle * self.exponent * np.abs(stress) ** (self.exponent - 1)

    def slow(self, stress: np.ndarray, _time: float, _creep: np.ndarray) -> np.ndarray:
        """The curve with the least rate, in the positive direction of the stress."""
        factor = np.where(stress > 0, 1 / self.factor, self.factor)
        return factor * self.mean(stress)

    def fast(self, stress: np.ndarray, _time: float, _creep: np.ndarray) -> np.ndarray:
        """The curve with the greatest rate, in the positive direction of the stress."""
        factor = np.where(stress > 0, self.factor, 1 / self.factor)
        return factor * self.mean(stress)

    def scaled(self, multiplier: np.ndarray) -> Rate:
        """The material whose rate at each point is a fixed multiple of the mean curve."""
        return lambda stress, _time, _creep: multiplier * self.mean(stress)

    def hidden(self, points: int, rng: np.random.Generator) -> Rate:
        """A material that follows no creep law: at each point its place in the band moves with
        the stress, the time and its own creep strain, up and down, at random speeds."""
        speeds = rng.uniform(-9, 9, (3, points))
        shift = rng.uniform(0, 2 * np.pi, points)

        def rate(stress: np.ndarray, time: float, creep: np.ndarray) -> np.ndarray:
            low, high = self.slow(stress, time, creep), self.fast(stress, time, creep)
            angle = speeds[0] * stress + speeds[1] * time + speeds[2] * creep + shift
            return low + (high - low) * (0.5 + 0.5 * np.sin(angle))

        return rate
