"""A section whose points have one stress each: bars in parallel, or a strip of a wall."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property

import numpy as np


@dataclass(frozen=True)
class Section:
    """Fibres with the share `weight` of the area and the `modulus` of one instant. `modes[i, d]` is
    the strain of the fibre `i` for a unit of the displacement `d`."""

    weight: np.ndarray
    modes: np.ndarray
    modulus: np.ndarray

    @cached_property
    def stiffness(self) -> np.ndarray:
        return self.modulus

    @cached_property
    def _strain_of_load(self) -> np.ndarray:
        """The strain of each fibre for a unit of each load."""
        stiff = (self.modes.T * (self.weight * self.modulus)) @ self.modes
        return self.modes @ np.linalg.inv(stiff)

    def loaded(self, load: np.ndarray) -> np.ndarray:
        return (self.modulus * (self._strain_of_load @ load))[:, None]

    def relax(self, strain: np.ndarray) -> np.ndarray:
        pull = self.modes.T @ (self.weight * self.modulus * strain[:, 0])
        return (self.modulus * (self._strain_of_load @ pull - strain[:, 0]))[:, None]

    def compliance(self, stress: np.ndarray) -> np.ndarray:
        return stress / self.modulus[:, None]
