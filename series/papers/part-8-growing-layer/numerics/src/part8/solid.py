"""A solid in three dimensions whose modulus grows (`part7.solid` has the finished one)."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property

import numpy as np
from scipy.sparse.linalg import LinearOperator, cg

from part7.solid import Solid

ERROR = 1e-10
"""How far the forces may be out of balance, over the forces themselves."""


@dataclass(frozen=True)
class Stage:
    """The solid at one instant. The modulus of each point is `ratio` times that in the `finished`
    solid, and Poisson's ratio is the same.

    The equations are solved by conjugate gradients with the factors of the finished solid. No ratio
    is below that of the metal to the layer, about 3/4, so each round takes the error down by more
    than ten, and one set of factors serves every instant."""

    finished: Solid
    ratio: np.ndarray

    @property
    def weight(self) -> np.ndarray:
        return self.finished.volume

    @cached_property
    def stiffness(self) -> np.ndarray:
        solid = self.finished
        return self.ratio * solid.at_points(solid.modulus) / (1 + solid.at_points(solid.poisson))

    @cached_property
    def _is_finished(self) -> bool:
        return bool(np.all(self.ratio == 1))

    def _stress(self, displacements: np.ndarray, strain: np.ndarray | float = 0.0) -> np.ndarray:
        return self.ratio[:, None] * self.finished.stress(displacements, strain)

    def displacements(self, load: np.ndarray) -> np.ndarray:
        """The elastic displacements under this load."""
        solid = self.finished
        if self._is_finished or not load.any():
            return solid.displacements(load)
        size = (len(load), len(load))
        found, failed = cg(
            LinearOperator(size, matvec=lambda moved: solid.forces(self._stress(moved))),
            load,
            rtol=ERROR,
            maxiter=50,
            M=LinearOperator(size, matvec=solid.displacements),
        )
        if failed:
            raise RuntimeError("the conjugate gradients did not converge")
        return found

    def loaded(self, load: np.ndarray) -> np.ndarray:
        return self._stress(self.displacements(load))

    def relax(self, strain: np.ndarray) -> np.ndarray:
        pull = self.finished.forces(self.ratio[:, None] * self.finished.hooke(strain))
        return self._stress(self.displacements(pull), strain)

    def compliance(self, stress: np.ndarray) -> np.ndarray:
        return self.finished.compliance(stress) / self.ratio[:, None]
