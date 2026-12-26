"""Structures as points joined by a redistribution matrix (`lean/Part7/Splitting.lean`)."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True)
class Structure:
    """Points with stiffness `weight` (modulus 1, so the share of the area) and the shapes that
    their strains can take: `modes[i, d]` is the strain at point `i` for a unit of displacement
    `d`. Creep strain `c` is taken up as the strain `redistribution @ c`."""

    weight: np.ndarray
    modes: np.ndarray

    @property
    def redistribution(self) -> np.ndarray:
        weighted = self.modes.T * self.weight
        return self.modes @ np.linalg.solve(weighted @ self.modes, weighted)

    @property
    def coupling(self) -> np.ndarray:
        return self.redistribution - np.eye(len(self.weight))

    def elastic_stress(self, load: np.ndarray) -> np.ndarray:
        """The stress without creep under the loads that do work on the displacements."""
        return self.modes @ np.linalg.solve((self.modes.T * self.weight) @ self.modes, load)

    def two_runs_suffice(self, tolerance: float = 1e-12) -> bool:
        """Whether positive directions exist for which creep at one point never unloads another
        (`twoRunsBound_iff`). Points that are coupled fix each other's direction, so following
        the couplings from any point decides it."""
        matrix = self.redistribution
        sign = np.zeros(len(matrix))
        for start in range(len(matrix)):
            if sign[start]:
                continue
            sign[start] = 1.0
            reached = [start]
            for i in reached:
                for j in np.flatnonzero(np.abs(matrix[i]) > tolerance):
                    if not sign[j]:
                        sign[j] = sign[i] * np.sign(matrix[i, j])
                        reached.append(j)
        return bool(np.all(np.outer(sign, sign) * matrix >= -tolerance))


def bars(share: np.ndarray) -> Structure:
    """Bars in parallel that share one strain."""
    return Structure(share, np.ones((len(share), 1)))


def fixed_axis_beam(depth: np.ndarray, share: np.ndarray) -> Structure:
    """A beam section that bends about an axis that cannot move."""
    return Structure(share, depth[:, None])


def section(depth: np.ndarray, share: np.ndarray) -> Structure:
    """A beam section that can stretch and bend."""
    return Structure(share, np.column_stack([np.ones(len(depth)), depth]))


def tube(radius: np.ndarray, width: np.ndarray) -> Structure:
    """A long thick tube of incompressible material under internal pressure, in plane strain. The
    hoop strain at radius `r` is the one displacement over `r**2`, and equilibrium makes the
    integral of (hoop - radial stress) / r the pressure. The stress of a point is that
    difference."""
    return Structure(radius * width, (1 / radius**2)[:, None])
