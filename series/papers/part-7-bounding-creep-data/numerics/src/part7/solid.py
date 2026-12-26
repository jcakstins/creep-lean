"""Solids in three dimensions, meshed with tetrahedra, in von Mises creep, and the one-run bound for
them (`lean/Part7/Tensor.lean`). The modulus is 1.

Tensors are lists of six numbers whose plain product is the power: the three normal components, then
the three shears times the square root of 2."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property

import numpy as np

from .materials import Band

UNIT = np.array([1.0, 1, 1, 0, 0, 0])
DEVIATOR = np.eye(6) - np.outer(UNIT, UNIT) / 3


@dataclass(frozen=True)
class Solid:
    """Nodes, tetrahedra, and the displacements (3 for each node) that no support holds."""

    nodes: np.ndarray
    cells: np.ndarray
    free: np.ndarray
    poisson: float = 0.3

    @cached_property
    def volume(self) -> np.ndarray:
        corners = self.nodes[self.cells]
        return np.abs(np.linalg.det(corners[:, 1:] - corners[:, :1])) / 6

    @cached_property
    def strain(self) -> np.ndarray:
        """The strain-displacement matrix of each cell."""
        ones = np.ones((*self.cells.shape, 1))
        shape = np.linalg.inv(np.concatenate([ones, self.nodes[self.cells]], axis=2))[:, 1:]
        matrix = np.zeros((len(self.cells), 6, self.nodes.size))
        cell, half = np.arange(len(self.cells)), np.sqrt(0.5)
        for corner in range(4):
            x, y, z = (3 * self.cells[:, corner] + axis for axis in range(3))
            by_x, by_y, by_z = shape[:, :, corner].T
            matrix[cell, 0, x], matrix[cell, 1, y], matrix[cell, 2, z] = by_x, by_y, by_z
            matrix[cell, 3, y], matrix[cell, 3, z] = half * by_z, half * by_y
            matrix[cell, 4, x], matrix[cell, 4, z] = half * by_z, half * by_x
            matrix[cell, 5, x], matrix[cell, 5, y] = half * by_y, half * by_x
        return matrix[:, :, self.free]

    @cached_property
    def hooke(self) -> np.ndarray:
        nu = self.poisson
        return np.eye(6) / (1 + nu) + nu / (1 + nu) / (1 - 2 * nu) * np.outer(UNIT, UNIT)

    @cached_property
    def flexibility(self) -> np.ndarray:
        """The inverse of the stiffness matrix."""
        stiff = np.einsum("e,eki,kl,elj->ij", self.volume, self.strain, self.hooke, self.strain)
        return np.linalg.inv(stiff)

    @cached_property
    def taken_up(self) -> np.ndarray:
        """The displacements for a unit of each component of creep strain in each cell."""
        load = np.einsum("e,eki,kl->iel", self.volume, self.strain, self.hooke)
        return np.tensordot(self.flexibility, load, 1)

    def displacements(self, load: np.ndarray, creep: np.ndarray) -> np.ndarray:
        return self.flexibility @ load + np.tensordot(self.taken_up, creep, 2)

    def stress(self, load: np.ndarray, creep: np.ndarray) -> np.ndarray:
        return (self.strain @ self.displacements(load, creep) - creep) @ self.hooke

    def history(
        self, load: np.ndarray, band: Band, multiplier: np.ndarray, times: np.ndarray, parts: int
    ) -> np.ndarray:
        """The creep strain at each time of the material whose rate in each cell is a multiple of
        the middle of the band, by Runge-Kutta steps, `parts` of them between two times."""

        def rate(creep: np.ndarray) -> np.ndarray:
            deviator = self.stress(load, creep) @ DEVIATOR
            mises = np.sqrt(1.5) * np.linalg.norm(deviator, axis=1)
            return (1.5 * multiplier * mises ** (band.exponent - 1))[:, None] * deviator

        creep = [np.zeros((len(self.cells), 6))]
        with np.errstate(over="raise", invalid="raise"):  # steps too long for the stress
            for step in np.diff(times) / parts:
                now = creep[-1]
                for _ in range(parts):
                    first = rate(now)
                    second = rate(now + step / 2 * first)
                    third = rate(now + step / 2 * second)
                    fourth = rate(now + step * third)
                    now = now + step / 6 * (first + 2 * second + 2 * third + fourth)
                creep.append(now)
        return np.array(creep)

    def bound(
        self,
        load: np.ndarray,
        direction: np.ndarray,
        band: Band,
        times: np.ndarray,
        extra: float,
        creep: np.ndarray,
    ) -> float:
        """The bound of K5 on `direction @ u` at the last time, from the trial with this `creep`
        strain under the steady `load` plus `extra` times the direction."""
        steps = np.diff(times)
        rate = np.diff(creep, axis=0) / steps[:, None, None]
        stress = np.array([self.stress(load + extra * direction, now) for now in creep])
        gaps = (mises_gap(band, stress[:-1], rate) + mises_gap(band, stress[1:], rate)) / 2
        return float(
            direction @ self.displacements(load, creep[-1]) + steps @ gaps @ self.volume / extra
        )


def mises_gap(band: Band, stress: np.ndarray, rate: np.ndarray) -> np.ndarray:
    """The gap of K3: the most that `|y dev(stress) + p rate| - p y` can be less the power, for the
    size `p` of a deviator and the size `y` of its creep rate in the band. That is convex in `y`, so
    only the edges of the band matter. The search over `p` narrows three times."""
    deviator = stress @ DEVIATOR
    own, cross = np.sum(deviator**2, -1), np.sum(deviator * rate, -1)
    other, n = np.sum(rate**2, -1), band.exponent
    best = np.full(own.shape, -np.inf)
    for factor in (band.factor, 1 / band.factor):
        a = factor * 1.5 ** ((n + 1) / 2)
        reach = 2 * np.maximum(np.sqrt(own), (np.sqrt(other) / a) ** (1 / n))
        low, high = np.zeros_like(reach), reach
        for _ in range(3):
            p = low[..., None] + (high - low)[..., None] * np.linspace(0, 1, 33)
            y = a * p**n
            size = y**2 * own[..., None] + p**2 * other[..., None] + 2 * y * p * cross[..., None]
            value = np.sqrt(np.maximum(size, 0)) - p * y
            found = np.argmax(value, axis=-1)[..., None]
            best = np.maximum(best, np.take_along_axis(value, found, -1)[..., 0] - cross)
            centre, width = np.take_along_axis(p, found, -1)[..., 0], (high - low) / 32
            low, high = np.maximum(centre - width, 0), centre + width
    return best


def plate_with_hole(around: int, across: int) -> tuple[Solid, np.ndarray]:
    """A quarter of a square plate, half its width 3 times the radius of its hole, and the load of
    a unit tension on its far edge."""
    angle = np.pi / 2 * np.arange(around + 1) / around
    circle = np.stack([np.cos(angle), np.sin(angle)], axis=1)
    square = 3 * circle / np.abs(circle).max(axis=1, keepdims=True)
    share = ((np.arange(across + 1) / across) ** 1.5)[:, None, None]
    flat = ((1 - share) * circle + share * square)[:, :, None, :] * np.ones((1, 1, 2, 1))
    height = np.broadcast_to([[0.0], [0.4]], (*flat.shape[:-1], 1))
    nodes = np.concatenate([flat, height], axis=-1).reshape(-1, 3)
    number = np.arange(len(nodes)).reshape(across + 1, around + 1, 2)
    paths = ((1, 2), (3, 2), (3, 7), (4, 7), (4, 5), (1, 5))  # six tetrahedra around a diagonal
    cells = []
    for i in range(across):
        for j in range(around):
            low, high = (number[[i, i + 1, i + 1, i], [j, j, j + 1, j + 1], k] for k in (0, 1))
            box = np.concatenate([low, high])
            cells += [[box[0], box[a], box[b], box[6]] for a, b in paths]
    cells = np.array(cells)
    held = [3 * np.flatnonzero(nodes[:, axis] < 1e-9) + axis for axis in range(3)]
    free = np.setdiff1d(np.arange(nodes.size), np.concatenate(held))
    load = np.zeros(nodes.size)
    for cell in cells:
        edge = cell[nodes[cell, 1] > 3 - 1e-9]
        if len(edge) == 3:
            sides = nodes[edge[1:]] - nodes[edge[0]]
            load[3 * edge + 1] += np.linalg.norm(np.cross(*sides)) / 6
    return Solid(nodes, cells, free), load[free]
