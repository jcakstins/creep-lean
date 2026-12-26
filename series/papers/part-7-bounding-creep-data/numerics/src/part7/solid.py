"""Solids in three dimensions, meshed with tetrahedra (`lean/Part7/Tensor.lean`). Each element has
its own modulus and Poisson's ratio, so a solid may have layers or welds. Stresses are in units of
the largest modulus.

Tensors are lists of six numbers whose plain product is the power: the three normal components, then
the shears yz, xz and xy times the square root of 2."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import SuperLU, splu

from .materials import Band
from .one_run import Flow, OneRun

UNIT = np.array([1.0, 1, 1, 0, 0, 0])
DEVIATOR = np.eye(6) - np.outer(UNIT, UNIT) / 3
EDGES = ((0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3))
"""The corners that each mid-side node of a quadratic tetrahedron lies between, as in CalculiX."""

YIELD_ERROR = 1e-3
"""How far a stress may lie from the yield surface, as a share of the yield stress."""

MOST_CORRECTIONS = 500


def _places(nodes_of_cell: int) -> np.ndarray:
    """The integration points, by their shares of the corners. A linear tetrahedron has one, a
    quadratic one four, each with the same share of the volume."""
    if nodes_of_cell == 4:
        return np.full((1, 4), 0.25)
    near, far = (5 - np.sqrt(5)) / 20, (5 + 3 * np.sqrt(5)) / 20
    return np.full((4, 4), near) + (far - near) * np.eye(4)


def _slopes(nodes_of_cell: int) -> np.ndarray:
    """The derivatives of the shape functions, by integration point, node and direction, in the
    coordinates of the tetrahedron with the corners 0, e1, e2 and e3."""
    corner = np.array([[-1.0, -1, -1], [1, 0, 0], [0, 1, 0], [0, 0, 1]])
    if nodes_of_cell == 4:
        return corner[None]
    slopes = []
    for place in _places(nodes_of_cell):
        middle = [4 * (place[a] * corner[b] + place[b] * corner[a]) for a, b in EDGES]
        slopes.append([*((4 * place - 1)[:, None] * corner), *middle])
    return np.array(slopes)


@dataclass(frozen=True)
class Solid:
    """Nodes, tetrahedra of 4 or 10 nodes, and the displacements (3 for each node) that no support
    holds. Poisson's ratio and the modulus are one number for all elements or one for each, and the
    largest modulus is 1."""

    nodes: np.ndarray
    cells: np.ndarray
    free: np.ndarray
    poisson: float | np.ndarray = 0.3
    modulus: float | np.ndarray = 1.0

    def __post_init__(self) -> None:
        if np.max(self.modulus) != 1:
            raise ValueError("the largest modulus must be 1, the unit of the stresses")

    @cached_property
    def _jacobian(self) -> np.ndarray:
        return np.einsum(
            "gni,cnj->cgij", _slopes(self.cells.shape[1]), self.nodes[self.cells]
        ).reshape(-1, 3, 3)

    @cached_property
    def volume(self) -> np.ndarray:
        """The volume that each integration point stands for."""
        points = len(self._jacobian) // len(self.cells)
        volume = np.linalg.det(self._jacobian) / 6 / points
        if volume.min() <= 0:
            cell = np.argmin(volume) // points
            raise ValueError(f"element {cell} is flat, or its corners are in the wrong order")
        return volume

    @cached_property
    def points(self) -> np.ndarray:
        """Where the integration points are."""
        shape = share = _places(self.cells.shape[1])
        if self.cells.shape[1] == 10:
            middle = [4 * share[:, a] * share[:, b] for a, b in EDGES]
            shape = np.concatenate([share * (2 * share - 1), np.transpose(middle)], axis=1)
        return np.einsum("gn,cnj->cgj", shape, self.nodes[self.cells]).reshape(-1, 3)

    @cached_property
    def strain(self) -> csr_matrix:
        """The strain-displacement matrix, with six rows for each integration point."""
        slopes = _slopes(self.cells.shape[1])
        inverse = np.linalg.inv(self._jacobian).reshape(len(self.cells), -1, 3, 3)
        by = np.einsum("cgij,gnj->cgni", inverse, slopes)
        first = 6 * np.arange(self.volume.size).reshape(*by.shape[:2], 1)
        half, rows, columns, values = np.sqrt(0.5), [], [], []
        for row, axis, slope, factor in (
            *((0, 0, 0, 1), (1, 1, 1, 1), (2, 2, 2, 1), (3, 1, 2, half), (3, 2, 1, half)),
            *((4, 0, 2, half), (4, 2, 0, half), (5, 0, 1, half), (5, 1, 0, half)),
        ):
            rows.append(np.broadcast_to(first + row, by.shape[:3]))
            columns.append(np.broadcast_to(3 * self.cells[:, None] + axis, by.shape[:3]))
            values.append(factor * by[..., slope])
        place = (np.ravel(rows), np.ravel(columns))
        shape = (6 * self.volume.size, self.nodes.size)
        return csr_matrix((np.ravel(values), place), shape)[:, self.free]

    def at_points(self, of_cells: float | np.ndarray) -> np.ndarray:
        """The value at each integration point of what is given for each element."""
        points = self.volume.size // len(self.cells)
        return np.repeat(np.broadcast_to(of_cells, len(self.cells)), points)

    @cached_property
    def _elastic(self) -> tuple[np.ndarray, np.ndarray]:
        """The modulus and Poisson's ratio at each point, as columns."""
        return self.at_points(self.modulus)[:, None], self.at_points(self.poisson)[:, None]

    def hooke(self, strain: np.ndarray) -> np.ndarray:
        """The stress of these elastic strains at all points."""
        modulus, nu = self._elastic
        volumetric = strain @ UNIT[:, None] * UNIT
        return modulus / (1 + nu) * (strain + nu / (1 - 2 * nu) * volumetric)

    def compliance(self, stress: np.ndarray) -> np.ndarray:
        """The elastic strain of these stresses at all points."""
        modulus, nu = self._elastic
        return ((1 + nu) * stress - nu * (stress @ UNIT[:, None]) * UNIT) / modulus

    @cached_property
    def _factors(self) -> SuperLU:
        size = self.volume.size
        blocks = self.hooke(np.broadcast_to(np.eye(6)[:, None], (6, size, 6))).swapaxes(0, 1)
        entries = (self.volume[:, None, None] * blocks).ravel()
        rows = np.repeat(np.arange(6 * size), 6)
        columns = (6 * np.arange(size)[:, None, None] + np.tile(np.arange(6), (6, 1))).ravel()
        hooke = csr_matrix((entries, (rows, columns)))
        stiff = (self.strain.T @ hooke @ self.strain).tocsc()
        return splu(stiff, permc_spec="MMD_AT_PLUS_A", options={"SymmetricMode": True})

    def forces(self, stress: np.ndarray) -> np.ndarray:
        """The loads that the stresses at all points balance. A first axis, for example time, stays
        in front."""
        weighted = self.volume[:, None] * stress
        return (self.strain.T @ weighted.reshape(-1, self.strain.shape[0]).T).T.reshape(
            *stress.shape[:-2], -1
        )

    def displacements(self, load: np.ndarray) -> np.ndarray:
        """The elastic displacements under these loads."""
        return self._factors.solve(np.atleast_2d(load).T).T.reshape(load.shape)

    def stress(self, displacements: np.ndarray, creep: np.ndarray | float = 0.0) -> np.ndarray:
        """The stress at each point from the displacements and the creep strains."""
        flat = np.atleast_2d(displacements).T
        strain = (self.strain @ flat).T.reshape(*displacements.shape[:-1], -1, 6)
        return self.hooke(strain - creep)

    def relax(self, creep: np.ndarray) -> np.ndarray:
        """The stresses that creep strains leave without load."""
        return self.stress(self.displacements(self.forces(self.hooke(creep))), creep)

    def plastic(self, stress: np.ndarray, yields: float | np.ndarray, parts: int = 8) -> np.ndarray:
        """The plastic strain after the load has grown to its full size in `parts` equal steps, when
        its elastic stress is `stress` and each point yields at the von Mises stress `yields` and
        does not harden. This is Prandtl and Reuss's law by backward Euler.

        In each step the plastic strain makes the elastic energy plus the plastic work least. The
        iteration goes down that energy with 1.6 times the longest step that never overshoots, twice
        that length being the limit, so it ends unless the load is more than the solid can carry."""
        modulus, nu = self._elastic
        soft, limit = 1.6 * (1 + nu) / modulus, np.sqrt(2 / 3) * self._at_all_points(yields)
        strain = np.zeros_like(stress)
        for share in np.arange(1, parts + 1) / parts:
            before = strain
            for _ in range(MOST_CORRECTIONS):
                pushed = (share * stress + self.relax(strain)) @ DEVIATOR + (strain - before) / soft
                size = np.maximum(np.linalg.norm(pushed, axis=1, keepdims=True), 1e-300)
                last, strain = strain, before + soft * np.maximum(1 - limit / size, 0) * pushed
                if np.all(np.abs(strain - last) <= YIELD_ERROR * soft * limit):
                    break
            else:
                raise ValueError("the load is more than the solid can carry")
        return strain

    def _at_all_points(self, value: float | np.ndarray) -> np.ndarray:
        return np.broadcast_to(value, self.volume.shape)[:, None]

    def mean_strain(self, where: np.ndarray, along: np.ndarray) -> np.ndarray:
        """The displacements that make up the mean strain with the weights `where`, one for each
        point, along the unit vectors `along`, one or one for each point.

        A bound needs such a mean over a region. The strain or the movement of a single point has a
        unit load that a finer mesh concentrates without end, and the bound grows with it."""
        x, y, z = np.broadcast_to(along, (self.volume.size, 3)).T
        root = np.sqrt(2)
        direction = np.stack([x * x, y * y, z * z, root * y * z, root * x * z, root * x * y], 1)
        share = self.volume * where / (self.volume @ where)
        return self.strain.T @ (share[:, None] * direction).ravel()

    def one_run(
        self,
        load: np.ndarray,
        band: Band,
        times: np.ndarray,
        *,
        direction: np.ndarray | None = None,
        harm: np.ndarray | None = None,
        yields: float | np.ndarray = np.inf,
    ) -> OneRun:
        """The question for any von Mises material in the band under a steady load: the displacement
        `direction @ u`, or the creep damage with `harm` for each point. With `yields` the runs
        start from the plastic strain that the load leaves in a metal with this yield stress."""
        direction = np.zeros(len(self.free)) if direction is None else direction
        moved = self.displacements(load)
        elastic = self.stress(moved)
        return OneRun(
            flow=Flow(band, DEVIATOR, np.sqrt(1.5)),
            weight=self.volume,
            relax=self.relax,
            elastic=np.broadcast_to(elastic, (len(times), *elastic.shape)),
            times=times,
            unit=self.stress(self.displacements(direction)),
            elastic_value=float(direction @ moved),
            harm=np.zeros(self.volume.size) if harm is None else harm,
            start=self.plastic(elastic, yields),
        )

    def mean(self, where: np.ndarray) -> np.ndarray:
        """The `harm` of `one_run` that asks for the mean accumulated creep strain with these
        weights. Over the ductility at each point it asks for the mean creep damage."""
        return where / (self.volume @ where)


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
    paths = ((1, 2), (2, 3), (3, 7), (7, 4), (4, 5), (5, 1))  # six tetrahedra around a diagonal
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


def hoop_strain(solid: Solid) -> np.ndarray:
    """The displacements that make up the mean strain along the load within half a radius of the
    side of the hole in `plate_with_hole`, where the stress is highest."""
    x, y, _ = solid.points.T
    return solid.mean_strain(np.hypot(x - 1, y) < 0.5, np.array([0.0, 1, 0]))
