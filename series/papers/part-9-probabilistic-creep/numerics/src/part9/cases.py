"""Components of the reference metal of `steel` under steady loads: elastic, with creep along the
mean law, and no yielding. Each case gives the damage at its most stressed point against time."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

import numpy as np

from part7.one_run import OneRun, on_section
from part7.solid import EDGES, Solid, plate_with_hole
from part7.structure import bars, tube

from . import steel
from .component import PointDamage, damage_history, equivalent_stress, metal

MODULUS = 150e3
"""MPa. Assumed for the steel at 593 °C."""

START = 1e-3
"""The first time in h. The stress is taken to change evenly until then."""


@dataclass(frozen=True)
class Case:
    """The analysis of a component, the point in question, and what turns its stresses into MPa."""

    one: OneRun
    unit: float
    point: int

    def stress(self, speed: float = 1.0) -> np.ndarray:
        """The equivalent stress at the point in MPa. The metal creeps `speed` times as fast."""
        return equivalent_stress(self.one, speed)[:, self.point] * self.unit

    def damage(self, speed: float = 1.0) -> PointDamage:
        """The damage at the point, for the life of the reference metal in a test at each stress."""
        history = damage_history(self.one.times, self.stress(speed), steel.mean_life)
        return PointDamage(self.one.times[1:], history)


def times(steps: int, end: float) -> np.ndarray:
    return np.concatenate([[0], np.geomspace(START, end, steps)])


def redistribution_time(stress: float) -> float:
    """The time in h in which a bar of the reference metal under this stress in MPa gathers a creep
    strain equal to its elastic strain (`redistributionTime`)."""
    return stress / MODULUS / (steel.mean_rate(stress) / 100)


def constant_stress(steps: int, end: float, stress: float) -> Case:
    """A bar under a constant stress."""
    return on_bars(bars(np.ones(1)), np.array([stress]), steps, end)


def held_bar(steps: int, end: float, stress: float) -> Case:
    """A bar that is pulled to a stress and then held at that length."""
    grid = times(steps, end)
    held = np.tile([-stress / MODULUS, 0.0], (len(grid), 1))
    law = metal(steel.RATE_EXPONENT, steel.mean_rate(1.0) / 100, MODULUS)
    stiff = bars(np.array([1e-9, 1.0]))
    return Case(on_section(stiff, np.zeros((len(grid), 1)), law, grid, mismatch=held), MODULUS, 0)


def on_bars(structure, load: np.ndarray, steps: int, end: float) -> Case:
    grid = times(steps, end)
    law = metal(steel.RATE_EXPONENT, steel.mean_rate(1.0) / 100, MODULUS)
    loads = np.tile(load / MODULUS, (len(grid), 1))
    return Case(on_section(structure, loads, law, grid), MODULUS, 0)


def tube_wall(steps: int, end: float, pressure: float, rings: int = 20) -> Case:
    """The bore of a long closed tube, twice as wide outside as inside, under internal pressure in
    MPa. The metal is incompressible, so the hoop stress less the radial one does the work on the
    hoop strain. It is `2 / sqrt(3)` times the equivalent stress, with the modulus `4 E / 3`, and
    the hoop creep rate is `sqrt(3) / 2` times the equivalent one."""
    width = 1 / rings
    radius = 1 + width * (np.arange(rings) + 0.5)
    share, modulus = np.sqrt(3) / 2, 4 * MODULUS / 3
    rate = steel.mean_rate(1.0) / 100 * share ** (steel.RATE_EXPONENT + 1)
    grid = times(steps, end)
    loads = np.full((len(grid), 1), pressure / modulus)
    law = metal(steel.RATE_EXPONENT, rate, modulus)
    return Case(
        on_section(tube(radius, np.full(rings, width)), loads, law, grid), share * modulus, 0
    )


def curved_plate(around: int, across: int) -> tuple[Solid, np.ndarray]:
    """The plate of Part VII with quadratic tetrahedra, whose mid-side nodes at the hole lie on the
    circle, and the load of a unit tension on its far edge. A linear triangle of this edge passes
    its load to its three mid-side nodes in equal shares."""
    linear, _ = plate_with_hole(around, across)
    corners = len(linear.nodes)
    sides = np.sort(linear.cells[:, EDGES].reshape(-1, 2), axis=1)
    ends, number = np.unique(sides, axis=0, return_inverse=True)
    middle = linear.nodes[ends].mean(axis=1)
    radius = np.linalg.norm(linear.nodes[ends][..., :2], axis=-1)
    at_hole = np.all(np.isclose(radius, 1), axis=1)
    middle[at_hole, :2] /= np.linalg.norm(middle[at_hole, :2], axis=1, keepdims=True)
    nodes = np.concatenate([linear.nodes, middle])
    cells = np.concatenate([linear.cells, corners + number.reshape(-1, len(EDGES))], axis=1)
    load, far = np.zeros(nodes.size), nodes[:, 1] > nodes[:, 1].max() - 1e-9
    for cell in cells:
        loaded = cell[far[cell]]
        if len(loaded) == 6:
            first, second, third = nodes[loaded[:3]]
            area = np.linalg.norm(np.cross(second - first, third - first)) / 2
            load[3 * loaded[3:] + 1] += area / 3
    held = [3 * np.flatnonzero(nodes[:, axis] < 1e-9) + axis for axis in range(3)]
    free = np.setdiff1d(np.arange(nodes.size), np.concatenate(held))
    return Solid(nodes, cells, free), load[free]


def plate(steps: int, end: float, stress: float, around: int = 12, across: int = 8) -> Case:
    """The edge of the hole in a plate under tension, in three dimensions. Half the width of the
    plate is three radii of the hole. The point is the integration point with the highest elastic
    stress."""
    solid, unit = curved_plate(around, across)
    law = metal(steel.RATE_EXPONENT, steel.mean_rate(1.0) / 100, MODULUS)
    one = solid.one_run(unit * stress / MODULUS, law, times(steps, end))
    first = np.linalg.norm(one.elastic[0] @ one.flow.projector, axis=-1)
    return Case(one, MODULUS, int(np.argmax(first)))


@dataclass(frozen=True)
class Component:
    """A component, its load in MPa, and the reference stress for a unit load."""

    make: Callable[..., Case]
    load: float
    reference: float

    def reference_stress(self, level: float = 1.0) -> float:
        """In MPa, at `level` times the load."""
        return level * self.load * self.reference

    def redistribution_time(self, level: float = 1.0) -> float:
        """In h, at `level` times the load."""
        return redistribution_time(self.reference_stress(level))

    def case(self, steps: int, end: float, *mesh: int, level: float = 1.0) -> Case:
        """The analysis of the component at `level` times its load."""
        return self.make(steps, end, level * self.load, *mesh)


CASES = {
    "constant stress": Component(constant_stress, 120.0, 1.0),
    "tube wall": Component(tube_wall, 75.0, np.sqrt(3) / (2 * np.log(2))),
    "plate with a hole": Component(plate, 70.0, 1.5),
    "held bar": Component(held_bar, 200.0, 1.0),
}
"""The reference stress of the tube and of the plate is the load over the limit load, times the
yield stress. That of the plate is the mean stress in the section through the hole. The bar at
constant strain carries no load, and its first stress stands for it."""
