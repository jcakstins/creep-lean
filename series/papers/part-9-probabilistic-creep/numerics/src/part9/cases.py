"""Components of the reference metal of `steel` under steady loads: elastic, with creep along the
mean law, and no yielding. Each case gives the damage at its most stressed point against time."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

import numpy as np

from part7.one_run import OneRun, on_section
from part7.solid import plate_with_hole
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


def constant_stress(steps: int, end: float, stress: float = 120.0) -> Case:
    """A bar under a constant stress."""
    return on_bars(bars(np.ones(1)), np.array([stress]), steps, end)


def held_bar(steps: int, end: float, stress: float = 200.0) -> Case:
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


def tube_wall(steps: int, end: float, rings: int = 20, pressure: float = 75.0) -> Case:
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


def plate(steps: int, end: float, around: int = 8, across: int = 5, stress: float = 90.0) -> Case:
    """The edge of the hole in a plate under tension, in three dimensions. Half the width of the
    plate is three radii of the hole."""
    solid, unit = plate_with_hole(around, across)
    law = metal(steel.RATE_EXPONENT, steel.mean_rate(1.0) / 100, MODULUS)
    one = solid.one_run(unit * stress / MODULUS, law, times(steps, end))
    first = np.linalg.norm(one.elastic[0] @ one.flow.projector, axis=-1)
    return Case(one, MODULUS, int(np.argmax(first)))


CASES: dict[str, Callable[..., Case]] = {
    "constant stress": constant_stress,
    "tube wall": tube_wall,
    "plate with a hole": plate,
    "held bar": held_bar,
}
