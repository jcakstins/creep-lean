"""The hard layer of carburised Type 316H steel, whose properties come while it forms.

The properties of the metal and of the finished layer are those of Part VII, from J. Cakstins' PhD
thesis (University of Manchester, 2020)."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import NamedTuple

import numpy as np

from part7.carburised import (
    BULK_DUCTILITY,
    BULK_MODULUS,
    BULK_YIELD,
    LAYER,
    LAYER_DUCTILITY,
    LAYER_MODULUS,
    LAYER_SLOWER,
    LAYER_YIELD,
)

ALL = frozenset({"modulus", "yield stress", "creep rate", "ductility"})
"""The properties that carburisation changes."""


class State(NamedTuple):
    """The properties at each point: the modulus and the yield stress in MPa, the creep rate over
    that of the metal, and the ductility."""

    modulus: np.ndarray
    limit: np.ndarray
    creep: np.ndarray
    ductility: np.ndarray


@dataclass(frozen=True)
class Course:
    """How the layer forms: its depth grows with the square root of time, to `depth` in mm after
    `formed` hours, and then stays. With `formed` zero the metal is carburised before it is loaded.
    `front` is the depth over which the hardness changes, in mm, `changed` are the properties that
    change, and `begins` is the time when the layer begins to form."""

    formed: float
    depth: float = LAYER
    front: float = 0.05
    changed: frozenset[str] = field(default=ALL)
    begins: float = 0.0

    def reached(self, hours: float) -> float:
        """The depth of the layer at this time."""
        since = max(hours - self.begins, 0.0)
        if since >= self.formed:
            return self.depth
        return self.depth * float(np.sqrt(since / self.formed))

    def degree(self, below: np.ndarray, hours: float) -> np.ndarray:
        """How far the metal has turned into that of the layer, from 0 to 1, at these depths below
        the surface in mm. The front starts at the surface, and has passed the whole of the layer
        after `formed` hours."""
        front = self.reached(hours) * (1 + self.front / self.depth)
        return np.clip((front - below) / self.front, 0, 1) * (below < self.depth)

    def state(self, below: np.ndarray, hours: float) -> State:
        """The properties at this time. The creep rate falls by equal factors for equal steps of the
        degree, and the rest changes in proportion to it."""
        degree = self.degree(below, hours)

        def between(name: str, metal: float, layer: float) -> np.ndarray:
            return metal + (layer - metal) * degree * (name in self.changed)

        return State(
            between("modulus", BULK_MODULUS, LAYER_MODULUS),
            between("yield stress", BULK_YIELD, LAYER_YIELD),
            LAYER_SLOWER ** -between("creep rate", 0.0, 1.0),
            between("ductility", BULK_DUCTILITY, LAYER_DUCTILITY),
        )


def scatter_of(degree: np.ndarray, metal: float, layer: float) -> np.ndarray:
    """The factor either way on the creep rate where the metal has turned into that of the layer to
    this degree. It is `metal` before the change and `layer` after it, and goes from one to the
    other by equal factors, as the creep rate does. So with `layer` = `LAYER_SLOWER` * `metal` the
    fastest creep rate stays that of the fastest metal."""
    return metal * (layer / metal) ** degree


def hours_of(course: Course, life: float, growing: int = 24, after: int = 24) -> np.ndarray:
    """The ends of the time steps: `growing` while the layer forms, in which it grows by equal
    depths, and `after` until the end of `life`, which are shorter at the start of the load and
    after each change."""
    if not course.formed:
        return life * np.linspace(0, 1, growing + after + 1) ** 3
    end = min(course.formed, life)
    grown = np.linspace(0, np.sqrt(end / course.formed), growing + 1) ** 2 * course.formed
    if end == life:
        return grown
    return np.concatenate([grown, end + (life - end) * np.linspace(0, 1, after + 1)[1:] ** 2])


def instants(hours: np.ndarray) -> np.ndarray:
    """The time in each step whose properties stand for the step: its middle, on the scale of the
    depth of the layer. The first step has the properties at the time when the load comes."""
    middle = ((np.sqrt(hours[1:]) + np.sqrt(hours[:-1])) / 2) ** 2
    return np.concatenate([hours[:1], middle[1:]])
