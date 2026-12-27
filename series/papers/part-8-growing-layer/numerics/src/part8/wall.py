"""A strip of a wall in tension whose face carburises while it creeps, for one creep rate or for
every one in a band."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property

import numpy as np

from part7.carburised import EXPONENT, LAYER_MODULUS, RATE, STRESS
from part7.materials import Band
from part7.one_run import Flow
from part7.yielding import Metal

from .growing import Growing, Path
from .layer import Course, State, instants, scatter_of
from .section import Section

STRAIN = STRESS / LAYER_MODULUS
"""The unit of strain, so that the largest modulus is 1. The unit of stress is `STRESS`."""


@dataclass(frozen=True)
class Strip:
    """A strip of unit width and of this thickness in mm. It stays straight, as the wall of a tube
    does under an axial load, or it is free to bend. Its slices are thin in the layer. `scatter` are
    the factors either way on the creep rate of the metal and of the finished layer (`scatter_of`
    between the two)."""

    course: Course
    tension: float
    straight: bool = True
    thickness: float = 3.0
    slices: tuple[int, int] = (10, 20)
    scatter: tuple[float, float] = (1.0, 1.0)
    yields: bool = False

    @cached_property
    def edges(self) -> np.ndarray:
        layer, below = self.slices
        deep = self.course.depth
        return np.concatenate(
            [np.linspace(0, deep, layer + 1), np.linspace(deep, self.thickness, below + 1)[1:]]
        )

    @property
    def below(self) -> np.ndarray:
        """The middle of each slice, in mm below the face that carburises."""
        return (self.edges[1:] + self.edges[:-1]) / 2

    @property
    def share(self) -> np.ndarray:
        return np.diff(self.edges) / self.thickness

    @property
    def in_layer(self) -> np.ndarray:
        return self.below < self.course.depth

    def section(self, state: State) -> Section:
        modes = [np.ones_like(self.below), 1 - 2 * self.below / self.thickness]
        shapes = np.column_stack(modes[:1] if self.straight else modes)
        return Section(self.share, shapes, state.modulus / LAYER_MODULUS)

    def states(self, hours: np.ndarray) -> list[State]:
        return [self.course.state(self.below, time) for time in instants(hours)]

    def question(self, hours: np.ndarray, where: np.ndarray, loads: np.ndarray | float = 1.0):
        """The mean creep damage of these slices at the last of the `hours`. `loads` is the share of
        the tension at each of them."""
        states = self.states(hours)
        scatter = [
            scatter_of(self.course.degree(self.below, time), *self.scatter)
            for time in instants(hours)
        ]
        load = np.zeros(1 if self.straight else 2)
        load[0] = self.tension / STRESS
        mean = where / (self.share @ where)
        return Growing(
            times=hours * RATE / STRAIN,
            loads=np.outer(np.broadcast_to(loads, len(hours)), load),
            bodies=[self.section(state) for state in states],
            flows=[
                Flow(Band(EXPONENT, factor, state.creep), np.eye(1), 1.0)
                for factor, state in zip(scatter, states, strict=True)
            ],
            harm=np.array([mean * STRAIN / s.ductility for s in states]),
            metals=[Metal(s.limit / STRESS, s.limit / STRESS) for s in states]
            if self.yields
            else None,
        )

    def face(self) -> np.ndarray:
        return (np.arange(len(self.below)) == 0).astype(float)

    def creep(self, path: Path, slice_: int = 0) -> np.ndarray:
        """The creep strain of a slice at each time. The first one is the face."""
        return STRAIN * np.concatenate([[0.0], np.cumsum(path.creep[:, slice_, 0])])
