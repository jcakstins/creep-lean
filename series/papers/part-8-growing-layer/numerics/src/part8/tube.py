"""The boiler tube with a branch of Part VII, whose layer outside forms while it is under pressure.

The model and its mesh are those of Part VII. The layer there is one sheet of elements, with
integration points at several depths, so the front passes them one after the other."""

from __future__ import annotations

from dataclasses import dataclass, replace
from functools import cached_property, lru_cache
from importlib.resources import files

import numpy as np

from part7.calculix import Model
from part7.carburised import BULK_MODULUS, EXPONENT, LAYER, LAYER_MODULUS, RATE, STRESS
from part7.materials import Band
from part7.one_run import Flow
from part7.regions import FLANK, FLANK_REACH, mean_over
from part7.solid import DEVIATOR, Solid
from part7.yielding import Metal

from .growing import Growing, Path
from .layer import Course, instants, scatter_of
from .solid import Stage

CORNERS = (5 - np.sqrt(5)) / 20, (5 + 3 * np.sqrt(5)) / 20
"""The shares of the corners at an integration point of a quadratic tetrahedron: of three of them,
and of the nearest one."""


@lru_cache(maxsize=1)
def model() -> Model:
    return Model.read(files("part7") / "tube.inp")


@dataclass(frozen=True)
class Tube:
    """The tube under its pressure, with a layer that follows this course. `scatter` are the factors
    either way on the creep rate of the metal and of the finished layer (`scatter_of` between the
    two)."""

    course: Course
    scatter: tuple[float, float] = (1.0, 1.0)
    yields: bool = True

    @property
    def modulus(self) -> float:
        """The largest modulus in MPa."""
        return LAYER_MODULUS if "modulus" in self.course.changed else BULK_MODULUS

    @property
    def strain(self) -> float:
        """The unit of strain. The unit of stress is `STRESS`."""
        return STRESS / self.modulus

    @cached_property
    def finished(self) -> Solid:
        """The tube with the whole layer."""
        layer = model().element_set("LAYER")
        return replace(model().solid, modulus=np.where(layer, 1.0, BULK_MODULUS / self.modulus))

    @cached_property
    def below(self) -> np.ndarray:
        """The depth of each integration point below the surface outside, in mm. A corner of an
        element of the layer lies on that surface, or on the metal below the layer."""
        layer, corners = model().element_set("LAYER"), self.finished.cells[:, :4]
        deep = np.zeros(len(self.finished.nodes))
        deep[np.unique(corners[~layer])] = LAYER
        near, far = CORNERS
        shares = near + (far - near) * np.eye(4)
        return np.where(np.repeat(layer, 4), (deep[corners] @ shares).ravel(), np.inf)

    def question(self, hours: np.ndarray, loads: np.ndarray | float = 1.0) -> Growing:
        """The mean creep damage of the layer at the flank at the last of the `hours`. `loads` is
        the share of the pressure at each of them."""
        times = instants(hours)
        states = [self.course.state(self.below, time) for time in times]
        scatter = [
            scatter_of(self.course.degree(self.below, time), *self.scatter) for time in times
        ]
        solid = self.finished
        whole = solid.at_points(solid.modulus) * self.modulus
        mean = mean_over(model(), FLANK, FLANK_REACH, layer=True)
        return Growing(
            times=hours * RATE / self.strain,
            loads=np.outer(np.broadcast_to(loads, len(hours)), model().load / STRESS),
            bodies=self._stages([state.modulus / whole for state in states]),
            flows=[
                Flow(Band(EXPONENT, factor, state.creep), DEVIATOR, np.sqrt(1.5))
                for factor, state in zip(scatter, states, strict=True)
            ],
            harm=np.array([mean * self.strain / state.ductility for state in states]),
            metals=[Metal(state.limit / STRESS, state.limit / STRESS) for state in states]
            if self.yields
            else None,
        )

    def _stages(self, ratios: list[np.ndarray]) -> list[Stage]:
        """The tube in each step. Steps with the same stiffness share one."""
        stages: list[Stage] = []
        for ratio in ratios:
            if stages and np.array_equal(stages[-1].ratio, ratio):
                stages.append(stages[-1])
            else:
                stages.append(Stage(self.finished, ratio))
        return stages

    def stress_at_flank(self, path: Path) -> np.ndarray:
        """The mean equivalent stress of the layer at the flank at each time, in MPa."""
        solid = self.finished
        weight = solid.volume * mean_over(model(), FLANK, FLANK_REACH, layer=True)
        size = np.sqrt(1.5) * np.linalg.norm(path.stress @ DEVIATOR, axis=-1)
        return STRESS * size @ weight
