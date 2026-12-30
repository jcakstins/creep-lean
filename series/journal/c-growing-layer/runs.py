"""Solutions for the wall and the branched tube that the technical paper does not have. They go into
runs.json next to this file. Each group replaces its own results there and keeps the others.

uv run --locked python c-growing-layer/runs.py walls   # wall, three moduli of the layer, seconds
uv run --locked python c-growing-layer/runs.py upper   # tube, no layer, upper limit of the rate
uv run --locked python c-growing-layer/runs.py fronts  # tube, wider fronts
uv run --locked python c-growing-layer/runs.py tubes   # tube, two more moduli of the layer

The models, the mesh and the solver are those of the technical paper. A solution of the tube takes
5 to 15 minutes on one core and 2 GB.
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass, replace
from importlib import import_module
from pathlib import Path
from types import ModuleType

import numpy as np

from part2.carburised_316h import LAYER_MODULUS_RANGE
from part7 import carburised as c
from part8.layer import Course, State, hours_of
from part8.tube import Tube
from part8.wall import Strip

TARGET = Path(__file__).with_suffix(".json")
PAPER = Path(__file__).resolve().parents[2] / "papers/part-8-growing-layer/paper"
LIFE = 250000.0  # hours
FORMED = 20000.0  # hours
TENSIONS = (80.0, 100.0, 120.0)  # MPa
MODULI = (LAYER_MODULUS_RANGE[0], c.LAYER_MODULUS, LAYER_MODULUS_RANGE[1])
FRONTS = (0.05, 0.1, 0.25)  # mm: that of the technical paper, twice as wide, and the whole layer


@dataclass(frozen=True)
class OtherCourse(Course):
    """The course of a layer whose modulus is not that of the technical paper. In MPa."""

    modulus: float = c.LAYER_MODULUS

    def state(self, below: np.ndarray, hours: float) -> State:
        rise = (self.modulus - c.BULK_MODULUS) * self.degree(below, hours)
        return super().state(below, hours)._replace(modulus=c.BULK_MODULUS + rise)


@dataclass(frozen=True)
class OtherTube(Tube):
    """The tube with such a layer."""

    @property
    def modulus(self) -> float:
        return self.course.modulus


def study() -> ModuleType:
    """The study of the tube of the technical paper, for its courses and time steps."""
    sys.path.append(str(PAPER))
    return import_module("tube")


def solved(tube: Tube, faster: float = 1.0) -> float:
    """The mean damage of the layer at the flank after 250 000 h. The creep rate enters only as a
    product with the time, so that more time stands for a `faster` creep."""
    hours, share = study().times(tube.course)
    question = tube.question(faster * hours, share)
    return question.value(question.forward())


def upper() -> dict[str, float]:
    """The creep strain of the tube without a layer at the flank, over the ductility of the layer,
    for the upper limit of the creep rate."""
    tube = Tube(study().course(FORMED, frozenset()))
    damage = solved(tube, c.SCATTER)
    return {"faster": c.SCATTER, "simplified": damage * c.BULK_DUCTILITY / c.LAYER_DUCTILITY}


def fronts() -> list[dict[str, float]]:
    """The damage of the layer formed under load for each width of the front in mm."""
    usual = study().course(FORMED)
    return [{"front": w, "damage": solved(Tube(replace(usual, front=w)))} for w in FRONTS]


def tubes() -> list[dict[str, float]]:
    """The damage of the pre-carburised layer and of the one formed under load, for the ends of the
    reported range of the modulus."""
    rows = []
    for modulus in LAYER_MODULUS_RANGE:
        for formed in (0.0, FORMED):
            begins = study().course(formed).begins
            tube = OtherTube(OtherCourse(formed, begins=begins, modulus=modulus))
            rows.append({"modulus": modulus, "formed": formed, "damage": solved(tube)})
            print(rows[-1], flush=True)
    return rows


def wall(modulus: float, tension: float, straight: bool, formed: float) -> float:
    """The damage at the surface of the flat wall after 250 000 h."""
    strip = Strip(OtherCourse(formed, modulus=modulus), tension, straight)
    question = strip.question(hours_of(strip.course, LIFE), strip.face())
    return question.value(question.forward())


def walls() -> list[dict[str, float | bool]]:
    """The two damages of the wall for each modulus, support and mean stress."""
    return [
        {
            "modulus": modulus,
            "straight": straight,
            "tension": tension,
            "pre-carburised": wall(modulus, tension, straight, 0.0),
            "formed under load": wall(modulus, tension, straight, FORMED),
        }
        for modulus in MODULI
        for straight in (True, False)
        for tension in TENSIONS
    ]


GROUPS = {"walls": walls, "upper": upper, "fronts": fronts, "tubes": tubes}


def main(name: str) -> None:
    fresh = GROUPS[name]()
    found = json.loads(TARGET.read_text("utf-8")) if TARGET.exists() else {}
    found[name] = fresh
    TARGET.write_text(json.dumps(found, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {name} into {TARGET.name}")


if __name__ == "__main__":
    main(*sys.argv[1:])
