"""Numbers that more than one section quotes, each worked out once from the stored results."""

from __future__ import annotations

import json
import math
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path

import numpy as np
from paperkit import Context, sig

from part7.carburised import BULK_MODULUS, EXPONENT, LAYER_MODULUS, homogeneous_rate
from part8.thin import STIFFER

STRAIGHT, BENDS = "stays straight", "is free to bend"
BEFORE, UNDER = "there before the load", "formed under load"
FORMED = 20000.0
"""The hours in which the layer forms in most of the runs."""
LIFE = 250000.0
"""The hours of service in every run."""
LOADING = 10.0
"""The hours in which the pressure of the tube comes on."""


def thousands(value: float) -> str:
    """A whole number with a space at each thousand, which no line may break at."""
    return f"{value:,.0f}".replace(",", "\N{NO-BREAK SPACE}")


def whole(value: float) -> str:
    """A stress in MPa without decimals, with a true minus sign and no minus zero."""
    size = f"{abs(value):.0f}"
    return f"−{size}" if value < 0 and size != "0" else size


def percent(share: float) -> str:
    return sig(100 * share, 1) if 100 * share < 0.95 else f"{100 * share:.0f}"


def upper(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded up: for "at most"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.ceil(value / unit - 1e-9) * unit, digits)


def lower(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded down: for "at least"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.floor(value / unit + 1e-9) * unit, digits)


def redistribution_time(stress: float) -> float:
    """The hours in which the metal without a layer creeps by its elastic strain at this stress."""
    return stress / (BULK_MODULUS * homogeneous_rate(stress))


@dataclass(frozen=True)
class Facts:
    results: dict
    tube: dict

    def wall(self, tension: float, support: str) -> dict:
        return next(
            row
            for row in self.results["walls"]
            if (row["tension"], row["support"]) == (tension, support)
        )

    def face(self, tension: float, support: str, formed: float) -> dict:
        """The face of the wall whose layer forms in this time."""
        courses = self.wall(tension, support)["courses"]
        return next(row for row in courses if row["formed"] == formed)

    def times_less(self, tension: float, support: str) -> float:
        """How many times less damage the face takes if the layer forms under load."""
        before, under = (self.face(tension, support, f)["damage"] for f in (0.0, FORMED))
        return before / under

    @cached_property
    def all_times_less(self) -> list[float]:
        return [self.times_less(row["tension"], row["support"]) for row in self.results["walls"]]

    @cached_property
    def apart_at_first(self) -> float:
        """The ratio of the two creep rates of the layer when it is new, (E_L / E_B)^n."""
        return STIFFER**EXPONENT

    @cached_property
    def spread_of_courses(self) -> float:
        """The most by which the damage of the straight wall depends on how long the layer takes."""
        found = []
        for row in self.results["walls"]:
            damage = [c["damage"] for c in row["courses"] if c["formed"]]
            found.append(max(damage) / min(damage) - 1)
        return max(found)

    def tube_course(self, formed: float) -> dict:
        return next(row for row in self.tube["courses"] if row["formed"] == formed)

    @cached_property
    def tube_total(self) -> dict:
        return self.tube["properties"]["all four, total form"]

    @cached_property
    def tube_times_less(self) -> float:
        return self.tube_course(0.0)["damage"] / self.tube_course(FORMED)["damage"]

    def tube_pressure(self, formed: float) -> dict:
        return next(row for row in self.tube["pressures"] if row["formed"] == formed)

    def tube_bound(self, formed: float) -> dict:
        return next(row for row in self.tube["bounds"] if row["formed"] == formed)

    def tube_excess(self, formed: float) -> float:
        """The bound for the tube over the worst metal that was found for it."""
        row = self.tube_bound(formed)
        return row["bound"] / row["worst material found"]

    @cached_property
    def tube_flank_stress(self) -> float:
        """The equivalent stress in MPa at the flank when the pressure has come and the layer is
        still plain metal."""
        run = self.tube_course(FORMED)
        return run["stress"][run["hours"].index(LOADING)]

    @cached_property
    def tube_flank_creep(self) -> float:
        """The creep strain of plain metal under this stress for the whole life, over its elastic
        strain."""
        return LIFE / redistribution_time(self.tube_flank_stress)

    @cached_property
    def swelling(self) -> float:
        """The stress in MPa that a swelling of 0.01 % takes from a thin layer that is held in one
        direction."""
        return 1e-4 * LAYER_MODULUS

    @cached_property
    def excess(self) -> list[float]:
        """Every bound for a wall whose layer forms under load, over the worst metal that was found
        for it."""
        known = [row for row in self.results["known course"] if row["formed"]]
        worst = {(row["tension"], row["support"]): row["worst material found"] for row in known}
        return [row["bound"] / row["worst material found"] for row in known] + [
            row["bound"] / worst[row["tension"], row["support"]]
            for row in self.results["any course"]
        ]

    @cached_property
    def least_ratio(self) -> float:
        """Over how many elastic strains the metal must creep before the two layers differ by less
        than a factor of two."""
        thin = self.results["thin layer"]
        ratio = np.divide(thin[BEFORE], thin[UNDER])
        return float(np.interp(-2.0, -ratio, thin["creep without a layer"]))


def facts(paper: Context) -> Facts:
    tube = json.loads(Path(paper.sources.folder, "paper", "tube.json").read_text(encoding="utf-8"))
    return Facts(paper.results, tube)
