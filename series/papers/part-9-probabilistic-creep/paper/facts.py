"""Numbers that more than one section quotes, each worked out once from the stored results."""

from __future__ import annotations

import math
from dataclasses import dataclass
from functools import cached_property

import numpy as np
from paperkit import Context, sig

from part9 import steel

CONSTANT, TUBE, PLATE, HELD = "constant stress", "tube wall", "plate with a hole", "held bar"
NAMES = {
    CONSTANT: "Bar under constant stress",
    TUBE: "Bore of a tube under internal pressure",
    PLATE: "Edge of a hole in a plate",
    HELD: "Bar under constant strain",
}
"""The four components, in the order of the study."""


def thousands(value: float) -> str:
    """A whole number with a space at each thousand, which no line may break at."""
    return f"{value:,.0f}".replace(",", "\N{NO-BREAK SPACE}")


def percent(share: float, digits: int = 2) -> str:
    """A share in per cent, "0" if it is none."""
    return "0" if share == 0 else sig(100 * share, digits)


def upper(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded up: for "at most"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.ceil(value / unit - 1e-9) * unit, digits)


def lower(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded down: for "at least"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.floor(value / unit + 1e-9) * unit, digits)


@dataclass(frozen=True)
class Facts:
    results: dict

    def component(self, name: str) -> dict:
        return self.results["components"][name]

    def scatter(self, name: str, at: float = 1.0) -> dict:
        """The scatter of the damage at this time over the redistribution time."""
        rows = self.results["scatter of casts"][name]
        return next(row for row in rows if row["relative time"] == at)

    @property
    def relative_times(self) -> list[float]:
        return [row["relative time"] for row in self.results["scatter of casts"][TUBE]]

    @property
    def in_calculix(self) -> dict:
        """The plate of every cast in CalculiX, at the load of the study."""
        return self.results["casts in calculix"][0]

    def deviation_in_calculix(self, at: float) -> float:
        """The scatter from CalculiX at this time over the redistribution time."""
        times = np.array(self.in_calculix["relative times in calculix"])
        return self.in_calculix["deviations in calculix"][int(np.argmin(np.abs(times - at)))]

    def link(self, name: str, time: float) -> dict:
        return next(row for row in self.results["links"][name] if row["time"] == time)

    @property
    def one(self) -> dict:
        """The test of the single strength."""
        return self.results["tests"]["one strength"]

    @cached_property
    def least_weight(self) -> float:
        """The weight at which one strength gives no scatter."""
        return 1 - steel.LIFE_EXPONENT / steel.RATE_EXPONENT

    def deviation(self, weight: np.ndarray | float, of: str = "casts") -> np.ndarray:
        """The scatter of the damage for each weight of the life, from that of the tests."""
        r = self.results[of]
        life, ductility = r["deviation of life"], r["deviation of ductility"]
        both = r["correlation"] * life * ductility
        rest = 1 - np.asarray(weight)
        return np.sqrt((weight * life) ** 2 + (rest * ductility) ** 2 + 2 * weight * rest * both)

    def deviation_of_strength(self, weight: np.ndarray | float) -> np.ndarray:
        """The same if each cast has one strength."""
        slope = steel.RATE_EXPONENT * (1 - np.asarray(weight)) - steel.LIFE_EXPONENT
        return np.abs(slope) * self.one["deviation of strength"]

    def reduction(self, name: str, at: float = 1.0) -> float:
        """The scatter of the creep test over that of the damage in a component."""
        return self.results["casts"]["deviation of life"] / self.scatter(name, at)["deviation"]

    def formula_errors(self, at: float) -> list[float]:
        """How far the scatter from the weights is from that of the casts, by component."""
        rows = [self.scatter(name, at) for name in (TUBE, PLATE, HELD)]
        return [abs(row["from the weights"] / row["deviation"] - 1) for row in rows]

    @property
    def strength_errors(self) -> list[float]:
        """How far the scatter from one strength is from that of the casts, by component."""
        rows = [self.scatter(name) for name in NAMES]
        found = [(self.deviation_of_strength(row["weight of life"]), row) for row in rows]
        return [float(abs(model / row["deviation"] - 1)) for model, row in found]

    @property
    def difference_of_loads(self) -> float:
        """The largest change of the weight of life or of the scatter at another load."""
        changes = [
            abs(value - row[key])
            for name, others in self.results["other loads"].items()
            for other in others
            for keys, key in (("weights", "weight of life"), ("deviations", "deviation"))
            for value, row in zip(other[keys], self.results["scatter of casts"][name], strict=True)
        ]
        return max(changes)

    @cached_property
    def spread(self) -> dict[str, float]:
        """The highest over the lowest value among the 18 casts."""
        life, rate = steel.cast_factors()
        values = {"life": life, "rate": rate, "ductility": life * rate}
        return {name: float(value.max() / value.min()) for name, value in values.items()}


def facts(paper: Context) -> Facts:
    return Facts(paper.results)
