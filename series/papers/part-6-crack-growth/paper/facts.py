"""Numbers that more than one section quotes, each worked out once from the stored results."""

from __future__ import annotations

import math
from dataclasses import dataclass

from paperkit import Context, sig


def span(values, digits: int = 2) -> str:
    """The range of `values` in words: "1.4 to 2.3"."""
    low, high = sig(min(values), digits), sig(max(values), digits)
    return low if low == high else f"{low} to {high}"


def no_more(value: float, digits: int = 2) -> str:
    """`value` for a sentence that says "at most": a limit from above is not rounded down."""
    step = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.ceil(value / step - 1e-9) * step, digits)


def no_less(value: float, digits: int = 2) -> str:
    """`value` for a sentence that says "at least": a limit from below is not rounded up."""
    step = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.floor(value / step + 1e-9) * step, digits)


@dataclass(frozen=True)
class Facts:
    results: dict

    @property
    def q(self) -> float:
        return self.results["law"]["exponent"]

    @property
    def cracks(self) -> dict:
        return self.results["cracks"]

    @property
    def dwell(self) -> dict:
        return self.results["dwell"]

    @property
    def layer(self) -> dict:
        return self.results["layer"]

    @property
    def tests(self) -> dict:
        return self.results["tests"]

    def single(self, n: float) -> float:
        """Driving length over depth of a single shallow crack, by finite elements."""
        return next(r["factor"] for r in self.cracks["single"] if r["n"] == n)

    def layered(self, depth_over_layer: float) -> float:
        """C* over its value with the creep power at the depth of the crack tip."""
        return next(
            r["over_uniform"]
            for r in self.cracks["layered"]
            if r["depth_over_layer"] == depth_over_layer
        )

    def largest_miss(self) -> float:
        """The most by which the smaller of the two limits exceeds the finite elements."""
        rows = self.cracks["spaced"]
        return max(r["bound"] / r["length_over_depth"] for r in rows)

    def shielding(self, neighbour: float) -> dict[float, float]:
        """C* of a crack with neighbours of this relative depth, over its value with no
        neighbours between it and the next crack of its own depth, for each distance between
        neighbours over the depth of the deeper crack."""
        rows = self.cracks["unequal"]
        length = {(r["gap"], r["neighbour"]): r["length_over_depth"] for r in rows}
        gaps = sorted({gap for gap, _ in length})
        return {gap: length[gap, neighbour] / length[gap, 0.0] for gap in gaps}

    def sensitivity(self, name: str, key: str, low: float = 0.0, high: float = 1.0) -> list[float]:
        """The comparison with the tests for every value of an assumed number in a range."""
        return [
            case[key]
            for row in self.tests["sensitivity"][name]
            if low <= row["value"] <= high
            for case in row["against"]
        ]

    def implied(self, spacing: int) -> dict:
        """The bulk ductility implied by the tests at one of the two spacings, with the layer
        ductility of the inputs."""
        rows = [
            r
            for r in self.tests["implied"]["rows"]
            if r["layer"] == self.results["ductility"]["layer"]
        ]
        return rows[spacing]

    def least_implied(self) -> float:
        """The lowest implied value over all cracks, spacings and layer ductilities."""
        return min(r["least"] for r in self.tests["implied"]["rows"])

    def worst(self, n: float) -> dict:
        return next(r for r in self.dwell["worst"] if r["n"] == n)

    def dwell_over_bound(self, follow_up: float, law: str) -> list[float]:
        """Growth load of each computed dwell over the bound for any creep law."""
        bound = (follow_up / 2) ** self.q
        return [r[law] / bound for r in self.dwell["rows"] if r["follow_up"] == follow_up]

    def within(self, factor: float) -> list[int]:
        """How many deepest cracks are predicted within `factor`, for each spacing."""
        deepest = self.tests["deepest"]
        return [
            sum(1 / factor <= p / d <= factor for p, d in zip(rows, deepest, strict=True))
            for rows in self.tests["prediction"]["crowded"]
        ]

    def isolated(self, depth: float) -> list[float]:
        """Growth rate of a single crack over that of one among equals, for each spacing."""
        return next(r["ratios"] for r in self.layer["single_over_crowded"] if r["depth"] == depth)


def facts(paper: Context) -> Facts:
    return Facts(paper.results)
