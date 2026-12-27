"""The growth law of Part VI: the depth of a crack from the growth load, in closed form.

The crack grows at `D·C*^q / ductility`, with `C* = creep power · driving length`. The growth load
is the time integral of `(creep power)^q` (statements G0 and G1 in Lean). Creep power is in MPa/h,
lengths are in mm and ductility is a fraction.
"""

import math
from collections.abc import Sequence
from itertools import pairwise
from typing import NamedTuple

import numpy as np

EDGE_CRACK = 1.1215**2 * math.pi  # (K/stress)² over the depth, for a shallow edge crack
EXPONENT_POWER = 0.46  # fitted to the finite element results for n between 1 and 12


class GrowthLaw(NamedTuple):
    """Growth rate in mm/h for C* in MJ/m²h. The defaults are the approximate law of Nikbin,
    Smith and Webster for a wide range of metals."""

    coefficient: float = 3.0
    exponent: float = 0.85

    def per_load(self, driving_length: float, ductility: float) -> float:
        """The growth function g: growth in mm for one unit of growth load."""
        return self.coefficient * (driving_length * 1e-3) ** self.exponent / ductility


COMMON_LAW = GrowthLaw()


def shallow_factor(n: float) -> float:
    """Driving length over depth for a single shallow crack, fitted to the finite elements. The
    reference stress estimate is its value at n = 1, whatever n is."""
    return EDGE_CRACK * n**EXPONENT_POWER


def crowded_length(spacing: float, n: float) -> float:
    """Driving length of deep equal cracks: the energy released from the strip between them."""
    return n / (n + 1) * spacing


def driving_length(depth: float, n: float, spacing: float = math.inf) -> float:
    """The smaller of the two limits. The finite elements never exceed it by more than the error of
    the fit in `shallow_factor`."""
    return min(shallow_factor(n) * depth, crowded_length(spacing, n))


class Zone(NamedTuple):
    """Material down to `depth`: its ductility, and its stress over that of the bulk."""

    depth: float
    ductility: float
    stress_ratio: float = 1.0


def depth_after(
    load: float,
    start: float,
    zones: Sequence[Zone],
    n: float,
    spacing: float = math.inf,
    law: GrowthLaw = COMMON_LAW,
) -> float:
    """Depth of a crack after a growth load, through zones of constant properties (L1 and L2)."""
    turn = crowded_length(spacing, n) / shallow_factor(n)  # where the neighbours take over
    edges = sorted({start, *(z.depth for z in zones if z.depth > start), turn})
    a, q = start, law.exponent
    for low, high in pairwise([e for e in edges if e >= start] + [math.inf]):
        zone = next((z for z in zones if low < z.depth), zones[-1])
        scale = zone.stress_ratio**q
        if low < turn:
            c = law.per_load(shallow_factor(n), zone.ductility) * scale
            end = (a ** (1 - q) + (1 - q) * c * load) ** (1 / (1 - q))
            used = (high ** (1 - q) - a ** (1 - q)) / ((1 - q) * c)
        else:
            c = law.per_load(crowded_length(spacing, n), zone.ductility) * scale
            end, used = a + c * load, (high - a) / c
        if end <= high:
            return end
        a, load = high, load - used
    return a


def load_per_ductility(
    start: float,
    end: float,
    n: float,
    spacing: float = math.inf,
    law: GrowthLaw = COMMON_LAW,
) -> float:
    """Growth load from `start` to `end` in material of ductility one. The growth load is in
    proportion to the ductility, and adds over the depths that are passed (statement G9)."""
    q = law.exponent
    turn = crowded_length(spacing, n) / shallow_factor(n)  # where the neighbours take over

    def up_to(depth: float) -> float:
        alone = min(depth, turn) ** (1 - q) / (1 - q) / law.per_load(shallow_factor(n), 1.0)
        if depth <= turn:
            return alone
        return alone + (depth - turn) / law.per_load(crowded_length(spacing, n), 1.0)

    return up_to(end) - up_to(start)


def used_ductility(
    rate: float,
    stress: float,
    start: float,
    end: float,
    n: float,
    spacing: float = math.inf,
    law: GrowthLaw = COMMON_LAW,
) -> float:
    """The creep strain over the ductility when a crack that began at `start` arrives at `end`, at
    a steady stress and creep rate. It does not depend on the ductility (statement L5)."""
    q = law.exponent
    return rate ** (1 - q) / stress**q * load_per_ductility(start, end, n, spacing, law)


def lost_life(
    critical: float, collapse: float, start: float, q: float = COMMON_LAW.exponent
) -> dict[str, float]:
    """The share of the growth load from `start` to collapse that is lost by fracture at the
    critical depth: the two limits of statements F7 and F7b, and the value for a single shallow
    crack."""
    first, middle, last = (a ** (1 - q) for a in (start, critical, collapse))
    return {
        "logarithms": math.log(collapse / critical) / math.log(collapse / start),
        "single": (last - middle) / (last - first),
        "lengths": (collapse - critical) / (collapse - start),
    }


def growth_load(power: np.ndarray, hours: np.ndarray, q: float) -> float:
    """Growth load of a history given by its mean creep power over each step."""
    return float(np.sum(power**q * np.diff(hours)))


def load_bound(work: float, hours: float, q: float) -> float:
    """The largest growth load of any history with this creep work (statement W1)."""
    return work**q * hours ** (1 - q)
