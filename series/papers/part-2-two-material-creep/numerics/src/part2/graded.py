"""A surface layer whose hardness falls with depth, cut into slices for the many-bar model.

Published measurements usually give two numbers for a carburised layer: the peak hardness and
the depth at which the hardness has fallen to a stated multiple of the bulk value. A profile
shape has to be assumed to join the two. Three are offered, so that the assumption can be
varied: a straight line, an exponential, and the complementary error function that diffusion
of carbon from the surface into a deep body would give.

The peak is taken to be at the metal surface.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import NamedTuple

import numpy as np
from scipy.optimize import brentq
from scipy.special import erfc

SHAPES = ("linear", "exponential", "erfc")


@dataclass(frozen=True)
class HardnessProfile:
    """Hardness over bulk hardness against depth below the surface."""

    peak_ratio: float  # at the surface
    depth: float  # mm, where the ratio has fallen to `threshold`
    shape: str = "erfc"
    threshold: float = 1.2

    def __post_init__(self) -> None:
        if self.shape not in SHAPES:
            raise ValueError(f"unknown profile shape {self.shape!r}; choose from {SHAPES}")
        if not self.peak_ratio > self.threshold > 1.0:
            raise ValueError("the peak must be above the threshold and the threshold above one")

    @property
    def _remaining(self) -> float:
        """Share of the surface excess that is left at `depth`."""
        return (self.threshold - 1.0) / (self.peak_ratio - 1.0)

    def ratio(self, below_surface: float | np.ndarray) -> float | np.ndarray:
        x = np.asarray(below_surface, dtype=float) / self.depth
        if self.shape == "linear":
            left = np.clip(1.0 - (1.0 - self._remaining) * x, 0.0, None)
        elif self.shape == "exponential":
            left = self._remaining**x
        else:
            scale = brentq(lambda z: erfc(z) - self._remaining, 0.0, 10.0, xtol=1e-14)
            left = erfc(scale * x)
        return 1.0 + (self.peak_ratio - 1.0) * left

    def reach(self, negligible: float = 1e-4) -> float:
        """Depth in mm beyond which the excess over bulk is below `negligible`."""
        return brentq(
            lambda x: self.ratio(x) - 1.0 - negligible, 0.0, 50.0 * self.depth, xtol=1e-12
        )


def round_bar_slices(
    diameter: float, profile: HardnessProfile, count: int
) -> tuple[np.ndarray, np.ndarray]:
    """Cut a solid round bar into `count` rings of equal thickness that cover the hardened
    depth, and a core. Returns each part's share of the section and its hardness ratio at
    mid-thickness, rings first from the surface inwards, core last (ratio one)."""
    radius = 0.5 * diameter
    reach = min(profile.reach(), radius)
    edges = np.linspace(0.0, reach, count + 1)
    outer, inner = radius - edges[:-1], radius - edges[1:]
    shares = (outer**2 - inner**2) / radius**2
    ratios = profile.ratio(0.5 * (edges[:-1] + edges[1:]))
    return np.append(shares, 1.0 - shares.sum()), np.append(ratios, 1.0)


def rate_reduction(
    shares: np.ndarray, hardness_ratios: np.ndarray, exponent: float, power: float = 1.0
) -> float:
    """Factor by which the steady creep rate of the sliced section is below that of the bulk
    material alone, for Norton creep with a common exponent (statement M4), if the stress
    needed for a given creep rate rises as hardness ratio to `power`."""
    return float((shares @ hardness_ratios**power) ** exponent)


def power_needed(
    shares: np.ndarray, hardness_ratios: np.ndarray, exponent: float, reduction: float
) -> float:
    """The `power` at which `rate_reduction` gives the stated reduction."""
    target = math.log(reduction)
    return brentq(
        lambda p: math.log(rate_reduction(shares, hardness_ratios, exponent, p)) - target,
        0.0,
        50.0,
        xtol=1e-12,
    )


def round_bar_parts(
    diameter: float, profile: HardnessProfile, count: int
) -> tuple[tuple[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    """The same solid round bar in two parts, each as (shares, hardness ratios): the layer,
    cut into `count` rings down to the published depth `profile.depth`, and the rest of the
    section, which is the hardened tail below that depth in `count` rings and the core."""
    radius = 0.5 * diameter
    reach = min(max(profile.reach(), profile.depth), radius)
    parts = []
    for edges in (
        np.linspace(0.0, profile.depth, count + 1),
        np.linspace(profile.depth, reach, count + 1),
    ):
        outer, inner = radius - edges[:-1], radius - edges[1:]
        parts.append(
            ((outer**2 - inner**2) / radius**2, profile.ratio(0.5 * (edges[:-1] + edges[1:])))
        )
    (layer_shares, layer_ratios), (tail_shares, tail_ratios) = parts
    core = 1.0 - layer_shares.sum() - tail_shares.sum()
    return (layer_shares, layer_ratios), (np.append(tail_shares, core), np.append(tail_ratios, 1.0))


class UniformLayer(NamedTuple):
    """One graded layer, replaced by a uniform layer in three ways. Every strength is a
    multiple of the bulk's: the stress needed for a given creep rate."""

    share: float  # of the section
    mean_strength: float  # area mean of the strength: the equivalent layer (statement G1)
    from_mean_coefficient: float  # strength of the layer with the mean creep coefficient (G3)
    from_mean_reduction: float  # strength of the layer with the mean rate reduction (G4)
    peak_over_mean: float  # surface stress over the stress of the equivalent layer (G2)


def uniform_layer(shares: np.ndarray, strengths: np.ndarray, exponent: float) -> UniformLayer:
    """Replace the slices of a layer by one uniform layer, for Norton creep with a common
    exponent. A slice of strength k has the creep coefficient k^(-n) times the bulk's."""
    share = float(shares.sum())
    weights = shares / share
    mean = float(weights @ strengths)
    return UniformLayer(
        share,
        mean,
        float((weights @ strengths ** (-exponent)) ** (-1.0 / exponent)),
        float((weights @ strengths**exponent) ** (1.0 / exponent)),
        float(strengths.max() / mean),
    )
