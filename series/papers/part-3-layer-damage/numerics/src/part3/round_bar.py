"""A solid round bar in tension with a hardened layer, with its radial and hoop stresses."""

from __future__ import annotations

from collections.abc import Callable, Sequence

import numpy as np

from part2 import HardnessProfile

from .rings import RingHistory, creep_rings, plastic_loading


def round_bar_rings(
    radius: float, profile: HardnessProfile, layer_rings: int, core_rings: int
) -> tuple[np.ndarray, np.ndarray]:
    """A solid round bar whose surface carries `profile`, as rings from the axis outwards.
    Returns the ring edges, starting at zero, and the hardness ratio of each ring: one in the
    core, the profile at mid-thickness in the `layer_rings` that cover its reach."""
    reach = min(max(profile.reach(), profile.depth), radius)
    edges = np.concatenate(
        (
            np.linspace(0.0, radius - reach, core_rings + 1)[:-1],
            radius - np.linspace(reach, 0.0, layer_rings + 1),
        )
    )
    middle = 0.5 * (edges[:-1] + edges[1:])
    ratios = np.where(np.arange(len(middle)) < core_rings, 1.0, profile.ratio(radius - middle))
    return edges, ratios


def creep_round_bar(
    edges: Sequence[float],
    modulus: float | Sequence[float],
    poisson: float,
    exponent: float,
    coefficients: Callable[[float], Sequence[float]] | Sequence[float],
    axial_stress: float,
    hours: float,
    plastic: np.ndarray | None = None,
    loading_modulus: float | None = None,
) -> RingHistory:
    """Load a solid round bar of uniform rings in tension at time zero, to the mean stress
    `axial_stress`, and hold it while the rings creep by Norton's law. `edges` start at zero,
    the axis. Unlike bars in parallel, the rings also hold each other in the radial and hoop
    directions, so a ring that contracts more than its neighbour sets up radial and hoop
    stress. `plastic` is what loading has left in each ring, from `load_round_bar`. `modulus`
    and `loading_modulus` are those of `creep_rings`."""
    edges = _solid(edges)
    return creep_rings(
        edges,
        modulus,
        poisson,
        exponent,
        coefficients,
        (0.0, 0.0),
        0.5 * axial_stress * edges[-1] ** 2,
        hours,
        plastic,
        loading_modulus,
    )


def load_round_bar(
    edges: Sequence[float],
    modulus: float | Sequence[float],
    poisson: float,
    strengths: Sequence[float],
    exponent: float,
    axial_stress: float,
) -> np.ndarray:
    """The radial and hoop plastic strain of each ring of a solid round bar that has been
    loaded in tension to the mean stress `axial_stress`. In uniaxial tension ring j would have
    the plastic strain (stress/strengths[j])^exponent."""
    edges = _solid(edges)
    axial_load = 0.5 * axial_stress * edges[-1] ** 2
    return plastic_loading(edges, modulus, poisson, strengths, exponent, (0.0, 0.0), axial_load)


def _solid(edges: Sequence[float]) -> np.ndarray:
    edges = np.asarray(edges, dtype=float)
    if edges[0] != 0.0:
        raise ValueError("the first edge of a solid bar is its axis, at radius zero")
    return edges
