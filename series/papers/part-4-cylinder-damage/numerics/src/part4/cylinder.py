"""A pressurised cylinder whose creep strength varies through the wall (Part C of the Lean
statements): the steady state in closed form, and the time before it by direct integration.

The wall is cut into concentric rings, each uniform. With Norton creep of one exponent `n`,
closed ends and von Mises flow, the steady state is that of bars in parallel in the reduced
stress `σ̄·r^(2/n)`: ring `j` has the share `w_j = (n/2)(a_j^(−2/n) − b_j^(−2/n))` and carries
the reduced stress `c·κ_j`, where `κ_j` is its creep strength and `c` is fixed by the pressure
difference (statements C5 and C6).

The time before the steady state is solved with the rings of Part III.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass

import numpy as np

from part2 import HardnessProfile
from part3 import RingHistory, creep_rings, spindler_factor

ROOT3 = np.sqrt(3.0)


def ring_weights(edges: Sequence[float], exponent: float) -> np.ndarray:
    """Share of each ring in the steady state: the integral of `r^(−1−2/n)` over the ring
    (statement C6). In a thin wall the shares tend to the thicknesses over the radius."""
    reduced = np.asarray(edges, dtype=float) ** (-2.0 / exponent)
    return 0.5 * exponent * (reduced[:-1] - reduced[1:])


@dataclass(frozen=True)
class SteadyCylinder:
    """The steady state of a cylinder of uniform rings under internal and external pressure,
    with closed ends. Stresses in MPa at any radius inside the wall."""

    edges: np.ndarray
    strengths: np.ndarray  # κ of each ring: its stress for unit creep rate
    exponent: float
    inner_pressure: float
    outer_pressure: float

    @property
    def weights(self) -> np.ndarray:
        return ring_weights(self.edges, self.exponent)

    @property
    def reference(self) -> float:
        """`c`: the reduced stress `σ̄·r^(2/n)` of a ring of unit strength."""
        drop = self.inner_pressure - self.outer_pressure
        return 0.5 * ROOT3 * drop / float(self.weights @ self.strengths)

    @property
    def rate_constant(self) -> float:
        """Equivalent creep strain rate times the radius squared, the same at every radius."""
        return self.reference**self.exponent

    def _ring(self, radius: np.ndarray) -> np.ndarray:
        return np.clip(np.searchsorted(self.edges, radius, side="right") - 1, 0, self.rings - 1)

    @property
    def rings(self) -> int:
        return len(self.strengths)

    def equivalent(self, radius: float | np.ndarray) -> np.ndarray:
        """von Mises stress."""
        radius = np.asarray(radius, dtype=float)
        strength = self.strengths[self._ring(radius)]
        return self.reference * strength * radius ** (-2.0 / self.exponent)

    def radial(self, radius: float | np.ndarray) -> np.ndarray:
        radius = np.asarray(radius, dtype=float)
        ring = self._ring(radius)
        drops = self.reference * self.strengths * self.weights * 2.0 / ROOT3
        at_edges = -self.inner_pressure + np.concatenate(([0.0], np.cumsum(drops)))
        power = -2.0 / self.exponent
        within = self.exponent / ROOT3 * (self.edges[ring] ** power - radius**power)
        return at_edges[ring] + self.reference * self.strengths[ring] * within

    def hoop(self, radius: float | np.ndarray) -> np.ndarray:
        return self.radial(radius) + 2.0 / ROOT3 * self.equivalent(radius)

    def axial(self, radius: float | np.ndarray) -> np.ndarray:
        return self.radial(radius) + self.equivalent(radius) / ROOT3

    def triaxiality(self, radius: float | np.ndarray) -> np.ndarray:
        """Mean stress over von Mises stress (statement C3)."""
        return 1.0 / ROOT3 + self.radial(radius) / self.equivalent(radius)

    def principal_ratio(self, radius: float | np.ndarray) -> np.ndarray:
        """Largest principal stress, the hoop stress, over von Mises stress."""
        return 2.0 / ROOT3 + self.radial(radius) / self.equivalent(radius)

    def equivalent_rate(self, radius: float | np.ndarray) -> np.ndarray:
        """Equivalent creep strain rate (statement C2 with no elastic change)."""
        return self.rate_constant / np.asarray(radius, dtype=float) ** 2

    def outer_hoop_rate(self) -> float:
        """Hoop strain rate of the outer surface: what a diametral measurement records."""
        return 0.5 * ROOT3 * self.rate_constant / self.edges[-1] ** 2


def steady_cylinder(
    edges: Sequence[float],
    strengths: Sequence[float],
    exponent: float,
    inner_pressure: float,
    outer_pressure: float = 0.0,
) -> SteadyCylinder:
    edges, strengths = np.asarray(edges, dtype=float), np.asarray(strengths, dtype=float)
    if len(edges) != len(strengths) + 1 or np.any(np.diff(edges) <= 0.0) or edges[0] <= 0.0:
        raise ValueError("edges must be increasing positive radii, one more than the rings")
    return SteadyCylinder(edges, strengths, exponent, inner_pressure, outer_pressure)


def outer_layer_rings(
    inner_radius: float,
    outer_radius: float,
    profile: HardnessProfile,
    layer_rings: int,
    bulk_rings: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Cut a wall with a hardened layer on its outer surface into rings: the ring edges, the
    hardness ratio of each ring at its middle, and which rings make up the layer. As for the
    round bar, the layer goes down to the published depth `profile.depth` in `layer_rings`
    rings; the hardened tail below it has as many rings, and the rest of the wall
    `bulk_rings`."""
    wall = outer_radius - inner_radius
    if profile.depth >= wall:
        raise ValueError("the layer is as deep as the wall")
    reach = min(max(profile.reach(), profile.depth), 0.999 * wall)
    bulk = np.linspace(inner_radius, outer_radius - reach, bulk_rings + 1)
    tail = np.linspace(outer_radius - reach, outer_radius - profile.depth, layer_rings + 1)
    layer = np.linspace(outer_radius - profile.depth, outer_radius, layer_rings + 1)
    edges = np.concatenate((bulk, tail[1:], layer[1:]))
    middle = 0.5 * (edges[:-1] + edges[1:])
    in_layer = np.arange(len(middle)) >= bulk_rings + layer_rings
    return edges, np.asarray(profile.ratio(outer_radius - middle), dtype=float), in_layer


def spindler_free_surface(p: float, q: float) -> float:
    """The factor at a surface with no pressure on it, in the steady state (statement C4)."""
    return float(spindler_factor(2.0 / ROOT3, 1.0 / ROOT3, p, q))


def surface_strain(outer_radius: float, depth: float, creep_strain: float) -> float:
    """The hoop creep strain of the outer surface at which the equivalent creep strain at `depth`
    under it is `creep_strain`, in the steady state: `(√3/2)·((b − x)/b)²` times it (statement C2b).
    With the multiaxial ductility for the creep strain, it is the reading at which the creep damage
    of that depth is one."""
    return 0.5 * float(ROOT3) * ((outer_radius - depth) / outer_radius) ** 2 * creep_strain


def creep_cylinder(
    edges: Sequence[float],
    modulus: float | Sequence[float],
    poisson: float,
    exponent: float,
    coefficients: Callable[[float], Sequence[float]] | Sequence[float],
    inner_pressure: float,
    outer_pressure: float,
    hours: float,
    loading_modulus: float | None = None,
) -> RingHistory:
    """Load a cylinder of uniform rings elastically at time zero, with closed ends, and hold
    the pressures while the rings creep by Norton's law. `modulus` is one for all rings or one
    for each. `coefficients` are the Norton
    coefficients of the rings, or a function of time in hours that returns them (a layer that
    hardens under load). `loading_modulus` is the modulus of every ring during loading, if the
    rings take on `modulus` just after, with the new stiffness free of stress."""
    edges = np.asarray(edges, dtype=float)
    return creep_rings(
        edges,
        modulus,
        poisson,
        exponent,
        coefficients,
        (inner_pressure * edges[0], -outer_pressure * edges[-1]),
        0.5 * (inner_pressure * edges[0] ** 2 - outer_pressure * edges[-1] ** 2),
        hours,
        loading_modulus=loading_modulus,
    )
