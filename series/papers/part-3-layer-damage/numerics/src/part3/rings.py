"""Creep of concentric rings: a round bar or a cylinder whose creep strength varies with radius.

The model has isotropic elasticity and is one-dimensional in the radius: one displacement per
ring edge and one axial strain for the whole section, with constant strain in each ring.
`round_bar.creep_round_bar` uses it for a solid bar, and Part IV for a pressurised cylinder.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass

import numpy as np

from part1 import integrate


@dataclass(frozen=True)
class RingHistory:
    """What happened over a dwell. The last index is time; the first index of the stresses and
    creep strains is the ring, and the values are those at the middle radius of the ring."""

    hours: np.ndarray
    middle: np.ndarray  # middle radius of each ring
    radial: np.ndarray
    hoop: np.ndarray
    axial: np.ndarray
    equivalent: np.ndarray
    equivalent_creep_strain: np.ndarray
    radial_creep_strain: np.ndarray  # with what loading left, if any
    hoop_creep_strain: np.ndarray
    displacement: np.ndarray  # radial displacement of each ring edge
    axial_strain: np.ndarray

    @property
    def triaxiality(self) -> np.ndarray:
        return (self.radial + self.hoop + self.axial) / (3.0 * self.equivalent)

    @property
    def principal_ratio(self) -> np.ndarray:
        """Largest principal stress over von Mises stress."""
        return np.maximum(np.maximum(self.radial, self.hoop), self.axial) / self.equivalent

    @property
    def axial_creep_strain(self) -> np.ndarray:
        """Axial creep strain gained in the dwell: there is no change of volume."""
        sideways = self.radial_creep_strain + self.hoop_creep_strain
        return -(sideways - sideways[:, :1])


def creep_rings(
    edges: np.ndarray,
    modulus: float,
    poisson: float,
    exponent: float,
    coefficients: Callable[[float], Sequence[float]] | Sequence[float],
    edge_loads: tuple[float, float],
    axial_load: float,
    hours: float,
    axial_inelastic: Sequence[float] | None = None,
) -> RingHistory:
    """Uniform rings in generalised
    plane strain, loaded elastically at time zero and then creeping by Norton's law with the
    Levy-Mises flow rule. `edge_loads` are the radial loads on the inner and outer edge, each
    pressure times radius, and `axial_load` is the axial force over 2π. An inner edge at
    radius zero is the axis of a solid bar and does not move. `axial_inelastic` is an axial
    inelastic strain of each ring already there at time zero, with no change of volume: what
    plastic loading has left."""
    rings = len(edges) - 1
    length, middle = np.diff(edges), 0.5 * (edges[:-1] + edges[1:])
    varying = callable(coefficients)
    fixed = None if varying else np.asarray(coefficients, dtype=float)

    lame = modulus * poisson / ((1.0 + poisson) * (1.0 - 2.0 * poisson))
    shear = modulus / (2.0 * (1.0 + poisson))
    elastic = lame * np.ones((3, 3)) + 2.0 * shear * np.eye(3)

    # Strain of ring j from its two edge displacements and the axial strain.
    unknowns = rings + 2
    strain_from = np.zeros((rings, 3, unknowns))
    for j in range(rings):
        strain_from[j, 0, j], strain_from[j, 0, j + 1] = -1.0 / length[j], 1.0 / length[j]
        strain_from[j, 1, j] = strain_from[j, 1, j + 1] = 0.5 / middle[j]
        strain_from[j, 2, rings + 1] = 1.0
    volume = middle * length
    stiffness = np.einsum("jau,ab,jbv,j->uv", strain_from, elastic, strain_from, volume)
    load = np.zeros(unknowns)
    load[0], load[rings] = edge_loads
    load[rings + 1] = axial_load
    free = np.arange(1 if edges[0] == 0.0 else 0, unknowns)
    flexibility = np.zeros((unknowns, unknowns))
    flexibility[np.ix_(free, free)] = np.linalg.inv(stiffness[np.ix_(free, free)])

    # Creep strain is deviatoric: its radial and hoop parts are kept, the axial part follows.
    full = np.array([[1.0, 0.0], [0.0, 1.0], [-1.0, -1.0]])
    creep_load = np.einsum("jau,ab,bc,j->ujc", strain_from, elastic, full, volume)
    solve_creep = np.einsum("uv,vjc->ujc", flexibility, creep_load)
    start = flexibility @ load

    def solve(creep: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        moved = start + np.einsum("ujc,jc->u", solve_creep, creep)
        strain = np.einsum("jau,u->ja", strain_from, moved) - creep @ full.T
        return moved, strain @ elastic

    def flow(stress: np.ndarray, time: float) -> tuple[np.ndarray, np.ndarray]:
        deviator = stress - stress.mean(axis=1, keepdims=True)
        equivalent = np.sqrt(1.5 * np.sum(deviator**2, axis=1))
        coefficient = np.asarray(coefficients(time)) if varying else fixed
        rate = coefficient * equivalent**exponent
        return rate, 1.5 * (rate / equivalent)[:, None] * deviator[:, :2]

    def rates(state: np.ndarray) -> np.ndarray:
        creep = state[: 2 * rings].reshape(rings, 2)
        _, stress = solve(creep)
        rate, components = flow(stress, state[-1])
        return np.concatenate((components.ravel(), rate, [1.0]))

    initial = np.zeros(3 * rings + 1)
    if axial_inelastic is not None:
        initial[: 2 * rings] = np.repeat(-0.5 * np.asarray(axial_inelastic, dtype=float), 2)
    times, states = integrate(rates, initial, hours)
    stress = np.empty((len(times), rings, 3))
    moved = np.empty((len(times), unknowns))
    for k, state in enumerate(states):
        moved[k], stress[k] = solve(state[: 2 * rings].reshape(rings, 2))
    deviator = stress - stress.mean(axis=2, keepdims=True)
    return RingHistory(
        hours=times,
        middle=middle,
        radial=stress[:, :, 0].T,
        hoop=stress[:, :, 1].T,
        axial=stress[:, :, 2].T,
        equivalent=np.sqrt(1.5 * np.sum(deviator**2, axis=2)).T,
        equivalent_creep_strain=states[:, 2 * rings : 3 * rings].T,
        radial_creep_strain=states[:, 0 : 2 * rings : 2].T,
        hoop_creep_strain=states[:, 1 : 2 * rings : 2].T,
        displacement=moved[:, : rings + 1].T,
        axial_strain=moved[:, rings + 1],
    )
