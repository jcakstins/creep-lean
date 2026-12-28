"""Creep of concentric rings: a round bar or a cylinder whose creep strength varies with radius.

The model has isotropic elasticity and is one-dimensional in the radius: one displacement per
ring edge and one axial strain for the whole section, with constant strain in each ring.
`round_bar.creep_round_bar` uses it for a solid bar, and Part IV for a pressurised cylinder.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import cached_property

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


@dataclass(frozen=True)
class _Section:
    """Uniform elastic rings in generalised plane strain, under their loads and an inelastic
    strain without change of volume, whose radial and hoop parts are given and whose axial
    part follows."""

    edges: np.ndarray
    modulus: float | Sequence[float]  # one for all rings, or one for each
    poisson: float
    edge_loads: tuple[float, float]
    axial_load: float

    @property
    def rings(self) -> int:
        return len(self.edges) - 1

    @property
    def middle(self) -> np.ndarray:
        return 0.5 * (self.edges[:-1] + self.edges[1:])

    @cached_property
    def answers(self) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """Edge displacements and axial strain, and the ring stresses, from the loads and from
        a unit of each inelastic strain."""
        rings, length, middle = self.rings, np.diff(self.edges), self.middle
        lame = self.poisson / ((1.0 + self.poisson) * (1.0 - 2.0 * self.poisson))
        shear = 1.0 / (2.0 * (1.0 + self.poisson))
        unit = lame * np.ones((3, 3)) + 2.0 * shear * np.eye(3)
        elastic = np.multiply.outer(np.broadcast_to(self.modulus, rings), unit)

        # Strain of ring j from its two edge displacements and the axial strain.
        unknowns = rings + 2
        strain_from = np.zeros((rings, 3, unknowns))
        for j in range(rings):
            strain_from[j, 0, j], strain_from[j, 0, j + 1] = -1.0 / length[j], 1.0 / length[j]
            strain_from[j, 1, j] = strain_from[j, 1, j + 1] = 0.5 / middle[j]
            strain_from[j, 2, rings + 1] = 1.0
        volume = middle * length
        stiffness = np.einsum("jau,jab,jbv,j->uv", strain_from, elastic, strain_from, volume)
        load = np.zeros(unknowns)
        load[0], load[rings] = self.edge_loads
        load[rings + 1] = self.axial_load
        free = np.arange(1 if self.edges[0] == 0.0 else 0, unknowns)
        flexibility = np.zeros((unknowns, unknowns))
        flexibility[np.ix_(free, free)] = np.linalg.inv(stiffness[np.ix_(free, free)])

        full = np.array([[1.0, 0.0], [0.0, 1.0], [-1.0, -1.0]])
        inelastic_load = np.einsum("jau,jab,bc,j->ujc", strain_from, elastic, full, volume)
        moved_by_strain = np.einsum("uv,vjc->ujc", flexibility, inelastic_load)
        moved_by_load = flexibility @ load
        strain = np.einsum("jau,uic->jaic", strain_from, moved_by_strain)
        strain[np.arange(rings), :, np.arange(rings)] -= full
        stress_by_strain = np.einsum("jab,jbic->jaic", elastic, strain)
        stress_by_load = np.einsum("jab,jbu,u->ja", elastic, strain_from, moved_by_load)
        return moved_by_load, moved_by_strain, stress_by_load, stress_by_strain

    def moved(self, inelastic: np.ndarray, loaded: float = 1.0) -> np.ndarray:
        """The edge displacements and the axial strain at the share `loaded` of the loads."""
        by_load, by_strain, _, _ = self.answers
        return loaded * by_load + np.tensordot(by_strain, inelastic, 2)

    def stress(self, inelastic: np.ndarray, loaded: float = 1.0) -> np.ndarray:
        """The stress of each ring at the share `loaded` of the loads."""
        _, _, by_load, by_strain = self.answers
        return loaded * by_load + np.tensordot(by_strain, inelastic, 2)


def _equivalent(stress: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Von Mises stress, and its derivative with the stress: the direction of flow."""
    deviator = stress - stress.mean(axis=-1, keepdims=True)
    equivalent = np.sqrt(1.5 * np.sum(deviator**2, axis=-1))
    return equivalent, 1.5 * deviator / equivalent[..., None]


def creep_rings(
    edges: np.ndarray,
    modulus: float | Sequence[float],
    poisson: float,
    exponent: float,
    coefficients: Callable[[float], Sequence[float]] | Sequence[float],
    edge_loads: tuple[float, float],
    axial_load: float,
    hours: float,
    plastic: np.ndarray | None = None,
    loading_modulus: float | None = None,
) -> RingHistory:
    """Uniform rings in generalised
    plane strain, loaded at time zero and then creeping by Norton's law with the
    Levy-Mises flow rule. `modulus` is one for all rings or one for each. `edge_loads` are the
    radial loads on the inner and outer edge, each
    pressure times radius, and `axial_load` is the axial force over 2π. An inner edge at
    radius zero is the axis of a solid bar and does not move. `plastic` holds the radial and
    hoop plastic strain that loading has left in each ring (`plastic_loading` gives it), with
    no change of volume; without it the loading is elastic. `loading_modulus` is the modulus of
    every ring while the loads are applied, if the rings take on `modulus` just after: the
    stiffness that forms then is free of stress, so stress and shape stay as loading left them."""
    section = _Section(edges, modulus, poisson, edge_loads, axial_load)
    rings, middle = section.rings, section.middle
    varying = callable(coefficients)
    fixed = None if varying else np.asarray(coefficients, dtype=float)
    left = np.zeros((rings, 2)) if plastic is None else np.asarray(plastic, dtype=float)
    loading = section
    if loading_modulus is not None:
        loading = _Section(edges, loading_modulus, poisson, edge_loads, axial_load)
    first_stress, first_moved = loading.stress(left), loading.moved(left)

    def stress_at(inelastic: np.ndarray) -> np.ndarray:
        return first_stress + section.stress(inelastic - left, 0.0)

    def rates(state: np.ndarray) -> np.ndarray:
        equivalent, direction = _equivalent(stress_at(state[: 2 * rings].reshape(rings, 2)))
        coefficient = np.asarray(coefficients(state[-1])) if varying else fixed
        rate = coefficient * equivalent**exponent
        return np.concatenate(((rate[:, None] * direction[:, :2]).ravel(), rate, [1.0]))

    initial = np.zeros(3 * rings + 1)
    initial[: 2 * rings] = left.ravel()
    times, states = integrate(rates, initial, hours)
    inelastic = [state[: 2 * rings].reshape(rings, 2) for state in states]
    stress = np.array([stress_at(strain) for strain in inelastic])
    moved = np.array([first_moved + section.moved(strain - left, 0.0) for strain in inelastic])
    return RingHistory(
        hours=times,
        middle=middle,
        radial=stress[:, :, 0].T,
        hoop=stress[:, :, 1].T,
        axial=stress[:, :, 2].T,
        equivalent=_equivalent(stress)[0].T,
        equivalent_creep_strain=states[:, 2 * rings : 3 * rings].T,
        radial_creep_strain=states[:, 0 : 2 * rings : 2].T,
        hoop_creep_strain=states[:, 1 : 2 * rings : 2].T,
        displacement=moved[:, : rings + 1].T,
        axial_strain=moved[:, rings + 1],
    )


def plastic_loading(
    edges: np.ndarray,
    modulus: float | Sequence[float],
    poisson: float,
    strengths: Sequence[float],
    exponent: float,
    edge_loads: tuple[float, float],
    axial_load: float,
    steps: int = 400,
) -> np.ndarray:
    """The radial and hoop plastic strain of each ring after its loads have risen in proportion
    from zero. Ring j flows by the rule of von Mises with isotropic hardening: its equivalent
    plastic strain is (σ/strengths[j])^exponent at its largest von Mises stress σ so far, the
    plastic part of a Ramberg-Osgood curve. The loads rise in `steps` equal steps, each solved
    with the direction of flow at its end."""
    section = _Section(edges, modulus, poisson, edge_loads, axial_load)
    rings = section.rings
    strength = np.asarray(strengths, dtype=float)
    stiffness = section.answers[3].reshape(rings, 3, 2 * rings)
    shape = 1.5 * (np.eye(3) - 1.0 / 3.0)
    plastic, flowed = np.zeros((rings, 2)), np.zeros(rings)
    for loaded in np.linspace(0.0, 1.0, steps + 1)[1:]:
        before = plastic
        for _ in range(100):
            equivalent, direction = _equivalent(section.stress(plastic, loaded))
            curve = (equivalent / strength) ** exponent
            more = np.maximum(curve - flowed, 0.0)
            error = plastic - before - more[:, None] * direction[:, :2]
            if np.abs(error).max() < 1e-12 * max(1.0, np.abs(plastic).max()):
                break
            slope = np.where(more > 0.0, exponent * curve / equivalent, 0.0)
            along = np.einsum("ja,jb->jab", direction, direction)
            turn = (more / equivalent)[:, None, None] * (shape - along)
            change = (slope[:, None, None] * along + turn)[:, :2]
            jacobian = np.eye(2 * rings) - np.einsum("jab,jbq->jaq", change, stiffness).reshape(
                2 * rings, 2 * rings
            )
            plastic = plastic - np.linalg.solve(jacobian, error.ravel()).reshape(rings, 2)
        else:
            raise RuntimeError(f"no balance at {loaded:.3f} of the load: take more steps")
        flowed = np.maximum(flowed, curve)
    return plastic
