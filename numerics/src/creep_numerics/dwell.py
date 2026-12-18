"""One creep dwell at one point of a component, in the reduced form that R5 uses: the rest of
the structure is summarised by an elastic follow-up factor and a primary stress.

This is the model the Lean theorems in `lean/CreepLean/Topic1` are about. `structures.py`
solves a real structure instead, where the follow-up comes out of the geometry.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from ._integrate import integrate
from .materials import Material


@dataclass(frozen=True)
class DwellHistory:
    """What happened at one point during one creep dwell.

    The arrays are sampled at the same instants, from the start of the dwell (`hours[0]` is
    0) to its end. Creep strain and damage count from zero at the start of the dwell.
    """

    hours: np.ndarray
    stress: np.ndarray
    creep_strain: np.ndarray
    damage: np.ndarray  # ductility exhaustion: integral of creep rate / ductility
    rate_dependent_damage: np.ndarray  # the part of `damage` accumulated between the shelves
    end_damage_rate: float  # damage rate per hour at the end of the dwell

    @property
    def end_stress(self) -> float:
        """Stress at the end of the dwell."""
        return float(self.stress[-1])

    @property
    def total_creep_strain(self) -> float:
        """Creep strain accumulated over the whole dwell."""
        return float(self.creep_strain[-1])

    @property
    def total_damage(self) -> float:
        """Creep damage accumulated over the whole dwell."""
        return float(self.damage[-1])

    @property
    def total_rate_dependent_damage(self) -> float:
        """The part of the damage accumulated while the ductility depended on the rate."""
        return float(self.rate_dependent_damage[-1])


def simulate_dwell(
    material: Material,
    *,
    start_stress: float,
    hours: float,
    follow_up: float,
    primary_stress: float = 0.0,
    prior_creep_strain: float = 0.0,
) -> DwellHistory:
    """Relax the stress at one point over a dwell of `hours`, starting from `start_stress`.

    The stress obeys the relaxation equation with primary load,

        d(stress)/dt = -(modulus / follow_up) * (rate(stress) - rate(primary_stress)),

    with both creep rates taken at the same accumulated creep strain. `follow_up` is the
    elastic follow-up factor Z: 1 is pure relaxation, and `math.inf` holds the stress
    constant. `primary_stress` is the stress the primary load sustains; the stress cannot
    relax below it. `prior_creep_strain` is creep strain carried in from earlier dwells,
    which a hardening law remembers; zero restarts primary creep.

    The start stress must not be below the primary stress. (R5 then holds the stress at the
    primary stress for the whole dwell, which this function does not model.)
    """
    if follow_up < 1.0:
        raise ValueError(f"elastic follow-up factor must be at least 1, got {follow_up}")
    if not 0.0 <= primary_stress <= start_stress:
        raise ValueError(
            f"primary stress must be between 0 and the start stress {start_stress}, "
            f"got {primary_stress}"
        )
    stiffness = material.modulus / follow_up  # stress lost per unit of relaxing creep strain

    def rates(state: np.ndarray) -> tuple[float, float, float, float]:
        stress, creep_strain = state[0], state[1]
        hardening_strain = prior_creep_strain + creep_strain
        point = material.rates(stress, hardening_strain)
        sustained = material.creep.rate(primary_stress, hardening_strain)
        return (
            -stiffness * (point.creep - sustained),
            point.creep,
            point.damage,
            point.rate_dependent_damage,
        )

    times, states = integrate(rates, (start_stress, 0.0, 0.0, 0.0), hours)
    end_stress, end_creep_strain = states[-1, 0], states[-1, 1]
    return DwellHistory(
        hours=times,
        stress=states[:, 0],
        creep_strain=states[:, 1],
        damage=states[:, 2],
        rate_dependent_damage=states[:, 3],
        end_damage_rate=material.rates(end_stress, prior_creep_strain + end_creep_strain).damage,
    )
