"""Geometry: structures whose shape decides how stress redistributes as they creep.

A structure here knows its dimensions and which material each part is made of. It does not
know how materials creep (`materials.py`) or how time integration is done (`_integrate.py`).

Lengths are in mm and areas in mm², so a force is in N and a stress in MPa.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from ._integrate import integrate
from .dwell import DwellHistory
from .materials import Material


@dataclass(frozen=True)
class Segment:
    """A length of bar with a constant cross-section, made of one material."""

    length: float
    area: float
    material: Material


class SeriesBar:
    """A straight bar of segments joined end to end, pulled to a load and then held at a
    fixed overall length.

    Every segment carries the same force, so a thin segment is more highly stressed than a
    thick one. While the bar is held, creep in any segment lets the whole bar shorten
    elastically, so the force falls. A long or slender neighbour stores a lot of elastic
    stretch and keeps the force up: this is elastic follow-up, and it comes out of the
    geometry rather than being put in.
    """

    def __init__(self, *segments: Segment) -> None:
        if not segments:
            raise ValueError("a bar needs at least one segment")
        self._segments = segments
        # Elastic stretch of each segment per unit force, mm/N.
        self._compliances = [s.length / (s.material.modulus * s.area) for s in segments]

    def follow_up(self, segment: int = 0) -> float:
        """The elastic follow-up factor that `segment` sees when it is the only one that
        creeps: the elastic compliance of the whole bar divided by the segment's own.

        A dwell of that segment on its own, simulated with this factor, then reproduces the
        bar exactly. If other segments creep as well, no single factor describes the bar.
        """
        return sum(self._compliances) / self._compliances[segment]

    def simulate_dwell(
        self, *, start_stress: float, hours: float, segment: int = 0
    ) -> tuple[DwellHistory, ...]:
        """Hold the bar at fixed length for `hours`, starting with `start_stress` in
        `segment`. Returns the history of every segment, in order."""
        if start_stress <= 0.0:
            raise ValueError(f"start stress must be positive, got {start_stress}")
        segments = self._segments
        count = len(segments)
        start_force = start_stress * segments[segment].area
        lengths = np.array([s.length for s in segments])
        areas = np.array([s.area for s in segments])
        total_compliance = sum(self._compliances)

        def stresses(creep_strains: np.ndarray) -> np.ndarray:
            # The overall length is fixed, so the creep extension of the segments is taken
            # out of the elastic stretch of the whole bar.
            force = start_force - float(lengths @ creep_strains) / total_compliance
            return force / areas

        # State: creep strain, damage and rate-dependent damage of each segment, in blocks.
        def rates(state: np.ndarray) -> np.ndarray:
            creep_strains = state[:count]
            points = [
                s.material.rates(stress, creep_strain)
                for s, stress, creep_strain in zip(
                    segments, stresses(creep_strains), creep_strains, strict=True
                )
            ]
            return np.array(points).T.ravel()

        times, states = integrate(rates, np.zeros(3 * count), hours)
        creep_strains = states[:, :count]
        stress_history = np.array([stresses(row) for row in creep_strains])
        return tuple(
            DwellHistory(
                hours=times,
                stress=stress_history[:, i],
                creep_strain=creep_strains[:, i],
                damage=states[:, count + i],
                rate_dependent_damage=states[:, 2 * count + i],
                end_damage_rate=s.material.rates(
                    stress_history[-1, i], creep_strains[-1, i]
                ).damage,
            )
            for i, s in enumerate(segments)
        )
