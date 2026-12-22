"""Creep damage in each bar of a section (Part D of the Lean statements), and a layer that
hardens while the section is under load.

Ductility exhaustion counts damage as creep strain over creep ductility. The bars share one
total strain, so the creep strain of a bar is the strain the specimen has gained since
loading plus the elastic strain the bar has shed (statement D1). What is left to choose is
the ductility of each bar.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence

import numpy as np

from part1 import integrate
from part2 import BarsHistory


def creep_strain_from_measured(history: BarsHistory, moduli: Sequence[float]) -> np.ndarray:
    """Creep strain of each bar from what a test on the whole section records (statement
    D1): the total strain gained since the start, less the elastic strain the bar gained."""
    gained = history.total_strain - history.total_strain[0]
    shed = (history.stress - history.stress[:, :1]) / np.asarray(moduli)[:, None]
    return gained[None, :] - shed


def strain_damage(history: BarsHistory, ductilities: Sequence[float]) -> np.ndarray:
    """Damage of each bar against time for a ductility that is a constant of the bar."""
    return history.creep_strain / np.asarray(ductilities)[:, None]


def smde_ductility(
    constant: float, rate_exponent: float, stress_exponent: float, rate: float, stress: float
) -> float:
    """Stress-modified creep ductility without shelves: C · rate^n1 · stress^(-m1)."""
    return constant * rate**rate_exponent * stress ** (-stress_exponent)


def smde_steady_damage_rates(
    reference_stress: float,
    strengths: Sequence[float],
    constants: Sequence[float],
    exponent: float,
    rate_exponent: float,
    stress_exponent: float,
) -> np.ndarray:
    """Damage rate of each bar in the steady state of Norton creep with a common exponent and
    the stress-modified ductility (statement D4). `strengths` are the stresses for unit creep
    rate; bar `i` is at `reference_stress * strengths[i]` and creeps at
    `reference_stress**exponent`."""
    rate = reference_stress**exponent
    stress = reference_stress * np.asarray(strengths)
    ductility = np.asarray(constants) * rate**rate_exponent * stress ** (-stress_exponent)
    return rate / ductility


def harden_under_load(
    mean_stress: float,
    shares: Sequence[float],
    moduli: Sequence[float],
    exponent: float,
    coefficients: Callable[[float], Sequence[float]],
    hours: float,
) -> BarsHistory:
    """Bars loaded elastically while all alike, whose Norton coefficients then change with
    time under the held load: `coefficients(t)` gives them at `t` hours. This is a layer that
    carburises in service, where the test specimens were carburised first and loaded after."""
    shares, moduli = np.asarray(shares, dtype=float), np.asarray(moduli, dtype=float)
    stiffness = shares * moduli

    def stresses(creep: np.ndarray) -> np.ndarray:
        strain = (mean_stress + stiffness @ creep) / stiffness.sum()
        return moduli * (strain - creep)

    def rates(state: np.ndarray) -> list[float]:
        creep, time = np.asarray(state[:-1]), state[-1]
        stress = stresses(creep)
        rate = np.asarray(coefficients(time)) * np.abs(stress) ** exponent * np.sign(stress)
        return [*rate, 1.0]

    times, state = integrate(rates, [0.0] * len(shares) + [0.0], hours)
    creep = state[:, :-1]
    stress = np.array([stresses(c) for c in creep]).T
    strain = np.array([(mean_stress + stiffness @ c) / stiffness.sum() for c in creep])
    return BarsHistory(times, stress, creep.T, strain)
