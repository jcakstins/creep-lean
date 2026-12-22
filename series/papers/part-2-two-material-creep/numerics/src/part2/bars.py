"""Any number of bars joined at their ends, so that they share one strain while they carry a
fixed load between them (`IsBars` in the Lean definitions). A surface layer whose properties
vary with depth, cut into slices, is the case in mind.

As in the two-bar solver, the physics is integrated as stated: each bar creeps at the rate its
own law gives at its own stress, and at every instant the stresses follow from equilibrium and
from the bars having the same total strain.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np
from scipy.optimize import brentq

from part1 import integrate

from .two_bar import Bar, RambergOsgood


@dataclass(frozen=True)
class BarsHistory:
    """What happened over a dwell. Entry `i` of every array is the value at `hours[i]`; the
    first index of `stress` and `creep_strain` is the bar."""

    hours: np.ndarray
    stress: np.ndarray  # MPa
    creep_strain: np.ndarray  # accumulated in this dwell
    total_strain: np.ndarray  # the strain all bars share, including what loading left


@dataclass(frozen=True)
class Bars:
    """Bars in parallel. `mean stress` below is the total load over the total section, so the
    shares are expected to add to one."""

    bars: tuple[Bar, ...]

    @property
    def shares(self) -> np.ndarray:
        return np.array([bar.share for bar in self.bars])

    @property
    def moduli(self) -> np.ndarray:
        return np.array([bar.material.modulus for bar in self.bars])

    def total_strain(
        self, mean_stress: float, creep_strains: Sequence[float], mismatch: Sequence[float]
    ) -> float:
        """The strain every bar has, from equilibrium."""
        stiffness = self.shares * self.moduli
        inelastic = np.asarray(creep_strains) + np.asarray(mismatch)
        return float((mean_stress + stiffness @ inelastic) / stiffness.sum())

    def stresses(
        self,
        mean_stress: float,
        creep_strains: Sequence[float],
        mismatch: Sequence[float] | None = None,
    ) -> np.ndarray:
        """The stress in each bar. `mismatch[i]` is the strain bar `i` carries besides elastic
        and creep strain at the start of the dwell (plastic strain from loading, thermal
        expansion); all zero after elastic loading."""
        mismatch = np.zeros(len(self.bars)) if mismatch is None else np.asarray(mismatch)
        strain = self.total_strain(mean_stress, creep_strains, mismatch)
        return self.moduli * (strain - np.asarray(creep_strains) - mismatch)

    def simulate(
        self, mean_stress: float, hours: float, mismatch: Sequence[float] | None = None
    ) -> BarsHistory:
        """Hold `mean_stress` for `hours` and let every bar creep."""
        count = len(self.bars)
        mismatch = np.zeros(count) if mismatch is None else np.asarray(mismatch)

        def rates(creep: np.ndarray) -> list[float]:
            stress = self.stresses(mean_stress, creep, mismatch)
            return [
                bar.creep_rate(s, c) for bar, s, c in zip(self.bars, stress, creep, strict=True)
            ]

        times, creep = integrate(rates, [0.0] * count, hours)
        stress = np.array([self.stresses(mean_stress, c, mismatch) for c in creep]).T
        strain = np.array([self.total_strain(mean_stress, c, mismatch) for c in creep])
        return BarsHistory(times, stress, creep.T, strain)


def norton_steady(
    mean_stress: float, shares: Sequence[float], coefficients: Sequence[float], exponent: float
) -> np.ndarray:
    """Steady-state stresses for Norton creep with a common exponent (statement M4): each bar
    carries stress in proportion to A_i^(-1/n), its strength at a given creep rate."""
    strength = np.asarray(coefficients) ** (-1.0 / exponent)
    return mean_stress * strength / (np.asarray(shares) @ strength)


def over_strains(
    start_stresses: Sequence[float], steady_stresses: Sequence[float], moduli: Sequence[float]
) -> np.ndarray:
    """Elastic over-strain of each bar at the start of the dwell: its stress above its
    steady-state stress, over its modulus. The spread of these, largest less smallest, bounds
    how far any bar's creep strain can depart from the steady-state line (statement M1)."""
    return (np.asarray(start_stresses) - np.asarray(steady_stresses)) / np.asarray(moduli)


def load_together(
    mean_stress: float, shares: Sequence[float], curves: Sequence[RambergOsgood]
) -> tuple[float, np.ndarray, np.ndarray]:
    """Load the bars together, in one go, up to `mean_stress`, each following its own tensile
    curve. Returns the common strain, the stress in each bar and the plastic strain in each
    bar. Pass the plastic strains to `Bars.simulate` as the mismatch."""

    def unbalanced(strain: float) -> float:
        carried = sum(s * c.stress(strain) for s, c in zip(shares, curves, strict=True))
        return carried - mean_stress

    # the common strain is between the purely elastic value and a generous multiple of it
    elastic = mean_stress / sum(s * c.modulus for s, c in zip(shares, curves, strict=True))
    upper = elastic
    while unbalanced(upper) < 0.0:
        upper *= 2.0
    strain = brentq(unbalanced, elastic, upper, xtol=1e-15, rtol=1e-14)
    stress = np.array([curve.stress(strain) for curve in curves])
    plastic = np.array([c.plastic_strain(s) for c, s in zip(curves, stress, strict=True)])
    return strain, stress, plastic


def proof_stress(
    shares: Sequence[float], curves: Sequence[RambergOsgood], offset: float = 0.002
) -> float:
    """The mean stress at which the bars loaded together show a plastic strain of `offset`,
    measured as a test does: total strain less mean stress over the initial modulus."""
    modulus = sum(s * c.modulus for s, c in zip(shares, curves, strict=True))

    def mean_stress(strain: float) -> float:
        return sum(s * c.stress(strain) for s, c in zip(shares, curves, strict=True))

    def beyond_offset(strain: float) -> float:
        return strain - mean_stress(strain) / modulus - offset

    strain = brentq(beyond_offset, offset, 1.0, xtol=1e-15, rtol=1e-14)
    return mean_stress(strain)
