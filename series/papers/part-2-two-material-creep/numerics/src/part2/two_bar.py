"""Two bars of different materials joined at their ends, so that they share one strain while
they carry a fixed load between them (`IsTwoBar` in the Lean definitions).

The solver integrates the physics as stated: each bar creeps at the rate its own law gives at
its own stress, and at every instant the two stresses follow from equilibrium and from the
bars having the same total strain. It does not use the reduction to one relaxation equation
that the theorems are built on, so agreement with the closed forms below is a test of both.

Creep in compression mirrors creep in tension (the rate is an odd function of stress). Creep
damage accumulates in tension only.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from scipy.optimize import brentq
from scipy.special import hyp2f1

from part1 import Material, integrate


@dataclass(frozen=True)
class Bar:
    """One bar: what it is made of and its share of the total cross-section."""

    material: Material
    share: float

    def __post_init__(self) -> None:
        if self.share <= 0.0:
            raise ValueError(f"a bar's share of the cross-section must be positive: {self.share}")

    def creep_rate(self, stress: float, creep_strain: float = 0.0) -> float:
        """Creep strain rate per hour, negative in compression."""
        return math.copysign(self.material.creep.rate(abs(stress), abs(creep_strain)), stress)

    def damage_rate(self, stress: float, creep_strain: float = 0.0) -> float:
        """Creep damage rate per hour (ductility exhaustion); zero in compression."""
        return self.material.rates(stress, abs(creep_strain)).damage if stress > 0.0 else 0.0


@dataclass(frozen=True)
class TwoBarHistory:
    """What happened in the two bars over a dwell. Entry `i` of every array is the value at
    `hours[i]`; the first index of `stress`, `creep_strain` and `damage` is the bar (0 or 1)."""

    hours: np.ndarray
    stress: np.ndarray  # MPa
    creep_strain: np.ndarray  # accumulated in this dwell
    damage: np.ndarray  # creep damage accumulated in this dwell


@dataclass(frozen=True)
class TwoBar:
    """Two bars in parallel. `mean stress` below is the total load over the total section."""

    first: Bar
    second: Bar

    @property
    def bars(self) -> tuple[Bar, Bar]:
        return (self.first, self.second)

    def follow_up(self, bar: int = 1) -> float:
        """Elastic follow-up factor seen by `bar` (0 or 1): one plus the ratio of its axial
        stiffness to its partner's. Statement R2."""
        own, partner = self.bars[bar], self.bars[1 - bar]
        return 1.0 + own.share * own.material.modulus / (partner.share * partner.material.modulus)

    def stresses(
        self, mean_stress: float, creep_strains: tuple[float, float], mismatch: float = 0.0
    ) -> tuple[float, float]:
        """The two stresses, from equilibrium and equal total strain.

        `mismatch` is the strain by which the stress-free length of the second bar exceeds
        that of the first at the start of the dwell: zero after elastic loading.
        """
        (share_1, modulus_1), (share_2, modulus_2) = (
            (bar.share, bar.material.modulus) for bar in self.bars
        )
        # share_1 s1 + share_2 s2 = mean stress;  s1/E1 - s2/E2 = c2 - c1 + mismatch
        gap = creep_strains[1] - creep_strains[0] + mismatch
        stress_2 = (mean_stress / share_1 - modulus_1 * gap) / (
            modulus_1 / modulus_2 + share_2 / share_1
        )
        return (mean_stress - share_2 * stress_2) / share_1, stress_2

    def simulate(self, mean_stress: float, hours: float, mismatch: float = 0.0) -> TwoBarHistory:
        """Hold `mean_stress` for `hours` and let both bars creep."""

        def rates(state: np.ndarray) -> tuple[float, float, float, float]:
            creep = (state[0], state[1])
            stress = self.stresses(mean_stress, creep, mismatch)
            return (
                self.first.creep_rate(stress[0], creep[0]),
                self.second.creep_rate(stress[1], creep[1]),
                self.first.damage_rate(stress[0], creep[0]),
                self.second.damage_rate(stress[1], creep[1]),
            )

        times, states = integrate(rates, (0.0, 0.0, 0.0, 0.0), hours)
        stress = np.array(
            [self.stresses(mean_stress, (c1, c2), mismatch) for c1, c2 in states[:, :2]]
        ).T
        return TwoBarHistory(times, stress, states[:, :2].T, states[:, 2:].T)

    def single_point(
        self, bar: int, start_stress: float, steady_stress: float, hours: float
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """The single-point equation with primary load for `bar` (0 or 1), from `start_stress` on
        either side of `steady_stress`: the stress moves at -(modulus / follow-up factor) times
        the creep rate in excess of that at `steady_stress`. Returns stress, creep strain and
        damage at the hours of `simulate` for the same dwell. It bounds the bar from above if it
        sheds stress and from below if it gains stress (statements S3, S4, S8, S9)."""
        own = self.bars[bar]
        stiffness = own.material.modulus / self.follow_up(bar)
        steady_rate = own.creep_rate(steady_stress)

        def rates(state: np.ndarray) -> tuple[float, float, float]:
            rate = own.creep_rate(state[0])
            return -stiffness * (rate - steady_rate), rate, own.damage_rate(state[0])

        _, states = integrate(rates, (start_stress, 0.0, 0.0), hours)
        return states[:, 0], states[:, 1], states[:, 2]

    def steady_stresses(self, mean_stress: float) -> tuple[float, float]:
        """The stresses at which both bars creep at the same rate under a tensile load, found
        numerically (for laws without hardening). `norton_steady_stresses` is the closed form
        for Norton creep with a common exponent."""
        if mean_stress <= 0.0:
            raise ValueError(f"the steady state needs a tensile load, got {mean_stress}")

        def partner(stress_2: float) -> float:
            return (mean_stress - self.second.share * stress_2) / self.first.share

        def law(stress_2: float) -> float:  # the redistribution law of the Lean file
            return self.second.creep_rate(stress_2) - self.first.creep_rate(partner(stress_2))

        stress_2 = brentq(law, 0.0, mean_stress / self.second.share, xtol=1e-13, rtol=1e-14)
        return partner(stress_2), stress_2


def norton_steady_stresses(
    mean_stress: float,
    shares: tuple[float, float],
    coefficients: tuple[float, float],
    exponent: float,
) -> tuple[float, float]:
    """Steady-state stresses for Norton creep with a common exponent (statements N1, N2):
    the classical two-bar solution, in which the bar that creeps more slowly at a given
    stress carries the higher stress."""
    ratio = (coefficients[1] / coefficients[0]) ** (1.0 / exponent)
    stress_2 = mean_stress / (shares[0] * ratio + shares[1])
    return stress_2 * ratio, stress_2


def matching_modulus_ratio(coefficients: tuple[float, float], exponent: float) -> float:
    """The ratio E2/E1 at which elastic loading already gives the steady-state stresses, so
    that nothing redistributes: (A1/A2)^(1/n). With a larger ratio the second bar starts above
    its steady-state stress and sheds stress; with a smaller one it picks stress up (N3)."""
    return (coefficients[0] / coefficients[1]) ** (1.0 / exponent)


def strain_per_time_constant(
    mean_stress: float,
    shares: tuple[float, float],
    moduli: tuple[float, float],
    coefficients: tuple[float, float],
    exponent: float,
) -> float:
    """Steady-state creep strain accumulated in one time constant of the approach to the
    steady state (Norton creep, common exponent). It contains no creep coefficient beyond
    their ratio: (share_1/E2 + share_2/E1) * s1* * s2* / (n * mean stress)."""
    steady = norton_steady_stresses(mean_stress, shares, coefficients, exponent)
    compliance = shares[0] / moduli[1] + shares[1] / moduli[0]
    return compliance * steady[0] * steady[1] / (exponent * mean_stress)


def strength_ratio_needed(layer_share: float, reduction: float, exponent: float) -> float:
    """The creep strength of a uniform layer over that of the bulk at which the layer lowers the
    steady creep rate of the section by `reduction`: the two-bar steady state solved for the
    ratio, 1 + (reduction^(1/n) - 1) / layer_share (statement L1a)."""
    return 1.0 + (reduction ** (1.0 / exponent) - 1.0) / layer_share


def tensile_ratio_needed(layer_share: float, specimen_proof: float, bulk_proof: float) -> float:
    """The stress of a uniform layer over that of the bulk when a specimen with the layer is at
    its proof stress `specimen_proof`, if the bulk then carries its own proof stress
    `bulk_proof`: the specimen carries the area mean of the two."""
    return 1.0 + (specimen_proof / bulk_proof - 1.0) / layer_share


def thin_layer_clock(ratio: float, exponent: float) -> float:
    """Closed-form clock of a thin layer stretched by a thick substrate that creeps at its
    steady rate. With y the layer stress over its steady-state value and
    tau = E_layer * (steady rate) * time / (steady layer stress), dy/dtau = 1 - y^n, so
    tau(y) - tau(y0) = H(y) - H(y0) with H(y) = y * 2F1(1, 1/n; 1 + 1/n; y^n). For y < 1."""
    if not 0.0 <= ratio < 1.0:
        raise ValueError(f"the closed form is for a layer below its steady stress, got {ratio}")
    return ratio * hyp2f1(1.0, 1.0 / exponent, 1.0 + 1.0 / exponent, ratio**exponent)


@dataclass(frozen=True)
class RambergOsgood:
    """A monotonic tensile curve: strain = stress / modulus + (stress / strength)^exponent."""

    modulus: float
    strength: float
    exponent: float

    def plastic_strain(self, stress: float) -> float:
        return (stress / self.strength) ** self.exponent

    def stress(self, strain: float) -> float:
        """The stress at a total strain (the curve inverted)."""
        return brentq(
            lambda stress: stress / self.modulus + self.plastic_strain(stress) - strain,
            0.0,
            self.modulus * strain,
            xtol=1e-12,
            rtol=1e-14,
        )


def loading_mismatch(
    mean_stress: float, shares: tuple[float, float], curves: tuple[RambergOsgood, RambergOsgood]
) -> float:
    """The mismatch strain left by loading the two bars together, in one go, up to
    `mean_stress`, when each follows its own tensile curve: the plastic strain of the second
    bar less that of the first. Pass it to `TwoBar.simulate` to start a dwell from the stresses
    that plastic loading leaves."""

    def unbalanced(strain: float) -> float:
        return sum(s * c.stress(strain) for s, c in zip(shares, curves, strict=True)) - mean_stress

    # the common strain is between the purely elastic value and a generous multiple of it
    elastic = mean_stress / sum(s * c.modulus for s, c in zip(shares, curves, strict=True))
    upper = elastic
    while unbalanced(upper) < 0.0:
        upper *= 2.0
    strain = brentq(unbalanced, elastic, upper, xtol=1e-15, rtol=1e-14)
    stress = [curve.stress(strain) for curve in curves]
    return curves[1].plastic_strain(stress[1]) - curves[0].plastic_strain(stress[0])
