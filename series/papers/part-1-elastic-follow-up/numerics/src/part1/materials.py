"""Material behaviour at one point: how fast a material creeps, how much creep strain it can
take before it fails, and how stiff it is.

Everything here is for tensile stress at one fixed temperature (the temperature is part of a
law's constants). Units, as everywhere in the package: stress in MPa, time in hours, strain as
a fraction (0.01 is one per cent).
"""

from __future__ import annotations

import math
from dataclasses import dataclass, replace
from typing import NamedTuple

# A hardening law of the form rate ∝ strain^(-h) is infinite at zero creep strain. Such a law
# is evaluated as if the creep strain were at least this value, which makes every rate finite,
# so the solvers can start a dwell from exactly zero creep strain and need no special start.
# The published 316H law reaches this strain in under 1e-13 hours at 60 MPa and faster at
# higher stress, so dwell results do not depend on the value (tests/test_dwell.py checks a
# dwell from zero strain against the exact creep curve).
_SMALLEST_STRAIN = 1e-12


@dataclass(frozen=True)
class CreepLaw:
    """How fast a material creeps: the creep strain rate at a given stress, once a given
    creep strain has accumulated (the strain-hardening rule).

    Build a law with `from_creep_curve` or `norton`, combine laws with `fastest_of`, and
    multiply every rate by a constant with `scaled`.
    """

    # The rate is the largest of the terms  coefficient * stress^p * strain^(-h),
    # one tuple (coefficient, p, h) per term. No terms means the material does not creep.
    _terms: tuple[tuple[float, float, float], ...]

    @classmethod
    def from_creep_curve(
        cls, coefficient: float, stress_exponent: float, time_exponent: float = 1.0
    ) -> CreepLaw:
        """The law whose creep curve at constant stress is

            creep strain = coefficient * stress^stress_exponent * time^time_exponent.

        `time_exponent` is 1 for steady creep and between 0 and 1 for primary creep, whose
        rate falls as strain accumulates.
        """
        if coefficient <= 0.0:
            raise ValueError(f"creep coefficient must be positive, got {coefficient}")
        if not 0.0 < time_exponent <= 1.0:
            raise ValueError(f"time exponent must be in (0, 1], got {time_exponent}")
        # Eliminating time between the curve and its time derivative gives
        #   rate = q * c^(1/q) * stress^(p/q) * strain^(-(1 - q)/q),   q = time_exponent.
        q = time_exponent
        return cls(((q * coefficient ** (1.0 / q), stress_exponent / q, (1.0 - q) / q),))

    @classmethod
    def norton(cls, coefficient: float, exponent: float) -> CreepLaw:
        """Norton's law, rate = coefficient * stress^exponent, with no hardening."""
        return cls.from_creep_curve(coefficient, exponent)

    @classmethod
    def fastest_of(cls, *laws: CreepLaw) -> CreepLaw:
        """The law that creeps, at every stress and strain, at the rate of the fastest of
        `laws`. Primary creep that gives way to secondary creep is the faster of the two."""
        return cls(tuple(term for law in laws for term in law._terms))

    def scaled(self, factor: float) -> CreepLaw:
        """The same law with every creep rate multiplied by `factor` (a faster or slower
        cast of the same material)."""
        if factor <= 0.0:
            raise ValueError(f"creep-rate factor must be positive, got {factor}")
        return CreepLaw(tuple((factor * c, p, h) for c, p, h in self._terms))

    def rate(self, stress: float, creep_strain: float = 0.0) -> float:
        """Creep strain rate per hour at `stress` after `creep_strain` has accumulated.

        Finite and non-negative for every input; zero when the stress is zero or compressive.
        """
        if stress <= 0.0:
            return 0.0
        strain = max(creep_strain, _SMALLEST_STRAIN)
        return max((c * stress**p * strain**-h for c, p, h in self._terms), default=0.0)


NO_CREEP = CreepLaw(())
"""The law of a material that does not creep."""


@dataclass(frozen=True)
class Ductility:
    """Creep ductility: the creep strain a material can take before it fails. It depends on
    how fast the material is creeping and on the stress:

        ductility = coefficient * rate^rate_exponent * stress^(-stress_exponent),
        but never below `lower_shelf` and never above `upper_shelf`.

    This is the stress-modified ductility form with constant shelves (`smdeShelved` in the
    Lean definitions). With `stress_exponent = 0` it is a curve of ductility against rate.
    """

    coefficient: float
    rate_exponent: float
    stress_exponent: float = 0.0
    lower_shelf: float = 0.0
    upper_shelf: float = math.inf

    @classmethod
    def constant(cls, value: float) -> Ductility:
        """A ductility that is the same at every rate and stress."""
        return cls(coefficient=value, rate_exponent=0.0, lower_shelf=value, upper_shelf=value)

    @classmethod
    def from_knee(
        cls,
        *,
        lower_shelf: float,
        knee_rate: float,
        rate_exponent: float,
        upper_shelf: float = math.inf,
        stress_exponent: float = 0.0,
        knee_stress: float = 1.0,
    ) -> Ductility:
        """The curve described the way ductility plots are read: it sits on `lower_shelf`
        up to the strain rate `knee_rate`, then rises with slope `rate_exponent` (on
        logarithmic axes) until it reaches `upper_shelf`.

        A curve that also depends on stress has its knee at `knee_rate` when the stress is
        `knee_stress`.
        """
        coefficient = lower_shelf * knee_rate**-rate_exponent * knee_stress**stress_exponent
        return cls(coefficient, rate_exponent, stress_exponent, lower_shelf, upper_shelf)

    def without_shelves(self) -> Ductility:
        """The same curve with no lower and no upper shelf: a power law at every rate."""
        return replace(self, lower_shelf=0.0, upper_shelf=math.inf)

    def at(self, rate: float, stress: float) -> float:
        """Ductility at creep strain rate `rate` (per hour) and stress `stress`."""
        return min(self.upper_shelf, max(self.lower_shelf, self._between_shelves(rate, stress)))

    def is_rate_dependent(self, rate: float, stress: float) -> bool:
        """Whether the ductility at this rate and stress is strictly between the shelves,
        so that a change of creep rate changes it."""
        return self.lower_shelf < self._between_shelves(rate, stress) < self.upper_shelf

    def _between_shelves(self, rate: float, stress: float) -> float:
        if rate <= 0.0 or stress <= 0.0:
            return 0.0
        return self.coefficient * rate**self.rate_exponent * stress**-self.stress_exponent


class PointRates(NamedTuple):
    """Rates per hour at one material point."""

    creep: float  # creep strain rate
    damage: float  # creep damage rate: creep strain rate / ductility
    rate_dependent_damage: float  # `damage` while the ductility is between its shelves, else 0


@dataclass(frozen=True)
class Material:
    """What the models need to know about a material at one temperature.

    `modulus` converts strain into stress. Use Young's modulus when stress and strain are
    uniaxial, and the effective modulus (`effective_modulus`) when they are von Mises
    equivalents, as in R5.
    """

    modulus: float
    creep: CreepLaw
    ductility: Ductility

    @classmethod
    def elastic(cls, modulus: float) -> Material:
        """A material that does not creep and so accumulates no creep damage."""
        return cls(modulus, NO_CREEP, Ductility.constant(math.inf))

    def with_creep_scaled(self, factor: float) -> Material:
        """The same material with every creep rate multiplied by `factor`."""
        return replace(self, creep=self.creep.scaled(factor))

    def rates(self, stress: float, creep_strain: float) -> PointRates:
        """Creep and damage rates at `stress` after `creep_strain` has accumulated.

        Damage is ductility exhaustion: it grows at the creep strain rate divided by the
        ductility at that rate and stress.
        """
        creep = self.creep.rate(stress, creep_strain)
        if creep == 0.0:
            return PointRates(0.0, 0.0, 0.0)
        damage = creep / self.ductility.at(creep, stress)
        rate_dependent = damage if self.ductility.is_rate_dependent(creep, stress) else 0.0
        return PointRates(creep, damage, rate_dependent)


def effective_modulus(youngs_modulus: float, poisson_ratio: float) -> float:
    """The modulus that relates von Mises equivalent stress to equivalent creep strain in
    stress relaxation, 3E / (2 (1 + nu)), as used in R5."""
    return 3.0 * youngs_modulus / (2.0 * (1.0 + poisson_ratio))
