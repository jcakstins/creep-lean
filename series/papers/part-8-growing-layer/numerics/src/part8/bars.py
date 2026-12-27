"""A test bar with a layer under a tension above the yield stress of its metal: two bars side by
side with one strain (`IsLayered.whole_life_of_yield` in `lean/Part8/Layer.lean`).

The metal hardens in a straight line: its yield stress rises by `hardening` for each unit of plastic
strain. The layer flows at its own yield stress. The thesis gives no hardening of the metal, so it
is a choice here."""

from __future__ import annotations

from dataclasses import dataclass
from typing import NamedTuple

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from part7.carburised import (
    BULK_MODULUS,
    BULK_YIELD,
    LAYER_MODULUS,
    LAYER_SLOWER,
    LAYER_YIELD,
    homogeneous_rate,
)

from .thin import steady_stress


class History(NamedTuple):
    """The stress of the layer in MPa, its creep strain and the plastic strain of the metal at each
    time, all after the load has come."""

    stress: np.ndarray
    creep: np.ndarray
    plastic: np.ndarray


@dataclass(frozen=True)
class Bars:
    """The bar under this tension in MPa, whose layer takes this `share` of the area. `hardening` is
    in MPa."""

    tension: float
    share: float
    hardening: float

    def metal(self, stress: float) -> float:
        """The stress of the metal beside a layer with this stress."""
        return (self.tension - self.share * stress) / (1 - self.share)

    def flowed(self, stress: float) -> float:
        """The plastic strain of the metal after its first load up to this stress."""
        return max(stress - BULK_YIELD, 0.0) / self.hardening

    @property
    def _compliance(self) -> float:
        """The strain by which the layer lags for each MPa that it gains, K."""
        return 1 / LAYER_MODULUS + self.share / (1 - self.share) / BULK_MODULUS

    @property
    def start(self) -> float:
        """The stress of a layer that is there before the load, when the load has come."""

        def apart(stress: float) -> float:
            metal = self.metal(stress)
            return stress / LAYER_MODULUS - metal / BULK_MODULUS - self.flowed(metal)

        return LAYER_YIELD if apart(LAYER_YIELD) < 0 else brentq(apart, 0, LAYER_YIELD)

    @property
    def steady(self) -> float:
        """The stress at which the layer creeps as fast as the metal beside it."""
        ratio = steady_stress()
        return ratio * self.tension / (1 - self.share + self.share * ratio)

    @property
    def elastic(self) -> float:
        """The most that the layer that was there before creeps more than one that forms under load,
        if the metal does not flow again."""
        steady, start = self.steady, self.start
        grown = (1 / BULK_MODULUS - 1 / LAYER_MODULUS) * (steady - self.tension)
        return self._compliance * (start - self.tension) + grown

    @property
    def still_to_flow(self) -> float:
        """The plastic strain that the metal beside the layer that was there before has still to do
        when the load has come."""
        return self.flowed(self.tension) - self.flowed(self.metal(self.start))

    def run(self, hours: np.ndarray, *, before: bool) -> History:
        """The bar whose layer was there before the load, or forms at once after it."""
        first = self.start if before else self.tension
        done = self.flowed(self.metal(self.start) if before else self.tension)

        def rates(_time: float, now: np.ndarray) -> list[float]:
            stress, plastic = now[0], now[2]
            metal = self.metal(stress)
            creep = homogeneous_rate(stress) / LAYER_SLOWER
            faster = homogeneous_rate(metal) - creep
            flows = faster < 0 and metal >= BULK_YIELD + self.hardening * plastic - 1e-6
            extra = self.share / (1 - self.share) / self.hardening if flows else 0.0
            gain = faster / (self._compliance + extra)
            return [gain, creep, -extra * gain]

        found = solve_ivp(
            rates, (0, hours[-1]), [first, 0.0, done], "LSODA", hours, rtol=1e-9, atol=1e-13
        )
        return History(*found.y)
