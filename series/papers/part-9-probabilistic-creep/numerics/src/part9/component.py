"""The damage at a point of a component for every cast, from one analysis of a reference metal
(`lean/Part9/Scatter.lean`). The loads and thermal strains are steady."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

import numpy as np

from part7.materials import Band
from part7.one_run import OneRun

Law = Callable[[np.ndarray], np.ndarray]


@dataclass(frozen=True)
class PointDamage:
    """The damage at one point against time, in the reference metal, from the first of the `times`
    on. Between two times it follows a power of time, and before the first it grows evenly."""

    times: np.ndarray
    damage: np.ndarray

    def at(self, time: np.ndarray | float) -> np.ndarray:
        """The damage at any time up to the last."""
        time = np.asarray(time, dtype=float)
        if np.any(time > self.times[-1] * (1 + 1e-12)):
            raise ValueError(f"the analysis ends at {self.times[-1]}")
        inside = np.exp(np.interp(np.log(time), np.log(self.times), np.log(self.damage)))
        return np.where(time < self.times[0], self.damage[0] * time / self.times[0], inside)

    def weight_of_life(self, time: np.ndarray | float) -> np.ndarray:
        """The damage rate over the mean damage rate so far. It is the share of the scatter of the
        life, and one minus it that of the ductility (`weights`)."""
        logs, time = np.log(self.times), np.asarray(time, dtype=float)
        slopes = np.diff(np.log(self.damage)) / np.diff(logs)
        inside = np.interp(np.log(time), (logs[1:] + logs[:-1]) / 2, slopes)
        return np.where(time < self.times[0], 1.0, inside)

    @property
    def mean_rate_falls(self) -> bool:
        """Whether the mean damage rate never rises, which the limits need (`Slowing`)."""
        mean = self.damage / self.times
        return bool(np.all(np.diff(mean) <= 1e-9 * mean[1:]))

    def cast(
        self, time: float, life: np.ndarray | float, ductility: np.ndarray | float
    ) -> np.ndarray:
        """The damage of the cast with these ratios of the life and the ductility
        (`damage_of_cast`)."""
        return self.at(np.asarray(ductility) / life * time) / ductility


def metal(exponent: float, constant: float, modulus: float) -> Band:
    """The metal that creeps at the rate `constant * stress**exponent`, for stresses in units of the
    modulus."""
    return Band(exponent=exponent, factor=1.0, middle=constant * modulus**exponent)


def equivalent_stress(one: OneRun, speed: float = 1.0) -> np.ndarray:
    """The equivalent stress, over the modulus, at each time and point of the analysis of a metal
    that creeps `speed` times as fast as the reference."""
    points = np.broadcast_to(speed, (len(one.steps), len(one.weight)))
    creep = one.forward(points).creep
    active = (one.elastic + one.relax(creep)) @ one.flow.projector
    return one.flow.scale * np.linalg.norm(active, axis=-1)


def damage_history(times: np.ndarray, stress: np.ndarray, life: Law) -> np.ndarray:
    """The damage at each time after the first, for a history of the stress at a point and the life
    in a test at each stress. The stress follows a power of time in each step, with the first step
    from the time zero taken as a straight line."""
    rate = 1 / life(stress)
    first = (rate[0] + rate[1]) / 2 * times[1]
    low, high, start, end = rate[1:-1], rate[2:], times[1:-1], times[2:]
    power = np.log(high / low) / np.log(end / start) + 1
    ratio = np.log(end / start)
    with np.errstate(divide="ignore", invalid="ignore"):
        grown = np.where(np.abs(power) * ratio < 1e-6, ratio, np.expm1(power * ratio) / power)
    return np.cumsum(np.concatenate([[first], low * start * grown]))
