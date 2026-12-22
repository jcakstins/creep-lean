"""A layered section cycled with a tensile dwell (statements F, H and K of
`lean/Part5/CyclicDwell.lean`).

The section is a stack of slices that share one strain. Each slice is elastic and perfectly
plastic with its own yield stress, and creeps by Norton's law with its own coefficient.

Units. Unlike the rest of the package this module is dimensionless, because every result of
Part V is a ratio to the homogeneous case. Stress is in units of the bulk yield stress,
strain in units of the bulk yield strain (so the modulus is one), and time in units of
`1 / (E A sy^(n-1))` for the bulk's modulus, Norton coefficient and yield stress. A slice has
a yield stress `h` and a creep law `|s|^(n-1) s / k`; the bulk has `h = k = 1`.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def clamp(yield_stress, stress):
    """The stress of an elastic, perfectly plastic slice after an elastic trial `stress`."""
    return np.clip(stress, -np.asarray(yield_stress), yield_stress)


def relax(start, time, creep_factor, exponent):
    """Stress after a strain-controlled dwell of length `time` from the stress `start`, for
    the law `|s|^(n-1) s / k` (odd in the stress, so zero stays zero)."""
    start = np.asarray(start, dtype=float)
    size = np.abs(start)
    with np.errstate(divide="ignore"):
        relaxed = (size ** (1 - exponent) + (exponent - 1) * time / creep_factor) ** (
            1 / (1 - exponent)
        )
    return np.sign(start) * np.where(size > 0, relaxed, 0.0)


def steady_start(yield_stress, stress_range):
    """The steady start-of-dwell stress of a slice (statements K1 and K3): its yield stress
    if that is at most half the elastic stress range, otherwise the range less the yield
    stress, or zero."""
    yield_stress = np.asarray(yield_stress, dtype=float)
    return np.maximum(0.0, np.minimum(yield_stress, stress_range - yield_stress))


def steady_creep(yield_stress, creep_factor, stress_range, dwell, exponent):
    """Creep strain of one dwell in the steady cycle of a slice under strain control."""
    start = steady_start(yield_stress, stress_range)
    return start - relax(start, dwell, creep_factor, exponent)


def rate_crossover_time(start_layer, start_bulk, creep_factor, exponent):
    """The time in a strain-controlled dwell at which a slice that creeps `creep_factor`
    times more slowly than the bulk, and starts below `creep_factor^(1/n)` times the bulk's
    stress, overtakes the bulk in creep rate. Infinite if it starts no higher than the bulk
    would need; zero or negative means it is ahead from the start."""
    n, k = exponent, creep_factor
    top = k ** ((n - 1) / n) * start_layer ** (1 - n) - start_bulk ** (1 - n)
    return top / ((n - 1) * (1 - k ** (-1 / n)))


@dataclass(frozen=True)
class SliceCycles:
    """Cycle-by-cycle record of slices under strain control: one row a cycle, one column a
    slice."""

    start: np.ndarray  # start-of-dwell stress
    creep: np.ndarray  # creep strain of the dwell
    plastic_tension: np.ndarray  # plastic strain on loading
    plastic_compression: np.ndarray  # plastic strain on unloading (a positive number)
    bottom: np.ndarray  # stress at the bottom of the cycle


def cycle_slices(yield_stress, creep_factor, strain_range, dwell, cycles, exponent):
    """Cycle slices between zero strain and `strain_range` with a dwell at the top. Under
    strain control the slices do not affect one another (statement F9), so each is followed
    by its own return map with the exact relaxation of the dwell."""
    h = np.atleast_1d(np.asarray(yield_stress, dtype=float))
    k = np.broadcast_to(np.asarray(creep_factor, dtype=float), h.shape)
    stress = np.zeros_like(h)
    rows = {name: [] for name in ("start", "creep", "up", "down", "bottom")}
    for _ in range(cycles):
        trial = stress + strain_range
        top = clamp(h, trial)
        end = relax(top, dwell, k, exponent)
        down = end - strain_range
        stress = clamp(h, down)
        rows["start"].append(top)
        rows["creep"].append(top - end)
        rows["up"].append(trial - top)
        rows["down"].append(stress - down)
        rows["bottom"].append(stress)
    return SliceCycles(
        *(np.array(rows[name]) for name in ("start", "creep", "up", "down", "bottom"))
    )


class Section:
    """Slices in parallel, in series with an elastic structure that gives the section the
    follow-up factor `follow_up`. The remote displacement is controlled. With a follow-up
    factor above one the slices are coupled through the mean stress, and the dwell is
    integrated numerically."""

    def __init__(self, fractions, yield_stress, creep_factor, exponent, follow_up=1.0):
        self.fractions = np.asarray(fractions, dtype=float)
        self.yield_stress = np.asarray(yield_stress, dtype=float)
        self.creep_factor = np.asarray(creep_factor, dtype=float)
        self.exponent = exponent
        self.follow_up = follow_up
        self.plastic = np.zeros_like(self.fractions)
        self.creep = np.zeros_like(self.fractions)
        self.strain = 0.0

    def stress(self, strain=None):
        strain = self.strain if strain is None else strain
        return clamp(self.yield_stress, strain - self.plastic - self.creep)

    def mean_stress(self, strain=None) -> float:
        return float(self.fractions @ self.stress(strain))

    def remote(self, strain) -> float:
        """Remote displacement, as a strain, that goes with a strain of the section."""
        return strain + (self.follow_up - 1.0) * self.mean_stress(strain)

    def ramp(self, remote):
        """Move the remote displacement to `remote` without creep, and return the stresses."""
        self.strain = brentq(
            lambda strain: self.remote(strain) - remote,
            self.strain - 50.0,
            self.strain + 50.0,
            xtol=1e-13,
            rtol=1e-13,
        )
        stress = self.stress()
        self.plastic = self.strain - self.creep - stress
        return stress

    def dwell(self, time):
        """Hold the remote displacement for `time`. Returns the stresses at the start and
        the end and the creep strain of each slice."""
        start = self.stress()
        feedback = 1.0 - 1.0 / self.follow_up

        def rate(_, stress):
            creep = np.abs(stress) ** (self.exponent - 1) * stress / self.creep_factor
            return feedback * float(self.fractions @ creep) - creep

        end = solve_ivp(rate, (0.0, time), start, method="Radau", rtol=1e-10, atol=1e-13).y[:, -1]
        drop = float(self.fractions @ (start - end))
        self.strain += (self.follow_up - 1.0) * drop
        creep = (self.follow_up - 1.0) * drop + (start - end)
        self.creep = self.creep + creep
        return start, end, creep

    def unload(self):
        """The stresses left when the load is taken off (mean stress zero)."""
        strain = brentq(self.mean_stress, self.strain - 50.0, self.strain + 50.0, xtol=1e-13)
        return self.stress(strain)


def hardening_start(
    saturated,
    creep_factor,
    strain_range,
    dwell,
    cycles,
    exponent,
    first_yield=0.6,
    rate=2.0,
    steps=300,
):
    """Start-of-dwell stress after `cycles` cycles of slices with Armstrong-Frederick
    kinematic hardening in place of perfect plasticity: first yield at `first_yield` times
    the saturated strength, and a back stress that saturates at the rest. A check of the
    perfectly plastic model against a hardening law with a gradual yield; explicit steps."""
    h = np.atleast_1d(np.asarray(saturated, dtype=float))
    k = np.broadcast_to(np.asarray(creep_factor, dtype=float), h.shape)
    size = first_yield * h
    modulus = rate * (1.0 - first_yield) * h
    stress, back = np.zeros_like(h), np.zeros_like(h)
    top = stress
    for _ in range(cycles):
        for step in (strain_range / steps, -strain_range / steps):
            for _ in range(steps):
                trial = stress + step
                over = np.abs(trial - back) - size
                sign = np.sign(trial - back)
                flow = np.where(over > 0, over / (1.0 + modulus - sign * rate * back), 0.0)
                stress = trial - sign * flow
                back = back + modulus * sign * flow - rate * back * flow
            if step > 0:
                top = stress
                stress = relax(stress, dwell, k, exponent)
    return top
