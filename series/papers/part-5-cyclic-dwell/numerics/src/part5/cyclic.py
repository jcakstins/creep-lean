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
    stress, overtakes the bulk in creep rate. Zero or negative means it is ahead from the
    start."""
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


def stress_rates(stress, fractions, creep_factor, exponent, follow_up):
    """The stress rate of every slice in a dwell (statement F6): what the mean creep rate of the
    section feeds back, less the creep rate of the slice itself."""
    creep = np.abs(stress) ** (exponent - 1) * stress / creep_factor
    return (1.0 - 1.0 / follow_up) * float(np.asarray(fractions) @ creep) - creep


class Section:
    """Slices in parallel, in series with an elastic structure that gives the section the
    follow-up factor `follow_up`. A cycle loads the section to a strain, holds the ends of
    section and structure for the dwell, and takes the section back to its lowest strain. With a
    follow-up factor above one the slices are coupled through the mean stress, and the dwell is
    integrated numerically. The fractions add up to one."""

    def __init__(self, fractions, yield_stress, creep_factor, exponent, follow_up=1.0):
        self.fractions = np.asarray(fractions, dtype=float)
        self.yield_stress = np.asarray(yield_stress, dtype=float)
        self.creep_factor = np.asarray(creep_factor, dtype=float)
        self.exponent = exponent
        self.follow_up = follow_up
        self.plastic = np.zeros_like(self.fractions)
        self.creep = np.zeros_like(self.fractions)
        self.strain = 0.0

    def stress(self):
        """The stress of every slice: its strain less its plastic and its creep strain."""
        return self.strain - self.plastic - self.creep

    def load(self, strain):
        """Take the section to `strain` without creep, and return the stresses."""
        self.strain = strain
        stress = clamp(self.yield_stress, self.stress())
        self.plastic = strain - self.creep - stress
        return stress

    def dwell(self, time):
        """Hold the ends of section and structure for `time`. Returns the stresses at the start
        and the end and the creep strain of each slice. The creep and the plastic strains are
        integrated. At every instant the strain of the section follows from the ends, whose
        distance is the strain plus the follow-up factor less one times the mean stress."""
        start, before, feedback = self.stress(), self.creep, self.follow_up - 1.0
        ends = self.strain + feedback * float(self.fractions @ start)

        def strain(creep, plastic):
            return (ends + feedback * float(self.fractions @ (creep + plastic))) / self.follow_up

        def rates(_, state):
            creep, plastic = np.split(state, 2)
            stress = strain(creep, plastic) - creep - plastic
            creep_rate = np.abs(stress) ** (self.exponent - 1) * stress / self.creep_factor
            flow = self._yielding(stress, creep_rate, feedback)
            return np.concatenate([creep_rate, flow])

        state = np.concatenate([self.creep, self.plastic])
        path = solve_ivp(rates, (0.0, time), state, method="Radau", rtol=1e-10, atol=1e-13)
        self.creep, self.plastic = np.split(path.y[:, -1], 2)
        self.strain = strain(self.creep, self.plastic)
        return start, self.stress(), self.creep - before

    def _yielding(self, stress, creep_rate, feedback):
        """The plastic strain rate of every slice in the dwell. The structure may strain the
        section faster than a slice at its tensile yield stress creeps. The slice then takes the
        difference as plastic strain. Of the slices at yield, those that creep fastest are the
        first that relax."""
        yielding = stress >= self.yield_stress * (1.0 - 1e-9)
        for slice_ in np.argsort(-creep_rate):
            elastic = np.where(yielding, 0.0, self.fractions)
            strain_rate = feedback * float(elastic @ creep_rate) / (1.0 + feedback * elastic.sum())
            if yielding[slice_] and creep_rate[slice_] >= strain_rate:
                yielding[slice_] = False
        return np.where(yielding, strain_rate - creep_rate, 0.0)


def hardening_start(
    saturated, creep_factor, strain_range, dwell, cycles, exponent, first_yield, rate, steps
):
    """Start-of-dwell stress after `cycles` cycles of slices with the hardening law of Armstrong
    and Frederick in place of perfect plasticity. A slice first yields at `first_yield` times its
    saturated strength `h`. From there its back stress `a` changes with the plastic strain `p` by

        da = rate ((1 - first_yield) h dp - a |dp|),

    so it saturates at the rest of the strength. `rate` is per bulk yield strain. Loading and
    unloading take `steps` explicit steps each."""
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
