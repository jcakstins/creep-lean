"""A layered section cycled with a tensile dwell (statements F, H and K of
`lean/Part5/CyclicDwell.lean`).

The section is a stack of slices that share one strain. Each slice is elastic and perfectly
plastic with its own modulus and yield stress, and creeps by Norton's law with its own
coefficient.

Units. Unlike the rest of the package this module is dimensionless, because every result of
Part V is a ratio to the homogeneous case. Stress is in units of the bulk yield stress, modulus in
units of the bulk modulus, strain in units of the bulk yield strain, and time in units of
`1 / (E A sy^(n-1))` for the bulk's modulus, Norton coefficient and yield stress. A slice has
a yield stress `h`, a modulus `m` and a creep law `|s|^(n-1) s / k`; the bulk has `h = m = k = 1`.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import lambertw

ROUNDING = 1e-9
"""The relative difference below which two stresses or two strain rates count as equal."""


@dataclass(frozen=True)
class Slices:
    """What slices are made of, relative to the bulk: numbers, or arrays with one entry a slice."""

    yield_stress: float | np.ndarray
    stiffness: float | np.ndarray  # modulus over the bulk's
    creep_factor: float | np.ndarray  # how many times more slowly it creeps at the same stress
    exponent: float  # of Norton's law, the same for all

    @property
    def creep_strength(self):
        """The stress at which a slice has the creep rate that the bulk has at one."""
        return self.creep_factor ** (1 / self.exponent)


def bulk(exponent: float) -> Slices:
    return Slices(1.0, 1.0, 1.0, exponent)


def clamp(yield_stress, stress):
    """The stress of an elastic, perfectly plastic slice after an elastic trial `stress`."""
    return np.clip(stress, -np.asarray(yield_stress), yield_stress)


def creep_rate(slices: Slices, stress):
    """Norton's law, odd in the stress."""
    return np.abs(stress) ** (slices.exponent - 1) * stress / slices.creep_factor


def relax(slices: Slices, start, time):
    """Stress after a strain-controlled dwell of length `time` from the stress `start`. The law is
    odd in the stress, so zero stays zero."""
    start, n = np.asarray(start, dtype=float), slices.exponent
    size = np.abs(start)
    with np.errstate(divide="ignore"):
        relaxed = (size ** (1 - n) + (n - 1) * slices.stiffness * time / slices.creep_factor) ** (
            1 / (1 - n)
        )
    return np.sign(start) * np.where(size > 0, relaxed, 0.0)


def dwell_creep(slices: Slices, start, time):
    """Creep strain of a strain-controlled dwell: the elastic strain that the stress drop gives."""
    return (start - relax(slices, start, time)) / slices.stiffness


def steady_start(slices: Slices, strain_range):
    """The steady start-of-dwell stress of a slice (statements K1 and K3): its yield stress
    if that is at most half its elastic stress range, otherwise the range less the yield
    stress, or zero."""
    elastic = slices.stiffness * strain_range
    return np.maximum(0.0, np.minimum(slices.yield_stress, elastic - slices.yield_stress))


def steady_creep(slices: Slices, strain_range, dwell):
    """Creep strain of one dwell in the steady cycle of a slice under strain control."""
    return dwell_creep(slices, steady_start(slices, strain_range), dwell)


def changing_ranges(slices: Slices):
    """The strain range up to which a slice has at most the creep strain of the bulk per steady
    cycle in dwells of every length, and the one from which it has at least that of the bulk
    (statement K6). The slice is hard enough: its yield stress is not below its modulus or its
    creep strength, and not below twice the modulus less the lower of the two."""
    pair = slices.stiffness, slices.creep_strength
    lower, higher = np.minimum(*pair), np.maximum(*pair)
    assert np.all(slices.yield_stress >= np.maximum(2 * slices.stiffness - lower, higher))
    return tuple((slices.yield_stress + limit) / slices.stiffness for limit in (lower, higher))


def rate_crossover_time(slices: Slices, start_layer, start_bulk):
    """The time in a strain-controlled dwell at which a slice that is stiffer than the bulk by less
    than its creep strength, and starts below that strength times the bulk's stress, overtakes the
    bulk in creep rate (statement H4). Zero or negative means it is ahead from the start."""
    n, strength = slices.exponent, slices.creep_strength
    top = strength ** (n - 1) * start_layer ** (1 - n) - start_bulk ** (1 - n)
    return top / ((n - 1) * (1 - slices.stiffness / strength))


@dataclass(frozen=True)
class SliceCycles:
    """Cycle-by-cycle record of slices under strain control: one row a cycle, one column a
    slice."""

    start: np.ndarray  # start-of-dwell stress
    end: np.ndarray  # stress at the end of the dwell
    creep: np.ndarray  # creep strain of the dwell
    plastic_tension: np.ndarray  # plastic strain on loading
    plastic_compression: np.ndarray  # plastic strain on unloading (a positive number)
    bottom: np.ndarray  # stress at the bottom of the cycle


def cycle_slices(
    slices: Slices, strain_range, dwell, cycles, first_loading: float = 1.0
) -> SliceCycles:
    """Cycle slices through `strain_range` with a dwell at the top. They are free of stress at
    first, and the first loading goes through the share `first_loading` of the range: the whole
    of it in a cycle from zero strain, and half of it in a cycle about zero strain. Under
    strain control the slices do not affect one another (statement F9), so each is followed
    by its own return map with the exact relaxation of the dwell."""
    limit, stiffness = slices.yield_stress, slices.stiffness
    # The stress from which a rise through the whole range would pass zero where the loading starts.
    before = -(1.0 - first_loading) * stiffness * strain_range
    stress = np.broadcast_to(before, np.broadcast_shapes(np.shape(limit), np.shape(stiffness)))
    rows = []
    for _ in range(cycles):
        trial = stress + stiffness * strain_range
        top = clamp(limit, trial)
        end = relax(slices, top, dwell)
        down = end - stiffness * strain_range
        stress = clamp(limit, down)
        rows.append(
            (
                top,
                end,
                (top - end) / stiffness,
                (trial - top) / stiffness,
                (stress - down) / stiffness,
                stress,
            )
        )
    return SliceCycles(*(np.array(column) for column in zip(*rows, strict=True)))


def modulus_weights(fractions, stiffness):
    """The share of each slice in a mean weighted by area and modulus."""
    share = np.asarray(fractions, dtype=float) * stiffness
    return share / share.sum()


def stress_rates(slices: Slices, stress, fractions, follow_up):
    """The stress rate of every slice in a dwell (statement F6): what the mean creep rate of the
    section feeds back, less the creep rate of the slice itself."""
    creep = creep_rate(slices, stress)
    mean = float(modulus_weights(fractions, slices.stiffness) @ creep)
    return slices.stiffness * ((1.0 - 1.0 / follow_up) * mean - creep)


class Section:
    """Slices in parallel, in series with an elastic structure that gives the section the
    follow-up factor `follow_up`. A cycle loads the section to a strain, holds the ends of
    section and structure for the dwell, and takes the section back to its lowest strain. With a
    follow-up factor above one the slices are coupled through the mean stress, and the dwell is
    integrated numerically. The fractions add up to one."""

    def __init__(self, slices: Slices, fractions, follow_up):
        self.slices = slices
        self.fractions = np.asarray(fractions, dtype=float)
        self.weights = modulus_weights(fractions, slices.stiffness)
        self.follow_up = follow_up
        self.plastic = np.zeros_like(self.fractions)
        self.creep = np.zeros_like(self.fractions)
        self.strain = 0.0

    @property
    def mean_modulus(self) -> float:
        return float((self.fractions * self.slices.stiffness).sum())

    def stress(self):
        """The stress of every slice: the modulus times its strain less its plastic and its creep
        strain."""
        return self.slices.stiffness * (self.strain - self.plastic - self.creep)

    def load(self, strain):
        """Take the section to `strain` without creep, and return the stresses."""
        self.strain = strain
        stress = clamp(self.slices.yield_stress, self.stress())
        self.plastic = strain - self.creep - stress / self.slices.stiffness
        return stress

    def dwell(self, time):
        """Hold the ends of section and structure for `time`. Returns the stresses at the start
        and the end and the creep strain of each slice. The creep and the plastic strains are
        integrated. At every instant the strain of the section follows from the ends, whose
        distance is the strain plus the follow-up factor less one times the mean stress over the
        mean modulus. That ratio is the strain less the inelastic strain, in the mean weighted by
        area and modulus.

        The rates jump when a slice starts or stops to yield. The dwell is therefore divided at
        these instants, and in each part the same slices yield."""
        start, before, feedback = self.stress(), self.creep, self.follow_up - 1.0
        ends = self.strain + feedback * float(self.fractions @ start) / self.mean_modulus

        def strain(creep, plastic):
            return (ends + feedback * float(self.weights @ (creep + plastic))) / self.follow_up

        def stresses(state):
            creep, plastic = np.split(state, 2)
            return self.slices.stiffness * (strain(creep, plastic) - creep - plastic)

        def surplus(state, yielding):
            """The strain rate of the section less the creep rate of every slice."""
            rate = creep_rate(self.slices, stresses(state))
            return self._strain_rate(rate, yielding) - rate, rate

        def rates(_, state, yielding, _level):
            flow, rate = surplus(state, yielding)
            return np.concatenate([rate, np.where(yielding, flow, 0.0)])

        def change(slice_):
            """Falls to zero when the slice stops to yield, or starts to."""

            def distance(_, state, yielding, level):
                if yielding[slice_]:
                    return surplus(state, yielding)[0][slice_]
                return level[slice_] - stresses(state)[slice_]

            distance.terminal, distance.direction = True, -1
            return distance

        state, clock = np.concatenate([self.creep, self.plastic]), 0.0
        yielding = self._yielding(start, start >= self.slices.yield_stress * (1.0 - ROUNDING))
        while clock < time:
            # A slice that has just stopped to yield is at its yield stress and leaves it.
            level = np.maximum(self.slices.yield_stress, stresses(state) * (1.0 + ROUNDING))
            path = solve_ivp(
                rates,
                (clock, time),
                state,
                method="Radau",
                events=[change(slice_) for slice_ in range(len(self.fractions))],
                args=(yielding, level),
                rtol=1e-10,
                atol=1e-13,
            )
            state, clock = path.y[:, -1], path.t[-1]
            changed = np.array([len(times) > 0 for times in path.t_events])
            yielding = self._yielding(stresses(state), yielding ^ changed)
        self.creep, self.plastic = np.split(state, 2)
        self.strain = strain(self.creep, self.plastic)
        return start, self.stress(), self.creep - before

    def _strain_rate(self, rate, yielding):
        """The strain rate of the section in the dwell while these slices yield. The others give it
        through the structure."""
        elastic, feedback = np.where(yielding, 0.0, self.weights), self.follow_up - 1.0
        return feedback * float(elastic @ rate) / (1.0 + feedback * elastic.sum())

    def _yielding(self, stress, at_yield):
        """Which of the slices at their tensile yield stress yield in the dwell. The structure may
        strain the section faster than such a slice creeps. The slice then takes the difference as
        plastic strain. Of the slices at yield, those that creep fastest are the first that
        relax."""
        rate, yielding = creep_rate(self.slices, stress), at_yield.copy()
        for slice_ in np.argsort(-rate):
            fast = rate[slice_] >= self._strain_rate(rate, yielding) * (1.0 - ROUNDING)
            if yielding[slice_] and fast:
                yielding[slice_] = False
        return yielding


def hardening_start(slices: Slices, strain_range, dwell, cycles, first_yield, rate):
    """Start-of-dwell stress after `cycles` cycles of slices with the hardening law of Armstrong
    and Frederick in place of perfect plasticity. The yield stress `h` of a slice is its saturated
    strength. It first yields at `first_yield` times that. From there its back stress `a` changes
    with the plastic strain `p` by

        da = rate ((1 - first_yield) h dp - a |dp|),

    so it saturates at the rest of the strength. `rate` is per bulk yield strain. Each loading and
    each unloading is solved exactly."""
    size = first_yield * slices.yield_stress
    top = stress = back = 0.0
    for _ in range(cycles):
        top, back = _hardening_leg(slices, size, rate, strain_range, stress, back)
        stress = relax(slices, top, dwell)
        down, opposite = _hardening_leg(slices, size, rate, strain_range, -stress, -back)
        stress, back = -down, -opposite
    return top


def _hardening_leg(slices: Slices, size, rate, strain, stress, back):
    """The stress and the back stress after a rising strain. The plastic strain p of the leg takes
    the back stress from `back` to `saturated - (saturated - back) exp(-rate p)`, and with it the
    stress at yield. The strain left over from first yield is p and the elastic strain of that rise,
    an equation for p that the Lambert function W solves."""
    saturated = slices.yield_stress - size
    trial = stress + slices.stiffness * strain
    over = np.maximum(trial - (back + size), 0.0)
    room = saturated - back
    shift = rate * (over - room) / slices.stiffness
    flow = shift + lambertw(rate * room / slices.stiffness * np.exp(-shift)).real  # rate p
    back = saturated - room * np.exp(-flow)
    return np.minimum(trial, back + size), back
