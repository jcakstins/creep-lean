"""Limits on the stress of a bar held at a fixed length, from creep tests alone
(`lean/Part7/HeldBar.lean`), and the tests of a steel that they are compared with.

Data: D. Ripamonti, "Creep and stress relaxation data for a martensitic steel at 500 °C", Zenodo
(2024), https://zenodo.org/records/14051050, licence CC BY 4.0. `x20.csv` holds the numbers of its
text files to six digits. Five relaxation runs from 300 MPa end, in those files, with rows that are
copied from the runs from 270 MPa; those rows are left out here.

The modulus is from the same laboratory, steel and test (creep at 270 MPa): D. Ripamonti, D. Della
Torre, R. Donnini and M. Maldini, La Metallurgia Italiana, October 2023, page 39.

Strains are in %, times in hours, stresses in MPa."""

from __future__ import annotations

import csv
from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import NamedTuple

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import nnls

MODULUS = 183_000.0
CREEP_TESTS = (210, 230, 250, 270)


class Relaxation(NamedTuple):
    """One relaxation run and what the bar went through before it."""

    name: str
    time: np.ndarray
    stress: np.ndarray
    crept: float  # creep strain at the start of the run
    reload: float  # rise of the stress in the reload before the run, 0 for a first loading
    hold: float  # time at constant stress between the reload and the run
    highest: float  # the most stress that the bar has had, this run included


@cache
def _tables() -> dict[tuple[str, str], np.ndarray]:
    rows = defaultdict(list)
    with (Path(__file__).parent / "x20.csv").open(encoding="utf-8") as file:
        for row in csv.DictReader(file):
            rows[row["test"], row["quantity"]].append((float(row["time_h"]), float(row["value"])))
    return {key: np.array(value).T for key, value in rows.items()}


def creep_curve(stress: int) -> np.ndarray:
    """Times and creep strains of the test at this stress."""
    return _tables()[f"creep {stress}", "creep strain %"]


def contraction(stress: int) -> np.ndarray:
    """Times and strains recovered after the load was taken off the same bar."""
    return _tables()[f"creep {stress}", "contraction %"]


def relaxations(first_stress: int) -> list[Relaxation]:
    """The runs of the bar that was loaded to this stress again and again, 270 or 300 MPa. The
    creep strain of a run is the stress that it lost over the modulus."""
    runs, crept, last, highest = [], 0.0, None, 0.0
    for number in range(1, 9):
        name = f"relaxation {first_stress} R{number}"
        if (name, "stress MPa") not in _tables():
            break
        time, stress = _tables()[name, "stress MPa"]
        held, strain = _tables().get((name, "hold strain %"), np.zeros((2, 1)))
        crept += strain[-1]
        reload = 0.0 if last is None else stress[0] - last
        highest = max(highest, stress[0])
        runs.append(Relaxation(name, time, stress, crept, reload, held[-1], highest))
        last = stress[-1]
        crept += 100 * (stress[0] - last) / MODULUS
    return runs


@dataclass(frozen=True)
class Hardening:
    """The creep rate as a function of the stress and the creep strain: at each strain level a power
    law in the stress. `factor` is the most by which a test differs from it, at any level."""

    levels: np.ndarray
    exponents: np.ndarray
    log_rates: np.ndarray  # at REFERENCE
    factor: float

    REFERENCE = 240.0

    def log_rate(self, stress: float, strain: np.ndarray) -> np.ndarray:
        """Between levels straight in the logarithm of the strain. Below the first level the slope
        of the first two goes on."""
        x, levels = np.log(strain), np.log(self.levels)
        value = np.interp(
            x, levels, self.log_rates + self.exponents * np.log(stress / self.REFERENCE)
        )
        slope = (self.log_rates[1] - self.log_rates[0]) / (levels[1] - levels[0])
        return value + slope * np.minimum(x - levels[0], 0)

    def _extreme(self, stress: float, low: float, high: float, choose) -> float:
        # between levels the logarithm is straight, so only the ends and the levels matter
        inside = self.levels[(self.levels > low) & (self.levels < high)]
        return float(np.exp(choose(self.log_rate(stress, np.array([low, *inside, high])))))

    def fast(self, stress: float, strain: float, reach: float) -> float:
        """The most that the band allows at this strain or a later one up to `reach`. So it does not
        increase with strain, as L1 asks, though the creep of the steel speeds up again."""
        return self.factor * self._extreme(stress, strain, max(strain, reach), np.max)

    def slow(self, stress: float, strain: float, start: float) -> float:
        """The least that the band allows at this strain or an earlier one from `start` (L2)."""
        return self._extreme(stress, min(start, strain), strain, np.min) / self.factor

    def middle(self, stress: float, strain: float) -> float:
        return float(np.exp(self.log_rate(stress, np.array([strain]))[0]))


def rate_at(curve: np.ndarray, strain: float) -> float:
    """The rate of a creep curve at a strain, from a line through the logarithms of the points
    within a factor of 1.25 of it, or of the nearest three."""
    time, creep = curve[:, curve[0] > 0]
    away = np.abs(np.log(creep / strain))
    near = away < np.log(1.25)
    if near.sum() < 3:
        near = np.argsort(away)[:3]
    slope, offset = np.polyfit(np.log(creep[near]), np.log(time[near]), 1)
    return strain / (slope * np.exp(offset + slope * np.log(strain)))


def fit_hardening(curves: dict[float, np.ndarray], levels: np.ndarray) -> Hardening:
    """The band from creep curves, by stress."""
    stress = np.log(np.array(list(curves)) / Hardening.REFERENCE)
    rates = np.log([[rate_at(curve, level) for curve in curves.values()] for level in levels])
    exponents, middle = np.polyfit(stress, rates.T, 1)
    misfit = np.abs(rates - middle[:, None] - np.outer(exponents, stress)).max()
    return Hardening(levels, exponents, middle, float(np.exp(misfit)))


class Delayed(NamedTuple):
    """The delayed elastic strain for each MPa, at each time after a change of stress."""

    time: np.ndarray
    strain: np.ndarray

    def __call__(self, time: np.ndarray) -> np.ndarray:
        """In proportion to the time before the first of the times, constant after the last."""
        early = np.minimum(np.asarray(time) / self.time[0], 1)
        now = np.log(np.maximum(time, self.time[0]))
        return early * np.interp(now, np.log(self.time), self.strain)


def fit_delayed(contractions: dict[float, np.ndarray], times: np.ndarray, choose) -> Delayed:
    """From the contraction after unloading. `choose` picks from the tests at each time, for
    example their mean or the largest. A test counts from its first reading on."""
    each = [
        np.interp(np.log(times), np.log(t[t > 0]), strain[t > 0], left=np.nan) / stress
        for stress, (t, strain) in contractions.items()
    ]
    return Delayed(times, np.maximum.accumulate(choose(np.array(each), axis=0)))


class Parts(NamedTuple):
    """A delayed elastic strain as the sum of parts that L3 and L4 speak of. Under a constant stress
    each part goes to `gain` times the stress with the time constant `delay`."""

    gain: np.ndarray
    delay: np.ndarray

    def after(self, parts: np.ndarray, stress: float, time: float) -> np.ndarray:
        """The parts after a time under this stress."""
        rest = self.gain * stress
        return rest + (parts - rest) * np.exp(-time / self.delay)


def fit_parts(delayed: Delayed) -> Parts:
    """The sum of parts nearest to a measured delayed strain, over the times of the measurement."""
    delay = np.geomspace(1e-3, 100, 16)
    gain, _ = nnls(1 - np.exp(-delayed.time[:, None] / delay), delayed.strain)
    return Parts(gain, delay)


def histories(runs: list[Relaxation], parts: Parts) -> list[tuple[np.ndarray, np.ndarray]]:
    """The parts of the delayed strain of a bar at each reload and at the start of the run after it,
    from the stresses that were measured before."""
    now, found = np.zeros_like(parts.gain), []
    for run in runs:
        begun = parts.after(now, run.stress[0], run.hold)
        found.append((now, begun))
        now = begun
        for step, stress in zip(np.diff(run.time), run.stress[1:] + run.stress[:-1], strict=True):
            now = parts.after(now, stress / 2, step)
    return found


class Limits(NamedTuple):
    """The stress at each time of the fast run, of the middle of the band and of the slow run."""

    low: np.ndarray
    middle: np.ndarray
    high: np.ndarray


def limits(run: Relaxation, band: Hardening, delayed: Delayed | None = None) -> Limits:
    """What the band allows for the bar of a relaxation run, from its first stress, the creep strain
    and the stresses before it. No other reading of the run is used. By L1 to L4 no material in the
    band leaves the limits after a reload, if its delayed strain is at most `delayed` and no part of
    it was still growing at the reload. After a first loading the delayed strain is counted as
    creep, because the creep curves contain it. That is an assumption."""
    first, start = float(run.stress[0]), max(run.crept, 1e-5)
    reach = start + 100 * first / MODULUS

    def extra(time: np.ndarray) -> np.ndarray:
        if delayed is None:
            return np.zeros_like(time, dtype=float)
        return run.reload * (delayed(np.asarray(time) + run.hold) - delayed(run.hold))

    def creep(rate) -> np.ndarray:
        def change(time: float, strain: np.ndarray) -> list[float]:
            now = max(float(strain[0]), start)
            return [rate(first - MODULUS / 100 * (now - start + float(extra(time))), now)]

        found = solve_ivp(
            change, (0, run.time[-1]), [start], "LSODA", run.time, rtol=1e-7, atol=1e-9
        )
        return found.y[0] - start

    fast = creep(lambda stress, strain: band.fast(stress, strain, reach))
    middle = creep(band.middle)
    slow = creep(lambda stress, strain: band.slow(stress, strain, start))
    lost = MODULUS / 100
    # what the delayed strain can take back for each MPa by which the stress is below the highest
    back = np.zeros_like(run.time) if delayed is None or not run.reload else delayed(run.time)
    return Limits(
        first - lost * (fast + extra(run.time)),
        first - lost * (middle + extra(run.time)),
        first - lost * (slow - back * (run.highest - first)) / (1 + lost * back),
    )


def relaxed(run: Relaxation, rate, parts: Parts, begun: np.ndarray) -> np.ndarray:
    """The stress at each time of a bar that creeps at `rate` of its stress and its creep strain.
    Its delayed strain has these parts and starts the run with `begun`."""

    def stress(state: np.ndarray) -> np.ndarray:
        return run.stress[0] - MODULUS / 100 * (state[0] + state[1:].sum(axis=0) - begun.sum())

    def change(_, state: np.ndarray) -> np.ndarray:
        now = float(stress(state))
        away = (parts.gain * now - state[1:]) / parts.delay
        return np.array([rate(now, run.crept + state[0]), *away])

    return stress(
        solve_ivp(
            change, (0, run.time[-1]), [0, *begun], "LSODA", run.time, rtol=1e-8, atol=1e-10
        ).y
    )


def steel_band() -> Hardening:
    """The band of the four creep tests, at strains from 0.02 % to 1 %."""
    curves = {stress: creep_curve(stress) for stress in CREEP_TESTS}
    return fit_hardening(curves, np.geomspace(0.02, 1, 18))


def steel_delayed(choose) -> Delayed:
    times = np.geomspace(1e-3, 40, 24)
    return fit_delayed({s: contraction(s) for s in CREEP_TESTS}, times, choose)
