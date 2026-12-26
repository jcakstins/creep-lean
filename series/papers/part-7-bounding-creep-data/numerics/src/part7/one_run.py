"""One run that bounds a displacement for every material in a band (`lean/Part7/OneRun.lean`), for
any model that is given by its integration points: a beam section or a solid.

How to get a close bound, in the order of the methods below:

1. `worst`: forward runs with fast creep at some points and slow creep at others, and after each
   one a backward run, linear, that says where creep raises the displacement. This finds a bad
   material.
2. `recipe`: the trial is that run plus `extra` times the backward run. Its bound needs no further
   run, whatever `extra` is.
3. `search`: a better trial, by minimisation. For a fixed extra load the bound is convex in the
   trial, and every trial gives a bound, so a search that stops early is still safe.

The trial has a constant creep rate over each step, under a load that moves on a straight line, so
its stress does too. The gap at the ends of the steps then bounds the integral of the gap from above
(J3), and nothing is lost to the time steps."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from functools import cached_property
from typing import NamedTuple

import numpy as np
from scipy.optimize import minimize

from .materials import Band
from .structure import Structure


@dataclass(frozen=True)
class Flow:
    """How a material of the band creeps: along `projector @ stress`, at a rate that follows the
    band at the stress `scale * |projector @ stress|`."""

    band: Band
    projector: np.ndarray
    scale: float

    def rate(self, stress: np.ndarray, multiplier: np.ndarray) -> np.ndarray:
        """The creep rate of the material that creeps `multiplier` times as fast as the middle."""
        active = stress @ self.projector
        size = self.scale * np.linalg.norm(active, axis=-1)
        speed = self.scale**2 * multiplier * size ** (self.band.exponent - 1)
        return speed[..., None] * active

    def tangent(self, stress: np.ndarray, multiplier: np.ndarray, change: np.ndarray) -> np.ndarray:
        """The change of that rate for a small `change` of the stress."""
        n, active = self.band.exponent, stress @ self.projector
        square = np.maximum(np.sum(active**2, axis=-1), 1e-300)
        speed = self.scale ** (n + 1) * multiplier * square ** ((n - 1) / 2)
        along = (n - 1) * np.sum(active * change, axis=-1) / square
        return speed[..., None] * (change @ self.projector + along[..., None] * active)

    def gap(self, stress: np.ndarray, rate: np.ndarray) -> tuple[np.ndarray, ...]:
        """The most that `(stress - x) @ (y - rate)` can be for a stress `x` and a creep rate `y`
        that the band allows together, and the active part of `x`, and the `y`, that reach it.

        By K3 only the size `p` of the active stress and the size of the rate have to be tried. The
        product is convex in the latter, so only the edges of the band matter. The search over `p`
        narrows six times. What is then left between two tries is less than an eighth of the bend
        of the curve over them, and the whole bend is added, so the gap errs on the safe side."""
        n, active = self.band.exponent, stress @ self.projector
        own, cross = np.sum(active**2, axis=-1), np.sum(active * rate, axis=-1)
        other = np.sum(rate**2, axis=-1)
        best = np.full(own.shape, -np.inf)
        at_stress, at_rate = np.zeros_like(active), np.zeros_like(active)
        for factor in (self.band.factor, 1 / self.band.factor):
            a = factor * self.scale ** (n + 1)
            high = 2 * np.maximum(np.sqrt(own), (np.sqrt(other) / a) ** (1 / n))
            low = np.zeros_like(high)
            for count in (33, 9, 9, 9, 9, 9, 9):
                p = low[..., None] + (high - low)[..., None] * np.linspace(0, 1, count)
                y = a * p**n
                both = y**2 * own[..., None] + p**2 * other[..., None]
                size = both + 2 * y * p * cross[..., None]
                value = np.sqrt(np.maximum(size, 0)) - p * y
                found = np.argmax(value, axis=-1)[..., None]
                width, centre = (high - low) / (count - 1), np.take_along_axis(p, found, -1)[..., 0]
                low, high = np.maximum(centre - width, 0), centre + width
            speed = a * centre**n
            around = np.clip(found, 1, count - 2) + np.array([-1, 0, 1])
            bend = np.abs(np.take_along_axis(value, around, -1) @ np.array([1.0, -2, 1]))
            away = speed[..., None] * active + centre[..., None] * rate
            away /= np.linalg.norm(away, axis=-1, keepdims=True) + 1e-300
            value = np.take_along_axis(value, found, -1)[..., 0] + bend - cross
            better = value > best
            best = np.where(better, value, best)
            at_stress = np.where(better[..., None], centre[..., None] * away, at_stress)
            at_rate = np.where(better[..., None], speed[..., None] * away, at_rate)
        return best, at_stress, at_rate


class Bad(NamedTuple):
    """A material that exists: its displacement, creep strain and stress at each time, and the
    creep strain of the backward run."""

    displacement: float
    creep: np.ndarray
    stress: np.ndarray
    backward: np.ndarray


class Trial(NamedTuple):
    """A trial run: the bound that it gives, its extra load and its creep strain at each time."""

    bound: float
    extra: float
    creep: np.ndarray


@dataclass(frozen=True)
class OneRun:
    """The question: how far can the displacement `P` go for any material in the band?

    `weight` is the share of the volume of each integration point. `elastic` is the stress without
    creep at each time, a straight line in between, and `elastic_displacement` the value of `P` at
    the last time then. `unit` is the elastic stress under the load that does work on `P`. `couple`
    takes creep strains to the stresses that they leave."""

    flow: Flow
    weight: np.ndarray
    couple: np.ndarray
    unit: np.ndarray
    elastic: np.ndarray
    elastic_displacement: float
    times: np.ndarray
    parts: int = 4

    @cached_property
    def steps(self) -> np.ndarray:
        return np.diff(self.times)

    def relax(self, creep: np.ndarray) -> np.ndarray:
        flat = creep.reshape(*creep.shape[:-2], -1)
        return (flat @ self.couple.T).reshape(creep.shape)

    def work(self, stress: np.ndarray, strain: np.ndarray) -> float:
        return float(np.sum(self.weight[:, None] * stress * strain))

    def displacement(self, creep: np.ndarray) -> float:
        """The displacement `P` at the end of a history with this creep strain at the end."""
        return self.elastic_displacement + self.work(self.unit, creep)

    def _march(self, rate: Callable, creep: np.ndarray, step: float) -> np.ndarray:
        """Runge-Kutta steps over a time step. `rate` takes the share of the step and the creep."""
        with np.errstate(over="raise", invalid="raise"):  # steps too long for the stress
            for part in range(self.parts):
                at, size = part / self.parts, step / self.parts
                first = rate(at, creep)
                second = rate(at + 0.5 / self.parts, creep + size / 2 * first)
                third = rate(at + 0.5 / self.parts, creep + size / 2 * second)
                fourth = rate(at + 1 / self.parts, creep + size * third)
                creep = creep + size / 6 * (first + 2 * second + 2 * third + fourth)
        return creep

    def forward(self, multiplier: np.ndarray) -> np.ndarray:
        """The creep strain at each time of the material with this multiple of the middle of the
        band at each step and point."""
        creep = [np.zeros_like(self.unit)]
        for k, step in enumerate(self.steps):

            def rate(share: float, now: np.ndarray, k: int = k) -> np.ndarray:
                elastic = (1 - share) * self.elastic[k] + share * self.elastic[k + 1]
                return self.flow.rate(elastic + self.relax(now), multiplier[k])

            creep.append(self._march(rate, creep[-1], step))
        return np.array(creep)

    def backward(self, multiplier: np.ndarray, stress: np.ndarray) -> np.ndarray:
        """The creep strain of the backward run: linear creep from the end to the start, under the
        unit load, with the tangent of the forward run. Its stress is the effect on the
        displacement of a little creep at each time and point."""
        creep = [np.zeros_like(self.unit)]
        for k in range(len(self.steps) - 1, -1, -1):

            def rate(share: float, now: np.ndarray, k: int = k) -> np.ndarray:
                around = share * stress[k] + (1 - share) * stress[k + 1]
                return self.flow.tangent(around, multiplier[k], self.unit + self.relax(now))

            creep.append(self._march(rate, creep[-1], self.steps[k]))
        return np.array(creep[::-1])

    def worst(self, sweeps: int = 8) -> Bad:
        """The worst material that forward and backward runs find. It is no bound."""
        factor, best = self.flow.band.factor, None
        for start in (factor, 1.0):
            multiplier, last = np.full((len(self.steps), len(self.weight)), start), -np.inf
            for _ in range(sweeps):
                creep = self.forward(multiplier)
                found = self.displacement(creep[-1])
                stress = self.elastic + self.relax(creep)
                back = self.backward(multiplier, stress)
                if best is None or found > best.displacement:
                    best = Bad(found, creep, stress, back)
                if found <= last + 1e-6 * abs(found):
                    break
                effect, last = self.unit + self.relax(back), found
                effect, middle = effect[1:] + effect[:-1], stress[1:] + stress[:-1]
                raises = np.sum((effect @ self.flow.projector) * middle, axis=-1) > 0
                multiplier = np.where(raises, factor, 1 / factor)
        return best

    def bound(self, extra: float, creep: np.ndarray) -> tuple[float, np.ndarray, float]:
        """The bound of J1 from the trial with this creep strain at each time, under the load plus
        `extra` times the unit load, and its derivatives in `creep` and in `extra`."""
        if np.abs(creep - creep @ self.flow.projector).max() > 1e-9 * (1 + np.abs(creep).max()):
            raise ValueError("the creep strain of a trial must not change the volume")
        steps, weight = self.steps[:, None, None], self.weight[:, None]
        left = self.relax(creep)
        stress, rate = self.elastic + extra * self.unit + left, np.diff(creep, axis=0) / steps
        total, by_stress, by_rate = 0.0, np.zeros_like(creep), np.zeros_like(rate)
        for end in (slice(None, -1), slice(1, None)):
            value, x, y = self.flow.gap(stress[end], rate)
            total += float(self.steps @ value @ self.weight) / 2
            by_stress[end] += steps / 2 * (y - rate)
            by_rate += (x - stress[end] @ self.flow.projector) / 2
        stored = -self.work(creep[0], left[0]) / 2
        start = stored / extra - self.work(self.unit, creep[0])
        by_creep = self.relax(by_stress)
        by_creep[1:] += by_rate
        by_creep[:-1] -= by_rate
        by_creep /= extra
        by_creep[-1] += self.unit
        by_creep[0] -= left[0] / extra + self.unit
        by_extra = (np.sum(weight * self.unit * by_stress) - (total + stored) / extra) / extra
        value = self.displacement(creep[-1]) + total / extra + start
        return value, weight * (by_creep @ self.flow.projector), float(by_extra)

    def recipe(self, bad: Bad) -> Trial:
        """The best trial of the form: a bad material plus `extra` times its backward run."""
        size = np.median(np.linalg.norm(bad.stress[-1], axis=-1))
        size /= np.median(np.linalg.norm(self.unit, axis=-1))
        trials = []
        for extra in size * np.geomspace(1e-4, 1, 25):
            creep = bad.creep + extra * bad.backward
            trials.append(Trial(self.bound(extra, creep)[0], float(extra), creep))
        return min(trials, key=lambda trial: trial.bound)

    def search(self, bad: Bad, first: Trial, evaluations: int = 300) -> Trial:
        """A better trial, by minimisation from the `first` one."""
        middle, steps = (bad.stress[1:] + bad.stress[:-1]) / 2, self.steps[:, None, None]
        n, scale = self.flow.band.exponent, self.flow.scale
        size = scale * np.linalg.norm(middle @ self.flow.projector, axis=-1)
        slope = n * scale**2 * size ** (n - 1)
        # steps of these sizes change the bound about equally at every point and time
        of_rate = np.sqrt((slope + 1e-9) / (self.steps[:, None] * self.weight))[..., None]
        of_end, shape = 1 / np.sqrt(self.weight)[:, None], self.unit.shape

        def unpack(z: np.ndarray) -> tuple[float, np.ndarray]:
            end = of_end * z[1 : 1 + self.unit.size].reshape(shape)
            moves = steps * of_rate * z[1 + self.unit.size :].reshape(-1, *shape)
            later = np.cumsum(moves[::-1], axis=0)[::-1]
            return float(np.exp(z[0])), end - np.concatenate([later, np.zeros((1, *shape))])

        def objective(z: np.ndarray) -> tuple[float, np.ndarray]:
            extra, moved = unpack(z)
            value, by_creep, by_extra = self.bound(extra, bad.creep + extra * moved)
            earlier = np.cumsum(by_creep, axis=0)
            slopes = (
                [extra * (by_extra + np.sum(by_creep * moved))],
                (extra * of_end * earlier[-1]).ravel(),
                (-extra * steps * of_rate * earlier[:-1]).ravel(),
            )
            return value, np.concatenate(slopes)

        moved = (first.creep - bad.creep) / first.extra
        start = (
            [np.log(first.extra)],
            (moved[-1] / of_end).ravel(),
            (np.diff(moved, axis=0) / steps / of_rate).ravel(),
        )
        options = {"maxfun": evaluations, "maxiter": evaluations, "maxcor": 25, "ftol": 1e-9}
        found = minimize(
            objective, np.concatenate(start), jac=True, method="L-BFGS-B", options=options
        )
        extra, moved = unpack(found.x)
        creep = bad.creep + extra * moved
        return min(first, Trial(self.bound(extra, creep)[0], extra, creep), key=lambda t: t.bound)


def on_section(
    structure: Structure, loads: np.ndarray, direction: np.ndarray, band: Band, times: np.ndarray
) -> OneRun:
    """The question for a structure whose points have one stress each, with its load at each of the
    times and the displacement `direction @ u`."""
    stiff = (structure.modes.T * structure.weight) @ structure.modes
    return OneRun(
        flow=Flow(band, np.eye(1), 1.0),
        weight=structure.weight,
        couple=structure.coupling,
        unit=structure.elastic_stress(direction)[:, None],
        elastic=np.array([structure.elastic_stress(load) for load in loads])[..., None],
        elastic_displacement=float(direction @ np.linalg.solve(stiff, loads[-1])),
        times=times,
    )
