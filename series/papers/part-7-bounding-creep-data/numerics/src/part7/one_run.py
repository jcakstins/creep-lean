"""One run that bounds a quantity for every material in a band (`lean/Part7/OneRun.lean`), for any
model that is given by its integration points: a beam section or a solid. The quantity is a
displacement or a mean strain at the end (J1), or the creep damage that a region has collected by
then (J4, M1).

How to get a close bound, in the order of the methods below:

1. `run`: an ordinary run of one material, for example the middle of the band, and then a backward
   run, linear, that says where and when creep raises the quantity.
2. `recipe`: the trial is that run plus `extra` times the backward run. Its bound needs no further
   run, whatever `extra` is.
3. `search`: a better trial, by minimisation. For a fixed extra load the bound is convex in the
   trial, and every trial gives a bound, so a search that stops early is still safe.

`worst` tells how close a bound is: it looks for a bad material by runs that creep fast where the
backward run before says that creep raises the quantity, and slowly elsewhere.

The trial has a constant creep rate over each step, under a load that moves on a straight line, so
its stress does too. The gap at the ends of the steps then bounds the integral of the gap from above
(J3), and nothing is lost to the time steps."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from functools import cached_property
from typing import NamedTuple

import numpy as np
from scipy.optimize import minimize, minimize_scalar

from .materials import Band
from .structure import Structure

LONGEST_STEP = 1.0
"""The longest part of a Runge-Kutta step, in units of the time in which the most stressed point
would lose its stress. The method is stable up to 2.8."""

BLOCK = 20000
"""A history with more stresses than this is searched for its gap one step at a time, which keeps
the search in the cache of the processor. It changes no number."""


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
        return self._speed(active, multiplier)[..., None] * active

    def _speed(self, active: np.ndarray, multiplier: np.ndarray) -> np.ndarray:
        size = self.scale * np.linalg.norm(active, axis=-1)
        middle = self.scale**2 * self.band.middle * multiplier
        return middle * size ** (self.band.exponent - 1)

    def decay(self, stress: np.ndarray, multiplier: np.ndarray) -> float:
        """How fast the most stressed point would lose a small extra stress, for the modulus 1."""
        speed = self._speed(stress @ self.projector, multiplier)
        return float(self.band.exponent * np.max(speed))

    def direction(self, stress: np.ndarray) -> np.ndarray:
        """The direction in which the metal creeps, of the size 1 in the equivalent creep strain."""
        active = stress @ self.projector
        size = self.scale * np.linalg.norm(active, axis=-1, keepdims=True)
        return active / np.maximum(size, 1e-300)

    def equivalent(self, creep: np.ndarray) -> np.ndarray:
        """The equivalent creep strain, which in a bar under tension is the creep strain."""
        return np.linalg.norm(creep, axis=-1) / self.scale

    def tangent(self, stress: np.ndarray, multiplier: np.ndarray, change: np.ndarray) -> np.ndarray:
        """The change of that rate for a small `change` of the stress."""
        n, active = self.band.exponent, stress @ self.projector
        square = np.maximum(np.sum(active**2, axis=-1), 1e-300)
        middle = self.scale ** (n + 1) * self.band.middle * multiplier
        speed = middle * square ** ((n - 1) / 2)
        along = (n - 1) * np.sum(active * change, axis=-1) / square
        return speed[..., None] * (change @ self.projector + along[..., None] * active)

    def gap(
        self, stress: np.ndarray, rate: np.ndarray, harm: np.ndarray | float = 0.0
    ) -> tuple[np.ndarray, ...]:
        """The most that `(stress - x) @ (y - rate) + harm * equivalent(y)` can be for a stress `x`
        and a creep rate `y` that the band allows together, and the active part of `x`, and the `y`,
        that reach it.

        By K3 and K6 only the sizes of the active stress, `p`, and of the rate have to be tried. The
        product is convex in the latter, so only the edges of the band matter. The search over `p`
        narrows six times. What is then left between two tries is less than an eighth of the bend
        of the curve over them, and the whole bend is added, so the gap errs on the safe side."""
        if stress.ndim == 3 and stress[..., 0].size > BLOCK:
            each = [self.gap(*step, harm) for step in zip(stress, rate, strict=True)]
            best, at_stress, at_rate = zip(*each, strict=True)
            return np.array(best), np.array(at_stress), np.array(at_rate)
        n, active = self.band.exponent, stress @ self.projector
        own, cross = np.sum(active**2, axis=-1), np.sum(active * rate, axis=-1)
        other = np.sum(rate**2, axis=-1)
        best = np.full(own.shape, -np.inf)
        at_stress, at_rate = np.zeros_like(active), np.zeros_like(active)
        push = np.asarray(harm) / self.scale
        for factor in (self.band.factor, 1 / np.asarray(self.band.factor)):
            a = np.broadcast_to(factor * self.band.middle * self.scale ** (n + 1), own.shape)
            high = 2 * np.maximum(np.sqrt(own) + push, (np.sqrt(other) / a) ** (1 / n))
            low = np.zeros_like(high)
            for count in (33, 9, 9, 9, 9, 9, 9):
                p = low[..., None] + (high - low)[..., None] * np.linspace(0, 1, count)
                y = a[..., None] * p**n
                both = y**2 * own[..., None] + p**2 * other[..., None]
                size = both + 2 * y * p * cross[..., None]
                value = np.sqrt(np.maximum(size, 0)) + (push[..., None] - p) * y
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


class Run(NamedTuple):
    """A run of one material: the quantity in question at the end, the creep strain and the stress
    at each time, and the creep strain of the backward run."""

    value: float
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
    """The question: how far can a quantity go for any material in the band? The quantity is

        elastic_value + sum(weight * unit @ creep) + sum(weight * harm * accumulated creep)

    where `creep` is the creep strain at the end and the accumulated creep is the equivalent creep
    rate summed over time. For a displacement `unit` is the elastic stress under the load that does
    work on it, `elastic_value` is the displacement without creep, and `harm` is zero. For the mean
    creep damage of a region `harm` is, for each point of the region, one over its ductility and
    over the volume of the region.

    `weight` is the share of the volume of each integration point. `elastic` is the stress without
    creep at each time, a straight line in between. `relax` takes creep strains, at one time or
    many, to the stresses that they leave without load. `start` is the plastic strain that the load
    leaves as it comes on, from which the runs go on by creep. It is no harm. Stresses are in units
    in which the modulus is 1."""

    flow: Flow
    weight: np.ndarray
    relax: Callable[[np.ndarray], np.ndarray]
    elastic: np.ndarray
    times: np.ndarray
    unit: np.ndarray
    elastic_value: float
    harm: np.ndarray
    start: np.ndarray

    @cached_property
    def steps(self) -> np.ndarray:
        return np.diff(self.times)

    def work(self, stress: np.ndarray, strain: np.ndarray) -> float:
        return float(np.sum(self.weight[:, None] * stress * strain))

    def value(self, creep: np.ndarray) -> float:
        """The quantity at the end of a history with this creep strain at each time. Creep that
        turns within a step is counted along the straight line."""
        grown = np.sum(self.flow.equivalent(np.diff(creep, axis=0)), axis=0)
        harm = float(np.sum(self.weight * self.harm * grown))
        return self.elastic_value + self.work(self.unit, creep[-1]) + harm

    def _march(self, rate: Callable, creep: np.ndarray, step: float, decay: float) -> np.ndarray:
        """Runge-Kutta steps over a time step. `rate` takes the share of the step and the creep."""
        parts = max(1, int(np.ceil(step * decay / LONGEST_STEP)))
        with np.errstate(over="raise", invalid="raise"):
            for part in range(parts):
                at, size = part / parts, step / parts
                first = rate(at, creep)
                second = rate(at + 0.5 / parts, creep + size / 2 * first)
                third = rate(at + 0.5 / parts, creep + size / 2 * second)
                fourth = rate(at + 1 / parts, creep + size * third)
                creep = creep + size / 6 * (first + 2 * second + 2 * third + fourth)
        return creep

    def forward(self, multiplier: np.ndarray) -> np.ndarray:
        """The creep strain at each time of the material with this multiple of the middle of the
        band at each step and point. It includes the plastic strain of the start."""
        creep = [self.start]
        for k, step in enumerate(self.steps):

            def rate(share: float, now: np.ndarray, k: int = k) -> np.ndarray:
                elastic = (1 - share) * self.elastic[k] + share * self.elastic[k + 1]
                return self.flow.rate(elastic + self.relax(now), multiplier[k])

            around = self.elastic[k : k + 2] + self.relax(creep[-1])
            decay = self.flow.decay(around, multiplier[k])
            creep.append(self._march(rate, creep[-1], step, decay))
        return np.array(creep)

    def _effect(self, stress: np.ndarray, backward: np.ndarray) -> np.ndarray:
        """What a little creep does to the quantity, by the creep strain of the backward run."""
        push = self.harm[:, None] * self.flow.direction(stress)
        return self.unit + push + self.relax(backward)

    def backward(self, multiplier: np.ndarray, stress: np.ndarray) -> np.ndarray:
        """The creep strain of the backward run: linear creep from the end to the start, with the
        tangent of the forward run. Its stress is the effect on the quantity of a little creep at
        each time and point."""
        creep = [np.zeros_like(self.unit)]
        for k in range(len(self.steps) - 1, -1, -1):

            def rate(share: float, now: np.ndarray, k: int = k) -> np.ndarray:
                around = share * stress[k] + (1 - share) * stress[k + 1]
                return self.flow.tangent(around, multiplier[k], self._effect(around, now))

            decay = self.flow.decay(stress[k : k + 2], multiplier[k])
            creep.append(self._march(rate, creep[-1], self.steps[k], decay))
        return np.array(creep[::-1])

    def run(self, multiplier: np.ndarray | float) -> Run:
        """The run of the material that creeps `multiplier` times as fast as the middle of the
        band, everywhere or at each step and point."""
        multiplier = np.broadcast_to(multiplier, (len(self.steps), len(self.weight)))
        creep = self.forward(multiplier)
        stress = self.elastic + self.relax(creep)
        return Run(self.value(creep), creep, stress, self.backward(multiplier, stress))

    def raises(self, run: Run) -> np.ndarray:
        """Whether more creep raises the quantity, at each step and point of this run."""
        effect = self._effect(run.stress, run.backward)
        effect, middle = effect[1:] + effect[:-1], run.stress[1:] + run.stress[:-1]
        return np.sum((effect @ self.flow.projector) * middle, axis=-1) > 0

    def worst(self, sweeps: int = 8) -> Run:
        """The worst material that forward and backward runs find. It is no bound."""
        factor, best = self.flow.band.factor, None
        for start in (factor, 1.0):
            multiplier, last = start, -np.inf
            for _ in range(sweeps):
                run = self.run(multiplier)
                if best is None or run.value > best.value:
                    best = run
                if run.value <= last + 1e-6 * abs(run.value):
                    break
                last = run.value
                multiplier = np.where(self.raises(run), factor, 1 / factor)
        return best

    def bound(self, extra: float, creep: np.ndarray) -> tuple[float, np.ndarray, float]:
        """The bound of J1 and J4 from the trial with this creep strain at each time, under the load
        plus `extra` times the unit load, and its derivatives in `creep` and in `extra`."""
        if np.abs(creep - creep @ self.flow.projector).max() > 1e-9 * (1 + np.abs(creep).max()):
            raise ValueError("the creep strain of a trial must not change the volume")
        steps, weight = self.steps[:, None, None], self.weight[:, None]
        left = self.relax(creep)
        stress, rate = self.elastic + extra * self.unit + left, np.diff(creep, axis=0) / steps
        total, harmed = 0.0, 0.0
        by_stress, by_rate = np.zeros_like(creep), np.zeros_like(rate)
        for end in (slice(None, -1), slice(1, None)):
            value, x, y = self.flow.gap(stress[end], rate, extra * self.harm)
            total += float(self.steps @ value @ self.weight) / 2
            harmed += float(self.steps @ self.flow.equivalent(y) @ (self.weight * self.harm)) / 2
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
        by_extra = np.sum(weight * self.unit * by_stress) + harmed - (total + stored) / extra
        value = self.elastic_value + self.work(self.unit, creep[-1]) + total / extra + start
        return value, weight * (by_creep @ self.flow.projector), float(by_extra / extra)

    def highest_stress(self, trial: Trial) -> np.ndarray:
        """The highest equivalent stress of the trial at each point, from the first load on. The
        bound of the trial also covers every metal that yields, but nowhere below this stress (M2,
        M3). While the load comes on, the stress is on a line between the first two here."""
        left = self.relax(trial.creep)
        loaded = self.elastic + trial.extra * self.unit + left
        every = np.concatenate([left[:1], loaded]) @ self.flow.projector
        return self.flow.scale * np.linalg.norm(every, axis=-1).max(axis=0)

    @cached_property
    def even_extra(self) -> float:
        """The extra load that stresses the body as much as the load does, in the mean square."""
        most = max(self.elastic, key=lambda stress: self.work(stress, stress))
        push = self._effect(most, np.zeros_like(most))
        return float(np.sqrt(self.work(most, most) / self.work(push, push)))

    def recipe(self, run: Run) -> Trial:
        """The best trial of the form: a run plus `extra` times its backward run."""

        def trial(share: float) -> Trial:
            extra = float(np.exp(share)) * self.even_extra
            creep = run.creep + extra * run.backward
            return Trial(self.bound(extra, creep)[0], extra, creep)

        options = {"xatol": 0.03, "maxiter": 20}
        limits = (np.log(1e-5), 0.0)
        found = minimize_scalar(
            lambda share: trial(share).bound, bounds=limits, method="bounded", options=options
        )
        return trial(found.x)

    def search(self, run: Run, first: Trial, evaluations: int = 300) -> Trial:
        """A better trial, by minimisation from the `first` one, which came from this run."""
        middle, steps = (run.stress[1:] + run.stress[:-1]) / 2, self.steps[:, None, None]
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
            value, by_creep, by_extra = self.bound(extra, run.creep + extra * moved)
            earlier = np.cumsum(by_creep, axis=0)
            slopes = (
                [extra * (by_extra + np.sum(by_creep * moved))],
                (extra * of_end * earlier[-1]).ravel(),
                (-extra * steps * of_rate * earlier[:-1]).ravel(),
            )
            return value, np.concatenate(slopes)

        moved = (first.creep - run.creep) / first.extra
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
        creep = run.creep + extra * moved
        return min(first, Trial(self.bound(extra, creep)[0], extra, creep), key=lambda t: t.bound)


def on_section(
    structure: Structure,
    loads: np.ndarray,
    band: Band,
    times: np.ndarray,
    *,
    direction: np.ndarray | None = None,
    harm: np.ndarray | None = None,
) -> OneRun:
    """The question for a structure whose points have one stress each, with its load at each of the
    times: the displacement `direction @ u`, or the creep damage with `harm` for each point."""
    points = len(structure.weight)
    direction = np.zeros(structure.modes.shape[1]) if direction is None else direction
    stiff = (structure.modes.T * structure.weight) @ structure.modes
    return OneRun(
        flow=Flow(band, np.eye(1), 1.0),
        weight=structure.weight,
        relax=lambda creep: (creep[..., 0] @ structure.coupling.T)[..., None],
        elastic=np.array([structure.elastic_stress(load) for load in loads])[..., None],
        times=times,
        unit=structure.elastic_stress(direction)[:, None],
        elastic_value=float(direction @ np.linalg.solve(stiff, loads[-1])),
        harm=np.zeros(points) if harm is None else harm,
        start=np.zeros((points, 1)),
    )
