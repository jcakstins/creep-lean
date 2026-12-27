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
(J3), and nothing is lost to the time steps.

The metal may also yield (P1 to P4). The trial then has a plastic strain of its own, which keeps its
stress within the least yield stress. Loads and thermal strains may come and go."""

from __future__ import annotations

from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cached_property
from typing import NamedTuple

import numpy as np
from scipy.optimize import minimize, minimize_scalar

from .materials import Band
from .structure import Structure
from .yielding import Metal, Yielding

LONGEST_STEP = 1.0
"""The longest part of a Runge-Kutta step, in units of the time in which the most stressed point
would lose its stress. The method is stable up to 2.8."""

ROUND = 16
"""The evaluations in one round of a search for a metal that yields."""

BLOCK = 4000
"""The gaps of a history are searched for in blocks of this many, on all processors, which keeps
each block in the cache. It changes no number."""


def march(rate: Callable, creep: np.ndarray, step: float, decay: float) -> np.ndarray:
    """The creep after a time step, by Runge-Kutta steps. `rate` takes the share of the step and the
    creep. `decay` is how fast the most stressed point would lose a small extra stress."""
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
        self,
        stress: np.ndarray,
        rate: np.ndarray,
        harm: np.ndarray | float = 0.0,
        most: np.ndarray | float = np.inf,
    ) -> tuple[np.ndarray, ...]:
        """The most that `(stress - x) @ (y - rate) + harm * equivalent(y)` can be for a stress `x`
        and a creep rate `y` that the band allows together, and the active part of `x`, and the `y`,
        that reach it. The equivalent stress `x` is no higher than `most`.

        By K3 and K6 only the sizes of the active stress, `p`, and of the rate have to be tried. The
        product is convex in the latter, so only the edges of the band matter. The search over `p`
        narrows six times. What is then left between two tries is less than an eighth of the bend
        of the curve over them, and the whole bend is added, so the gap errs on the safe side."""
        shape = stress.shape[:-1]
        given = [x.reshape(-1, stress.shape[-1]) for x in (stress, rate)]
        for each in (self.band.middle, self.band.factor, harm, most):
            given.append(np.broadcast_to(each, shape).ravel())
        starts = range(0, len(given[0]), BLOCK)
        if len(starts) == 1:
            found = self._gap(*given)
        else:
            blocks = [[x[start : start + BLOCK] for start in starts] for x in given]
            with ThreadPoolExecutor() as pool:
                parts = zip(*pool.map(self._gap, *blocks), strict=True)
                found = [np.concatenate(part) for part in parts]
        return tuple(x.reshape(*shape, *x.shape[1:]) for x in found)

    def _gap(
        self,
        stress: np.ndarray,
        rate: np.ndarray,
        middle: np.ndarray,
        factor: np.ndarray,
        harm: np.ndarray,
        most: np.ndarray,
    ) -> tuple[np.ndarray, ...]:
        """The same for a list of points with the band of each."""
        n, active = self.band.exponent, stress @ self.projector
        own, cross = np.sum(active**2, axis=-1), np.sum(active * rate, axis=-1)
        other = np.sum(rate**2, axis=-1)
        best = np.full(own.shape, -np.inf)
        at_stress, at_rate = np.zeros_like(active), np.zeros_like(active)
        push = harm / self.scale
        for edge in (factor, 1 / factor):
            a = edge * middle * self.scale ** (n + 1)
            high = 2 * np.maximum(np.sqrt(own) + push, (np.sqrt(other) / a) ** (1 / n))
            high = top = np.minimum(high, most / self.scale)
            low = np.zeros_like(high)
            for count in (33, 9, 9, 9, 9, 9, 9):
                p = low[..., None] + (high - low)[..., None] * np.linspace(0, 1, count)
                y = a[..., None] * p**n
                both = y**2 * own[..., None] + p**2 * other[..., None]
                size = both + 2 * y * p * cross[..., None]
                value = np.sqrt(np.maximum(size, 0)) + (push[..., None] - p) * y
                found = np.argmax(value, axis=-1)[..., None]
                width, centre = (high - low) / (count - 1), np.take_along_axis(p, found, -1)[..., 0]
                low, high = np.maximum(centre - width, 0), np.minimum(centre + width, top)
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


class Strains(NamedTuple):
    """The creep strain and the plastic strain at each time."""

    creep: np.ndarray
    plastic: np.ndarray


class Run(NamedTuple):
    """A run of one material: the quantity in question at the end, the creep strain, the plastic
    strain and the stress at each time, and the backward run."""

    value: float
    creep: np.ndarray
    plastic: np.ndarray
    stress: np.ndarray
    backward: Strains


class Trial(NamedTuple):
    """A trial run: the bound that it gives, its extra load, and its creep strain and plastic strain
    at each time."""

    bound: float
    extra: float
    creep: np.ndarray
    plastic: np.ndarray | None


@dataclass(frozen=True)
class OneRun:
    """The question: how far can a quantity go for any material in the band? The quantity is

        elastic_value + sum(weight * unit @ strain) + sum(weight * harm * accumulated creep)

    where `strain` is the creep and plastic strain at the end and the accumulated creep is the
    equivalent creep rate summed over time. For a displacement `unit` is the elastic stress under
    the load that does work on it, `elastic_value` is the displacement without creep, and `harm` is
    zero. For the mean creep damage of a region `harm` is, for each point of the region, one over
    its ductility and over the volume of the region.

    `weight` is the share of the volume of each integration point. `elastic` is the stress without
    creep at each time, a straight line in between, from the loads and the thermal strains. `relax`
    takes creep strains, at one time or many, to the stresses that they leave without load, and
    `stiffness` is the most that a unit of creep strain can take away at each point. The `metal`
    yields, or does not if there is none. Plastic strain is no harm. Stresses are in units in which
    the modulus is 1."""

    flow: Flow
    weight: np.ndarray
    relax: Callable[[np.ndarray], np.ndarray]
    elastic: np.ndarray
    times: np.ndarray
    unit: np.ndarray
    elastic_value: float
    harm: np.ndarray
    stiffness: np.ndarray
    metal: Metal | None = None

    @cached_property
    def steps(self) -> np.ndarray:
        return np.diff(self.times)

    @cached_property
    def yielding(self) -> Yielding | None:
        if self.metal is None:
            return None
        projector, scale = self.flow.projector, self.flow.scale
        return Yielding(self.metal, self.relax, projector, scale, self.weight, self.stiffness)

    @cached_property
    def _highest(self) -> np.ndarray | float:
        """The highest equivalent stress that the metal can have. Hardening may take it further than
        any limit known here."""
        if self.metal is None:
            return np.inf
        return np.where(np.asarray(self.metal.hardening) > 0, np.inf, self.metal.most)

    def work(self, stress: np.ndarray, strain: np.ndarray) -> float:
        return float(np.sum(self.weight[:, None] * stress * strain))

    def value(self, creep: np.ndarray, plastic: np.ndarray | float = 0.0) -> float:
        """The quantity at the end of a history with this creep strain and plastic strain at each
        time. Creep that turns within a step is counted along the straight line."""
        grown = np.sum(self.flow.equivalent(np.diff(creep, axis=0)), axis=0)
        harm = float(np.sum(self.weight * self.harm * grown))
        end = creep[-1] + np.broadcast_to(plastic, creep.shape)[-1]
        return self.elastic_value + self.work(self.unit, end) + harm

    def forward(self, multiplier: np.ndarray) -> Strains:
        """The creep strain and the plastic strain at each time of the material with this multiple
        of the middle of the band at each step and point, and with the least yield stress. In each
        step it creeps first and then flows as much as it must."""
        yielding, nothing = self.yielding, np.zeros_like(self.unit)
        flowed = nothing
        if yielding:
            flowed = yielding.flow(self.elastic[0], nothing, yielding.least)
        creep, plastic = [nothing], [flowed]
        for k, step in enumerate(self.steps):

            def rate(share: float, now: np.ndarray, before: tuple = (k, flowed)) -> np.ndarray:
                k, flowed = before
                elastic = (1 - share) * self.elastic[k] + share * self.elastic[k + 1]
                return self.flow.rate(elastic + self.relax(now + flowed), multiplier[k])

            around = self.elastic[k : k + 2] + self.relax(creep[-1] + flowed)
            decay = self.flow.decay(around, multiplier[k])
            creep.append(march(rate, creep[-1], step, decay))
            if yielding:
                push = self.elastic[k + 1] + self.relax(creep[-1])
                flowed = yielding.flow(push, flowed, yielding.least)
                plastic.append(flowed)
        creep, still = np.array(creep), (len(self.times), *nothing.shape)
        return Strains(creep, np.array(plastic) if yielding else np.broadcast_to(0.0, still))

    def _effect(self, stress: np.ndarray, backward: np.ndarray) -> np.ndarray:
        """What a little creep does to the quantity, by the strain of the backward run."""
        push = self.harm[:, None] * self.flow.direction(stress)
        return self.unit + push + self.relax(backward)

    def backward(self, multiplier: np.ndarray, plastic: np.ndarray, stress: np.ndarray) -> Strains:
        """The backward run: linear creep and flow from the end to the start, with the tangent of
        the forward run. Its stress is the effect on the quantity of a little creep at each time and
        point."""
        creep, flowed = [np.zeros_like(self.unit)], [np.zeros_like(self.unit)]
        for k in range(len(self.steps) - 1, -1, -1):
            before, end, gained = flowed[-1], stress[k + 1], plastic[k + 1] - plastic[k]
            if self.yielding and gained.any():
                before = before + self.yielding.backward(
                    self.unit + self.relax(creep[-1] + before),
                    before,
                    self.yielding.effective(stress[k + 1], plastic[k + 1]),
                    gained,
                )
                end = end - self.relax(gained)  # the stress before the metal flowed

            def rate(share: float, now: np.ndarray, ends: tuple = (stress[k], end, before, k)):
                first, last, fixed, step = ends
                around = share * first + (1 - share) * last
                return self.flow.tangent(
                    around, multiplier[step], self._effect(around, now + fixed)
                )

            decay = self.flow.decay(np.stack([stress[k], end]), multiplier[k])
            creep.append(march(rate, creep[-1], self.steps[k], decay))
            flowed.append(before)
        return Strains(np.array(creep[::-1]), np.array(flowed[::-1]))

    def run(self, multiplier: np.ndarray | float) -> Run:
        """The run of the material that creeps `multiplier` times as fast as the middle of the
        band, everywhere or at each step and point."""
        multiplier = np.broadcast_to(multiplier, (len(self.steps), len(self.weight)))
        creep, plastic = self.forward(multiplier)
        stress = self.elastic + self.relax(creep + plastic)
        backward = self.backward(multiplier, plastic, stress)
        return Run(self.value(creep, plastic), creep, plastic, stress, backward)

    def raises(self, run: Run) -> np.ndarray:
        """Whether more creep raises the quantity, at each step and point of this run."""
        effect = self._effect(run.stress, run.backward.creep + run.backward.plastic)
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

    def bound(
        self, extra: float, creep: np.ndarray, plastic: np.ndarray | None = None
    ) -> tuple[float, np.ndarray, float]:
        """The bound of J1, J4, P2 and P4 from the trial with this creep strain and plastic strain
        at each time, under the load plus `extra` times the unit load, and its derivatives in
        `creep` and in `extra`."""
        return self._bound(extra, creep, plastic, None)

    def _bound(
        self, extra: float, creep: np.ndarray, plastic: np.ndarray | None, pulls: np.ndarray | None
    ) -> tuple[float, np.ndarray, float]:
        """The same. With `pulls` the wall of a search takes the place of the yield limit, and the
        value is no bound."""
        if np.abs(creep - creep @ self.flow.projector).max() > 1e-9 * (1 + np.abs(creep).max()):
            raise ValueError("the creep strain of a trial must not change the volume")
        steps, weight = self.steps[:, None, None], self.weight[:, None]
        begun = creep[0] if plastic is None else creep[0] + plastic[0]
        ended = creep[-1] if plastic is None else creep[-1] + plastic[-1]
        left = self.relax(creep if plastic is None else creep + plastic)
        stress, rate = self.elastic + extra * self.unit + left, np.diff(creep, axis=0) / steps
        total, harmed = 0.0, 0.0
        by_stress, by_rate = np.zeros_like(creep), np.zeros_like(rate)
        for end in (slice(None, -1), slice(1, None)):
            value, x, y = self.flow.gap(stress[end], rate, extra * self.harm, self._highest)
            total += float(self.steps @ value @ self.weight) / 2
            harmed += float(self.steps @ self.flow.equivalent(y) @ (self.weight * self.harm)) / 2
            by_stress[end] += steps / 2 * (y - rate)
            by_rate += (x - stress[end] @ self.flow.projector) / 2
        stored = -self.work(begun, left[0]) / 2
        if self.yielding:
            if plastic is None:
                raise ValueError("the trial needs a plastic strain, as the metal yields")
            effective = self.yielding.effective(stress, plastic)
            total += self.yielding.cost(effective, plastic)
            stored += self.yielding.stored(plastic[0])
            if pulls is not None:
                value, push = self.yielding.wall(effective, pulls)
                total += value
                by_stress += push
            elif not self.yielding.allows(effective):
                raise ValueError("the stress of the trial passes the least yield stress")
            for end in (slice(None, -1), slice(1, None)):
                by_stress[end] -= np.diff(plastic, axis=0) / 2
        start = stored / extra - self.work(self.unit, begun)
        by_creep = self.relax(by_stress)
        by_creep[1:] += by_rate
        by_creep[:-1] -= by_rate
        by_creep /= extra
        by_creep[-1] += self.unit
        by_creep[0] -= left[0] / extra + self.unit
        by_extra = np.sum(weight * self.unit * by_stress) + harmed - (total + stored) / extra
        value = self.elastic_value + self.work(self.unit, ended) + total / extra + start
        return value, weight * (by_creep @ self.flow.projector), float(by_extra / extra)

    @cached_property
    def even_extra(self) -> float:
        """The extra load that stresses the body as much as the load does, in the mean square."""
        most = max(self.elastic, key=lambda stress: self.work(stress, stress))
        push = self._effect(most, np.zeros_like(most))
        return float(np.sqrt(self.work(most, most) / self.work(push, push)))

    def _trial(self, extra: float, creep: np.ndarray, guess: np.ndarray | None) -> Trial:
        """The trial with this creep strain. If the metal yields, its plastic strain is the `guess`
        with what the yield stress asks."""
        plastic = None
        if self.yielding:
            push = self.elastic + extra * self.unit + self.relax(creep)
            plastic = self.yielding.follow(push, guess)
        return Trial(self.bound(extra, creep, plastic)[0], extra, creep, plastic)

    def recipe(self, run: Run) -> Trial:
        """The best trial of the form: a run plus `extra` times its backward run."""

        def trial(share: float) -> Trial:
            extra = float(np.exp(share)) * self.even_extra
            creep = run.creep + extra * run.backward.creep
            return self._trial(extra, creep, run.plastic + extra * run.backward.plastic)

        options = {"xatol": 0.03, "maxiter": 20}
        limits = (np.log(1e-5), 0.0)
        found = minimize_scalar(
            lambda share: trial(share).bound, bounds=limits, method="bounded", options=options
        )
        return trial(found.x)

    def search(self, run: Run, first: Trial, evaluations: int = 300, memory: int = 25) -> Trial:
        """A better trial, by minimisation from the `first` one, which came from this run. The
        method is L-BFGS, which keeps `memory` pairs of trials.

        For a metal that yields it goes in rounds. In each the plastic strain stays as it is, and a
        wall stands in for the yield limit. Then the plastic strain follows."""
        if not self.yielding:
            return min(first, self._descend(run, first, evaluations, memory), key=_by_bound)
        best = last = first
        for _ in range(max(1, evaluations // ROUND)):
            last = self._descend(run, last, ROUND, memory)
            best = min(best, last, key=_by_bound)
        return best

    def _descend(self, run: Run, first: Trial, evaluations: int, memory: int) -> Trial:
        middle, steps = (run.stress[1:] + run.stress[:-1]) / 2, self.steps[:, None, None]
        n, scale = self.flow.band.exponent, self.flow.scale
        size = scale * np.linalg.norm(middle @ self.flow.projector, axis=-1)
        slope = n * scale**2 * size ** (n - 1)
        # steps of these sizes change the bound about equally at every point and time
        of_rate = np.sqrt((slope + 1e-9) / (self.steps[:, None] * self.weight))[..., None]
        of_end, shape = 1 / np.sqrt(self.weight)[:, None], self.unit.shape
        pulls = self.yielding.pulls(first.plastic) if self.yielding else None

        def unpack(z: np.ndarray) -> tuple[float, np.ndarray]:
            end = of_end * z[1 : 1 + self.unit.size].reshape(shape)
            moves = steps * of_rate * z[1 + self.unit.size :].reshape(-1, *shape)
            later = np.cumsum(moves[::-1], axis=0)[::-1]
            return float(np.exp(z[0])), end - np.concatenate([later, np.zeros((1, *shape))])

        def objective(z: np.ndarray) -> tuple[float, np.ndarray]:
            extra, moved = unpack(z)
            creep = run.creep + extra * moved
            value, by_creep, by_extra = self._bound(extra, creep, first.plastic, pulls)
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
        options = {"maxfun": evaluations, "maxiter": evaluations, "maxcor": memory, "ftol": 1e-9}
        found = minimize(
            objective, np.concatenate(start), jac=True, method="L-BFGS-B", options=options
        )
        extra, moved = unpack(found.x)
        return self._trial(extra, run.creep + extra * moved, first.plastic)


def _by_bound(trial: Trial) -> float:
    return trial.bound


def on_section(
    structure: Structure,
    loads: np.ndarray,
    band: Band,
    times: np.ndarray,
    *,
    direction: np.ndarray | None = None,
    harm: np.ndarray | None = None,
    metal: Metal | None = None,
    mismatch: np.ndarray | None = None,
) -> OneRun:
    """The question for a structure whose points have one stress each, with its load at each of the
    times: the displacement `direction @ u`, or the creep damage with `harm` for each point.
    `mismatch` is the strain that each point would take on its own at each time, such as a thermal
    strain."""
    points = len(structure.weight)
    direction = np.zeros(structure.modes.shape[1]) if direction is None else direction
    mismatch = np.zeros((len(times), points)) if mismatch is None else mismatch
    stiff = (structure.modes.T * structure.weight) @ structure.modes
    unit, moved = structure.elastic_stress(direction), np.linalg.solve(stiff, loads[-1])
    loaded = np.array([structure.elastic_stress(load) for load in loads])
    return OneRun(
        flow=Flow(band, np.eye(1), 1.0),
        weight=structure.weight,
        relax=lambda creep: (creep[..., 0] @ structure.coupling.T)[..., None],
        elastic=(loaded + mismatch @ structure.coupling.T)[..., None],
        times=times,
        unit=unit[:, None],
        elastic_value=float(direction @ moved + structure.weight * unit @ mismatch[-1]),
        harm=np.zeros(points) if harm is None else harm,
        stiffness=np.ones(points),
        metal=metal,
    )
