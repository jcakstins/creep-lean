"""Creep of a body whose stiffness, yield stress, creep rate and ductility change while it carries
load, and the bound that one run gives for every creep rate in a band
(`lean/Part8/GrowingSolid.lean`, `lean/Part8/GrowingMetal.lean`).

The properties stay the same within each time step. New stiffness forms free of stress: where the
stiffness rises from one step to the next, neither the stress nor the strain changes (`IsRun`). Such
a body is itself one of those that the statements are about, so its bound holds for any number of
steps.

Stresses are in units in which the largest modulus is 1. An array of one stress for each point, or
of a tensor's six numbers, has the points before the last axis."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from functools import cached_property
from typing import NamedTuple, Protocol

import numpy as np
from scipy.optimize import minimize, minimize_scalar

from part7.one_run import Flow, march
from part7.yielding import MARGIN, Metal, Yielding

SMALLEST_EXTRA = 1e-5
"""The least extra load of a trial, over the one that stresses the body as much as its load does."""


class Body(Protocol):
    """A body with the stiffness of one instant."""

    weight: np.ndarray
    """The share of the volume of each integration point."""
    stiffness: np.ndarray
    """The most stress that a unit of creep strain can take away at each point."""

    def loaded(self, load: np.ndarray) -> np.ndarray:
        """The elastic stress under this load."""

    def relax(self, strain: np.ndarray) -> np.ndarray:
        """The stress that a creep strain leaves without load."""

    def compliance(self, stress: np.ndarray) -> np.ndarray:
        """The elastic strain of this stress."""


class Path(NamedTuple):
    """A run: the stress at each time, and the creep strain and plastic strain of each step."""

    stress: np.ndarray
    creep: np.ndarray
    plastic: np.ndarray


class Backward(NamedTuple):
    """A backward run: its stress at each time, which is what a little creep there does to the
    damage beyond its own, and the creep and plastic strain of each step, counted back in time."""

    stress: np.ndarray
    creep: np.ndarray
    plastic: np.ndarray


class Trial(NamedTuple):
    """A trial run: the bound that it gives, its extra load, the stress that it has more than the
    metal at the start, and its creep strain and plastic strain in each step."""

    bound: float
    extra: float
    start: np.ndarray
    creep: np.ndarray
    plastic: np.ndarray


@dataclass(frozen=True)
class Growing:
    """The question: how much creep damage does a region collect? `loads` is the load at each of the
    `times`, a straight line in between, and the body is without load and stress before the first.
    `bodies`, `flows`, `harm` and `metals` are those of each step. `harm` is, for each point of the
    region, one over its ductility and over the volume of the region. A metal yields as in Part VII,
    without hardening, or does not if there is none."""

    times: np.ndarray
    loads: np.ndarray
    bodies: Sequence[Body]
    flows: Sequence[Flow]
    harm: np.ndarray
    metals: Sequence[Metal] | None = None

    @cached_property
    def steps(self) -> np.ndarray:
        return np.diff(self.times)

    @cached_property
    def weight(self) -> np.ndarray:
        return self.bodies[0].weight

    @cached_property
    def begin(self) -> np.ndarray:
        """The elastic stress at the first of the times."""
        return self.bodies[0].loaded(self.loads[0])

    @cached_property
    def moves(self) -> np.ndarray:
        """The elastic change of the stress in each step."""
        return np.array(
            [
                body.loaded(change) if change.any() else np.zeros_like(self.begin)
                for body, change in zip(self.bodies, np.diff(self.loads, axis=0), strict=True)
            ]
        )

    @cached_property
    def yieldings(self) -> list[Yielding] | None:
        if self.metals is None:
            return None
        if any(np.any(metal.hardening) for metal in self.metals):
            raise ValueError("the metal of a growing body has no hardening here")
        return [
            Yielding(metal, body.relax, flow.projector, flow.scale, self.weight, body.stiffness)
            for metal, body, flow in zip(self.metals, self.bodies, self.flows, strict=True)
        ]

    def work(self, stress: np.ndarray, strain: np.ndarray) -> float:
        return float(np.sum(self.weight[:, None] * stress * strain))

    def grown(self, path: Path) -> np.ndarray:
        """The equivalent creep strain that each step adds at each point."""
        return np.array(
            [flow.equivalent(creep) for flow, creep in zip(self.flows, path.creep, strict=True)]
        )

    def value(self, path: Path) -> float:
        """The damage at the end."""
        return float(np.sum(self.weight * self.harm * self.grown(path)))

    def forward(self, multiplier: np.ndarray | float = 1.0, *, total: bool = False) -> Path:
        """The run of the material that creeps `multiplier` times as fast as the middle of the band,
        everywhere or at each step and point, and that yields at the least stress. With `total` the
        stress is instead the modulus of the instant times the whole elastic strain, so that new
        stiffness takes up stress as soon as it is there (`total_form_gains`)."""
        multiplier = np.broadcast_to(multiplier, (len(self.steps), len(self.weight)))
        now, nothing = self.begin, np.zeros_like(self.begin)
        stress, creeps, plastics, strain = [now], [], [], nothing
        for k, (step, body, flow) in enumerate(
            zip(self.steps, self.bodies, self.flows, strict=True)
        ):
            if total and k and body is not self.bodies[k - 1]:
                now = body.loaded(self.loads[k]) + body.relax(strain)

            def rate(share: float, creep: np.ndarray, at: tuple = (k, now, body, flow)):
                k, now, body, flow = at
                return flow.rate(now + share * self.moves[k] + body.relax(creep), multiplier[k])

            around = np.stack([now, now + self.moves[k]])
            creep = march(rate, nothing, step, flow.decay(around, multiplier[k]))
            now, plastic = now + self.moves[k] + body.relax(creep), nothing
            if self.yieldings:
                yielding = self.yieldings[k]
                plastic = yielding.flow(now, nothing, yielding.least)
                now = now + body.relax(plastic) if plastic.any() else now
            strain = strain + creep + plastic
            for each, new in ((stress, now), (creeps, creep), (plastics, plastic)):
                each.append(new)
        return Path(np.array(stress), np.array(creeps), np.array(plastics))

    def _push(self, k: int, stress: np.ndarray) -> np.ndarray:
        """What a little creep does to the damage by itself."""
        return self.harm[k][:, None] * self.flows[k].direction(stress)

    def backward(self, path: Path, multiplier: np.ndarray | float = 1.0) -> Backward:
        """The backward run: linear creep and flow from the end to the start, with the tangent of
        this run. The stiffness falls again on the way, and what is there keeps its stress."""
        multiplier = np.broadcast_to(multiplier, (len(self.steps), len(self.weight)))
        now = nothing = np.zeros_like(self.begin)
        stress, creeps, plastics = [now], [], []
        for k in range(len(self.steps) - 1, -1, -1):
            body, flow, end, flowed = self.bodies[k], self.flows[k], path.stress[k + 1], nothing
            if path.plastic[k].any():
                yielding = self.yieldings[k]
                flowed = yielding.backward(
                    self._push(k, end) + now,
                    nothing,
                    yielding.effective(end, nothing),
                    path.plastic[k],
                )
                now = now + body.relax(flowed)
                end = end - body.relax(path.plastic[k])  # the stress before the metal flowed

            def rate(share: float, creep: np.ndarray, at: tuple = (k, now, end, body, flow)):
                k, now, end, body, flow = at
                around = share * path.stress[k] + (1 - share) * end
                effect = self._push(k, around) + now + body.relax(creep)
                return flow.tangent(around, multiplier[k], effect)

            decay = flow.decay(np.stack([path.stress[k], end]), multiplier[k])
            creep = march(rate, nothing, self.steps[k], decay)
            now = now + body.relax(creep)
            for each, new in ((stress, now), (creeps, creep), (plastics, flowed)):
                each.append(new)
        return Backward(*(np.array(each[::-1]) for each in (stress, creeps, plastics)))

    def worst(self, sweeps: int = 6) -> tuple[float, Path]:
        """The worst material that forward and backward runs find, and its damage. It is no
        bound."""
        factor = np.array([np.broadcast_to(f.band.factor, self.weight.shape) for f in self.flows])
        multiplier, best = factor, None
        for _ in range(sweeps):
            path = self.forward(multiplier)
            value = self.value(path)
            if best is not None and value <= best[0] * (1 + 1e-6):
                break
            best = value, path
            effect = self.backward(path, multiplier).stress
            raises = []
            for k, flow in enumerate(self.flows):
                middle = (path.stress[k] + path.stress[k + 1]) / 2
                along = self._push(k, middle) + (effect[k] + effect[k + 1]) / 2
                raises.append(np.sum((along @ flow.projector) * middle, axis=-1) > 0)
            multiplier = np.where(raises, factor, 1 / factor)
        return best

    def bound(
        self, extra: float, start: np.ndarray, creep: np.ndarray, plastic: np.ndarray
    ) -> float:
        """The bound from this trial, of `ductilityExhaustion_le` with the hardening 0, or of
        `ductilityExhaustion_le_of_perfect` if the metal yields: then the gap is needed only up to
        the largest yield stress."""
        return self._bound(extra, start, creep, plastic)[0]

    def _bound(
        self, extra: float, start: np.ndarray, creep: np.ndarray, plastic: np.ndarray
    ) -> tuple[float, np.ndarray, np.ndarray, float]:
        """The same, and its derivatives in the stress at the start, in the creep of each step and
        in `extra`."""
        now, total, harmed = self.begin + start, 0.0, 0.0
        pushes = np.zeros((len(self.steps) + 1, *now.shape))
        by_creep = np.zeros_like(creep)
        for k, step in enumerate(self.steps):
            body, flow = self.bodies[k], self.flows[k]
            most = np.inf if self.metals is None else self.metals[k].most
            rate, before = creep[k] / step, now
            now = now + self.moves[k] + body.relax(creep[k] + plastic[k])
            for at, stress in ((k, before), (k + 1, now)):
                value, x, y = flow.gap(stress, rate, extra * self.harm[k], most)
                total += step / 2 * float(self.weight @ value)
                harmed += step / 2 * float((self.weight * self.harm[k]) @ flow.equivalent(y))
                pushes[at] += step / 2 * (y - rate)
                by_creep[k] += (x - stress @ flow.projector) / 2
            if self.yieldings:
                yielding = self.yieldings[k]
                ends = np.stack([before, now]) @ flow.projector
                if not yielding.allows(ends):
                    raise ValueError("the stress of the trial passes the least yield stress")
                flowed = np.stack([np.zeros_like(plastic[k]), plastic[k]])
                total += yielding.cost(ends, flowed)
                pushes[k] -= plastic[k] / 2
                pushes[k + 1] -= plastic[k] / 2
        strain = self.bodies[0].compliance(start)
        stored = self.work(strain, start) / 2
        later = np.cumsum(pushes[::-1], axis=0)[::-1]
        for k, (body, flow) in enumerate(zip(self.bodies, self.flows, strict=True)):
            by_creep[k] += body.relax(later[k + 1]) @ flow.projector
        weight = self.weight[:, None]
        by_start = weight * (later[0] + strain) / extra
        by_extra = (harmed - (total + stored) / extra) / extra
        return (total + stored) / extra, by_start, weight * by_creep / extra, by_extra

    @cached_property
    def even_extra(self) -> float:
        """The extra load that stresses the body as much as the load does, in the mean square."""
        most = self.bodies[-1].loaded(self.loads[-1])
        push = self._push(len(self.steps) - 1, most)
        return float(np.sqrt(self.work(most, most) / self.work(push, push)))

    def _trial(
        self, extra: float, start: np.ndarray, creep: np.ndarray, guess: np.ndarray
    ) -> Trial:
        """The trial with this creep. If the metal yields, its plastic strain in each step is the
        `guess` with what the yield stress asks."""
        plastic = np.zeros_like(creep)
        if self.yieldings:
            now = self.begin + start
            for k, yielding in enumerate(self.yieldings):
                limit, relax = _inside(yielding), self.bodies[k].relax
                if k == 0:
                    first = yielding.flow(now, np.zeros_like(now), limit)
                    start, now = start + relax(first), now + relax(first)
                push = now + self.moves[k] + relax(creep[k])
                plastic[k] = yielding.flow(push, guess[k], limit)
                now = push + relax(plastic[k])
        return Trial(self.bound(extra, start, creep, plastic), extra, start, creep, plastic)

    def recipe(self, path: Path, backward: Backward) -> Trial:
        """The best trial of the form: a run plus `extra` times its backward run."""

        def trial(share: float) -> Trial:
            extra = float(np.exp(share)) * self.even_extra
            return self._trial(
                extra,
                extra * backward.stress[0],
                path.creep - extra * backward.creep,
                path.plastic - extra * backward.plastic,
            )

        found = minimize_scalar(
            lambda share: trial(share).bound,
            bounds=(np.log(SMALLEST_EXTRA), 0.0),
            method="bounded",
            options={"xatol": 0.03, "maxiter": 20},
        )
        return trial(found.x)

    def search(self, path: Path, first: Trial, evaluations: int = 300) -> Trial:
        """A better trial for a metal that does not yield, by minimisation from the `first` one,
        which came from this run."""
        if self.yieldings:
            raise ValueError("the search is for a metal that does not yield")
        shape, steps = path.creep.shape, self.steps[:, None, None]
        middle = (path.stress[1:] + path.stress[:-1]) / 2
        slope = np.empty(shape[:2])
        for k, flow in enumerate(self.flows):
            size = flow.scale * np.linalg.norm(middle[k] @ flow.projector, axis=-1)
            slope[k] = flow.band.exponent * flow.scale**2 * size ** (flow.band.exponent - 1)
        # steps of these sizes change the bound about equally at every point and time
        of_creep = steps * np.sqrt((slope + 1e-9) / (self.steps[:, None] * self.weight))[..., None]
        of_start = 1 / np.sqrt(self.weight)[:, None]
        points = self.begin.size
        begun, moved = first.start / first.extra, (first.creep - path.creep) / first.extra
        relax = self.bodies[0].relax

        def unpack(z: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
            strain = of_start * z[1 : 1 + points].reshape(shape[1:])
            return (
                float(np.exp(z[0])),
                begun + relax(strain),
                moved + of_creep * z[1 + points :].reshape(shape),
            )

        def objective(z: np.ndarray) -> tuple[float, np.ndarray]:
            extra, more, creep = unpack(z)
            value, by_start, by_creep, by_extra = self._bound(
                extra, extra * more, path.creep + extra * creep, np.zeros(shape)
            )
            of_strain = self.weight[:, None] * relax(by_start / self.weight[:, None])
            along = np.sum(by_start * more) + np.sum(by_creep * creep)
            slopes = (
                [extra * (by_extra + along)],
                (extra * of_start * of_strain).ravel(),
                (extra * of_creep * by_creep).ravel(),
            )
            return value, np.concatenate(slopes)

        found = minimize(
            objective,
            np.concatenate([[np.log(first.extra)], np.zeros(points + moved.size)]),
            jac=True,
            method="L-BFGS-B",
            options={"maxfun": evaluations, "maxiter": evaluations, "maxcor": 25, "ftol": 1e-10},
        )
        extra, more, creep = unpack(found.x)
        better = self._trial(extra, extra * more, path.creep + extra * creep, np.zeros(shape))
        return min(first, better, key=lambda trial: trial.bound)


def _inside(yielding: Yielding) -> np.ndarray:
    """A yield stress a little below the least one, so that the errors of a trial keep it within."""
    return (1 - MARGIN) * yielding.least
