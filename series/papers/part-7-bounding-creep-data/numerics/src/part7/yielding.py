"""Metal that yields, and hardens as its yield surface moves (`lean/Part7/Hardening.lean`)."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from functools import cached_property

import numpy as np

YIELD_ERROR = 1e-6
"""How far a stress may lie from the yield surface, as a share of the yield stress."""

MARGIN = 4 * YIELD_ERROR
"""A trial yields this much below the least yield stress, so that its errors keep it within."""

WALL = 3.0
"""How steeply a search is pushed back from the yield limit, in units of the modulus. It changes how
fast a search gets there, and no bound."""

MOST_CORRECTIONS = 2000
MOST_BACKWARD = 200


@dataclass(frozen=True)
class Metal:
    """Metal that yields at a von Mises stress between `least` and `most`, which may differ from
    point to point. `hardening` moves the yield surface by that many times the plastic strain
    tensor (Prager's rule). In a tension test the stress then rises by 3/2 of it for each unit of
    plastic strain, and in a model with one stress for each point by itself."""

    least: float | np.ndarray
    most: float | np.ndarray
    hardening: float | np.ndarray = 0.0

    def __post_init__(self) -> None:
        if np.any(np.less(self.most, self.least)) or np.any(np.less(self.hardening, 0)):
            raise ValueError(
                "a yield stress cannot be above its upper limit, nor hardening below 0"
            )


@dataclass(frozen=True)
class Yielding:
    """The plastic flow of a metal in a body. `relax`, `projector`, `scale` and `weight` are those
    of `OneRun`. `stiffness` is, for each point, the most stress that a unit of plastic strain can
    take away."""

    metal: Metal
    relax: Callable[[np.ndarray], np.ndarray]
    projector: np.ndarray
    scale: float
    weight: np.ndarray
    stiffness: np.ndarray

    def _column(self, value: float | np.ndarray) -> np.ndarray:
        return np.broadcast_to(value, self.weight.shape)[:, None]

    @cached_property
    def least(self) -> np.ndarray:
        """The least size of the active stress at which the metal yields."""
        return self._column(self.metal.least) / self.scale

    @cached_property
    def most(self) -> np.ndarray:
        return self._column(self.metal.most) / self.scale

    @cached_property
    def hardening(self) -> np.ndarray:
        return self._column(self.metal.hardening)

    @cached_property
    def _step(self) -> np.ndarray:
        """The longest step of the iterations that never overshoots."""
        return 1 / (self.stiffness[:, None] + self.hardening)

    def effective(self, stress: np.ndarray, plastic: np.ndarray) -> np.ndarray:
        """The active stress less the back stress, which the yield surface limits."""
        return stress @ self.projector - self.hardening * plastic

    def flow(self, push: np.ndarray, before: np.ndarray, limit: np.ndarray) -> np.ndarray:
        """The plastic strain after a step in which the metal flows only as much as it must, from
        the plastic strain `before`. `push` is the stress without any plastic strain at the end.
        This is Prandtl and Reuss's law by backward Euler.

        The new strain makes the elastic energy plus the plastic work least. The iteration goes down
        that energy with Nesterov's momentum, so it ends unless the load is more than the body can
        carry."""
        step, weight = self._step, self.weight[:, None] / self._step
        now = at = before
        momentum = 1.0
        for _ in range(MOST_CORRECTIONS):
            moved = at - before + step * self.effective(push + self.relax(at), at)
            size = np.maximum(np.linalg.norm(moved, axis=1, keepdims=True), 1e-300)
            new = before + np.maximum(1 - step * limit / size, 0) * moved
            if np.all(np.abs(new - at) <= YIELD_ERROR * step * limit):
                return new
            if np.sum(weight * (at - new) * (new - now)) > 0:  # it has gone too far
                momentum = 1.0
            following = (1 + np.sqrt(1 + 4 * momentum**2)) / 2
            at = new + (momentum - 1) / following * (new - now)
            now, momentum = new, following
        raise ValueError("the load is more than the solid can carry")

    def follow(self, push: np.ndarray, guess: np.ndarray) -> np.ndarray:
        """A plastic strain at each time that keeps the stress just within the least yield stress
        and flows in each step as the `guess` does, but for what the yield stress asks. `push` is
        the stress without plastic strain at each time."""
        limit = (1 - MARGIN) * self.least
        plastic = [self.flow(push[0], guess[0], limit)]
        for now, flowed in zip(push[1:], np.diff(guess, axis=0), strict=True):
            plastic.append(self.flow(now, plastic[-1] + flowed, limit))
        return np.array(plastic)

    def allows(self, effective: np.ndarray) -> bool:
        """Whether a metal with the least yield stress can have these stresses."""
        return bool(np.all(np.linalg.norm(effective, axis=-1, keepdims=True) <= self.least))

    def cost(self, effective: np.ndarray, plastic: np.ndarray) -> float:
        """The most that the plastic flow of a trial can cost (P3a): the work that a stress at the
        upper yield stress could do on it, less what the stress of the trial does. Both change on
        straight lines within a step."""
        flowed, middle = np.diff(plastic, axis=0), (effective[1:] + effective[:-1]) / 2
        size = np.linalg.norm(flowed, axis=-1)
        work = np.where(size > 0, np.where(size > 0, self.most[:, 0], 0) * size, 0)
        return float(np.sum((work - np.sum(middle * flowed, axis=-1)) @ self.weight))

    def pulls(self, plastic: np.ndarray) -> np.ndarray:
        """How much the metal flows around each time: what `wall` starts from."""
        size = np.linalg.norm(np.diff(plastic, axis=0), axis=-1, keepdims=True) / 2
        nothing = np.zeros_like(size[:1])
        return np.concatenate([size, nothing]) + np.concatenate([nothing, size])

    def wall(self, effective: np.ndarray, pulls: np.ndarray) -> tuple[float, np.ndarray]:
        """What stands in for the yield limit while a trial is searched for, and its derivative in
        the stress: an augmented Lagrangian with the multipliers `pulls`. It is nothing at the
        limit, and pushes back by as much as the flow there pulls."""
        size = np.linalg.norm(effective, axis=-1, keepdims=True)
        push = np.maximum(pulls + WALL * (size - self.least), 0)
        value = np.sum(self.weight[:, None] * (push**2 - pulls**2)) / (2 * WALL)
        return float(value), push * effective / np.maximum(size, 1e-300)

    def stored(self, plastic: np.ndarray) -> float:
        """The energy that this plastic strain stores by hardening."""
        return float(np.sum(self.weight[:, None] * self.hardening * plastic**2)) / 2

    def backward(
        self, effect: np.ndarray, at: np.ndarray, effective: np.ndarray, flowed: np.ndarray
    ) -> np.ndarray:
        """What the plastic strain of the backward run gains over a step in which the metal has
        `flowed`, to the stress `effective`. `effect` is the stress of the backward run and `at` its
        plastic strain after the step.

        Where the metal has flowed the backward run may not push the stress through the yield
        surface, and turning the stress along the surface turns the flow. This is a linear problem
        with a symmetric matrix, solved by conjugate gradients. An error in it makes the trial less
        good, and the bound of that trial stays a bound."""
        size = np.linalg.norm(flowed, axis=1, keepdims=True)
        active = size > 0
        if not active.any():
            return np.zeros_like(flowed)
        normal = np.where(active, effective, 0)
        length = np.linalg.norm(normal, axis=1, keepdims=True)
        normal = normal / np.maximum(length, 1e-300)
        turning = np.where(active, length / np.maximum(size, 1e-300), 0)

        def across(field: np.ndarray) -> np.ndarray:
            return field - np.sum(field * normal, axis=1, keepdims=True) * normal

        def resist(change: np.ndarray) -> np.ndarray:
            pushed = turning * across(change) - self.effective(self.relax(change), change)
            return np.where(active, pushed, 0)

        def prepared(field: np.ndarray) -> np.ndarray:
            sideways = across(field)
            return self._step * (field - sideways) + sideways / (turning + 1 / self._step)

        def product(one: np.ndarray, other: np.ndarray) -> float:
            return float(np.sum(self.weight[:, None] * one * other))

        gained = np.zeros_like(flowed)
        left = np.where(active, self.effective(effect, at), 0)
        search = ready = prepared(left)
        first = last = product(left, ready)
        for _ in range(MOST_BACKWARD):
            if last <= 1e-8 * first:
                break
            pushed = resist(search)
            length_of_step = last / product(search, pushed)
            gained = gained + length_of_step * search
            left = left - length_of_step * pushed
            ready = prepared(left)
            last, before = product(left, ready), last
            search = ready + last / before * search
        return gained
