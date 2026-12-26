"""Creep histories of a structure, and the search for the worst allowed material."""

from __future__ import annotations

from collections.abc import Callable

import numpy as np
from scipy.integrate import solve_ivp

from .materials import Band, Rate
from .structure import Structure

Load = Callable[[float], np.ndarray]


def history(structure: Structure, load: Load, rate: Rate, times: np.ndarray) -> np.ndarray:
    """The creep strain at each of the `times` (first axis) and points, from zero at time 0."""
    coupling = structure.coupling

    def creep_rate(time: float, creep: np.ndarray) -> np.ndarray:
        return rate(structure.elastic_stress(load(time)) + coupling @ creep, time, creep)

    start = np.zeros(len(structure.weight))
    span = (0.0, float(times[-1]))
    solution = solve_ivp(
        creep_rate, span, start, method="LSODA", t_eval=times, rtol=1e-9, atol=1e-12, max_step=0.05
    )
    if not solution.success:
        raise RuntimeError(solution.message)
    return solution.y.T


def worst_material(
    structure: Structure, load: np.ndarray, band: Band, point: int, time: float, steps: int = 400
) -> float:
    """The creep strain at `point` in the worst material that a sweep of forward and adjoint runs
    finds, under a steady load. The adjoint is the effect of a little creep now on the creep strain
    at `point` at the end. The worst material creeps fast where that effect has the sign of the
    creep rate, and slowly elsewhere. The sweep starts from two materials and may stop at a local
    maximum, so the result is a material that exists, not a bound."""
    elastic, coupling = structure.elastic_stress(load), structure.coupling
    points, step = len(elastic), time / steps
    identity = np.eye(points)
    alone = np.where(np.arange(points) == point, band.factor, 1 / band.factor)
    worst = -np.inf
    for start in (np.full(points, band.factor), alone):
        multiplier = np.tile(start, (steps, 1))
        for _ in range(20):
            creep = _forward(multiplier, elastic, coupling, band, step)
            worst = max(worst, float(creep[-1, point]))
            middle = 0.5 * (creep[1:] + creep[:-1])
            stress = elastic + middle @ coupling.T
            effect = np.empty((steps, points))
            adjoint = identity[point]
            for k in range(steps - 1, -1, -1):
                rate = ((multiplier[k] * band.slope(stress[k]))[:, None] * coupling).T * step / 2
                earlier = np.linalg.solve(identity - rate, (identity + rate) @ adjoint)
                effect[k] = 0.5 * (adjoint + earlier)
                adjoint = earlier
            update = np.where(effect * stress > 0, band.factor, 1 / band.factor)
            if np.array_equal(update, multiplier):
                break
            multiplier = update
    return worst


def _forward(
    multiplier: np.ndarray, elastic: np.ndarray, coupling: np.ndarray, band: Band, step: float
) -> np.ndarray:
    """Creep strains after each step of the classical fourth-order Runge-Kutta method."""
    creep = np.zeros((len(multiplier) + 1, len(elastic)))
    for k, factor in enumerate(multiplier):

        def rate(strain: np.ndarray, factor: np.ndarray = factor) -> np.ndarray:
            return factor * band.mean(elastic + coupling @ strain)

        first = rate(creep[k])
        second = rate(creep[k] + step / 2 * first)
        third = rate(creep[k] + step / 2 * second)
        fourth = rate(creep[k] + step * third)
        creep[k + 1] = creep[k] + step / 6 * (first + 2 * second + 2 * third + fourth)
    return creep
