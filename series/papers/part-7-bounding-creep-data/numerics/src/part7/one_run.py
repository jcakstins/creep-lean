"""One run that bounds a displacement for every material in a band (`lean/Part7/OneRun.lean`).

The trial history has a creep rate that is constant over each step, under a load that moves on a
straight line over each step, so its stress does too. The gap at the ends of the steps then bounds
the integral of the gap from above (J3), and nothing is lost to the time steps."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from scipy.optimize import minimize

from .materials import Band
from .structure import Structure


def gap(
    band: Band, stress: np.ndarray, rate: np.ndarray
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """The most that `(stress - x) * (y - rate)` can be for a stress `x` and a creep rate `y` that
    the band allows together, and the `x` and `y` that reach it.

    For a given `x` the product is linear in `y`, so only the two edges of the band matter. On an
    edge of rate `a |x|^(n-1) x` nothing beyond twice the larger of `|stress|` and
    `(|rate| / a)^(1/n)` does better than `x = 0`."""
    n = band.exponent
    share = np.linspace(-2, 2, 161)
    best, at_stress, at_rate = np.full(stress.shape, -np.inf), 0 * stress, 0 * stress
    for a in (band.factor, 1 / band.factor):
        scale = np.maximum(np.abs(stress), (np.abs(rate) / a) ** (1 / n))[..., None]

        def product(
            x: np.ndarray, a: float = a, s: np.ndarray = stress, r: np.ndarray = rate
        ) -> np.ndarray:
            return (s - x) * (a * band.mean(x) - r)

        grid = scale * share
        found = np.argmax(product(grid, a, stress[..., None], rate[..., None]), axis=-1)
        x = np.take_along_axis(grid, found[..., None], axis=-1)[..., 0]
        for _ in range(5):  # Newton's method for the stationary point next to the best grid point
            size = np.maximum(np.abs(x), 1e-300)
            first = a * n * stress * size ** (n - 1) + rate - a * (n + 1) * size ** (n - 1) * x
            second = a * n * ((n - 1) * stress * np.sign(x) - (n + 1) * size) * size ** (n - 2)
            step = np.divide(first, second, out=np.zeros_like(x), where=second < 0)
            x = np.where(product(x - step) > product(x), x - step, x)
        value = product(x)
        better = value > best
        best = np.where(better, value, best)
        at_stress = np.where(better, x, at_stress)
        at_rate = np.where(better, a * band.mean(x), at_rate)
    return best, at_stress, at_rate


@dataclass(frozen=True)
class OneRun:
    """The bound of J1 on the displacement `direction @ u` at the last of the `times`. `loads` has
    the load at each time, and is a straight line in between."""

    structure: Structure
    loads: np.ndarray
    direction: np.ndarray
    band: Band
    times: np.ndarray

    def displacement(self, creep: np.ndarray) -> float:
        """The displacement at the end of a history with the `creep` strain at the end."""
        modes, weight = self.structure.modes, self.structure.weight
        load = self.loads[-1] + (modes.T * weight) @ creep
        return float(self.direction @ np.linalg.solve((modes.T * weight) @ modes, load))

    def bound(self, extra: float, creep: np.ndarray) -> tuple[float, np.ndarray, float]:
        """The bound from the trial with the `creep` strain at each time and point, under the load
        plus `extra` times the direction, and its derivatives in `creep` and in `extra`."""
        weight, coupling = self.structure.weight, self.structure.coupling
        steps = np.diff(self.times)[:, None]
        unit = self.structure.elastic_stress(self.direction)
        elastic = np.array([self.structure.elastic_stress(load) for load in self.loads])
        stress = elastic + extra * unit + creep @ coupling.T
        rate = np.diff(creep, axis=0) / steps
        total, by_stress, by_rate = 0.0, np.zeros_like(creep), np.zeros_like(rate)
        for end in (slice(None, -1), slice(1, None)):
            value, x, y = gap(self.band, stress[end], rate)
            total += float(np.sum(steps / 2 * value * weight))
            by_stress[end] += steps / 2 * weight * (y - rate)
            by_rate += weight * (x - stress[end]) / 2
        by_creep = by_stress @ coupling
        by_creep[1:] += by_rate
        by_creep[:-1] -= by_rate
        by_creep /= extra
        by_creep[-1] += weight * unit
        by_extra = float(np.sum(by_stress * unit)) / extra - total / extra**2
        return self.displacement(creep[-1]) + total / extra, by_creep, by_extra

    def follow(self, extra: float) -> np.ndarray:
        """The creep strain of the material in the middle of the band under the load plus `extra`
        times the direction."""
        coupling, unit = self.structure.coupling, self.structure.elastic_stress(self.direction)
        elastic = np.array([self.structure.elastic_stress(load) for load in self.loads])
        elastic += extra * unit
        creep = np.zeros((len(self.times), len(unit)))
        with np.errstate(over="raise", invalid="raise"):  # steps too long for the stress
            for k, step in enumerate(np.diff(self.times)):
                now, middle, after = elastic[k], (elastic[k] + elastic[k + 1]) / 2, elastic[k + 1]
                first = self.band.mean(now + coupling @ creep[k])
                second = self.band.mean(middle + coupling @ (creep[k] + step / 2 * first))
                third = self.band.mean(middle + coupling @ (creep[k] + step / 2 * second))
                fourth = self.band.mean(after + coupling @ (creep[k] + step * third))
                creep[k + 1] = creep[k] + step / 6 * (first + 2 * second + 2 * third + fourth)
        return creep

    def best(self, extra: float, iterations: int = 300) -> float:
        """The bound after a search for a better trial, from the trial that follows the middle of
        the band under `extra`. For a fixed extra load the bound is convex in the trial. Every
        trial gives a bound, so a search that stops early is still safe."""
        weight, steps = self.structure.weight, np.diff(self.times)[:, None]
        base, start = self.follow(0.0), self.follow(extra)
        stress = np.array([self.structure.elastic_stress(load) for load in self.loads])
        slope = self.band.slope(stress + base @ self.structure.coupling.T)
        # steps of this size change the bound about equally at every point and time
        size = np.sqrt((slope[1:] + slope[:-1]) / 2 / (steps * weight)) + 1e-9

        def unpack(z: np.ndarray) -> tuple[float, np.ndarray]:
            moved = np.cumsum(steps * size * z[1:].reshape(size.shape), axis=0)
            return float(np.exp(z[0])), np.vstack([np.zeros(size.shape[1]), moved])

        def objective(z: np.ndarray) -> tuple[float, np.ndarray]:
            factor, moved = unpack(z)
            value, by_creep, by_extra = self.bound(factor, base + factor * moved)
            along = factor * (by_extra + float(np.sum(by_creep * moved)))
            later = np.cumsum(by_creep[:0:-1], axis=0)[::-1]
            return value, np.concatenate([[along], (factor * steps * size * later).ravel()])

        moved = np.diff((start - base) / extra, axis=0) / steps / size
        first = np.concatenate([[np.log(extra)], moved.ravel()])
        options = {"maxiter": iterations, "maxcor": 30, "ftol": 1e-10}
        found = minimize(objective, first, jac=True, method="L-BFGS-B", options=options)
        return float(found.fun)
