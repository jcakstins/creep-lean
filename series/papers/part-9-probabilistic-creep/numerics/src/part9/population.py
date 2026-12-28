"""Casts drawn from a population, and the scatter of the damage that they give in a component."""

from __future__ import annotations

import numpy as np
from scipy.stats import norm

from .component import PointDamage


def deviation(values: np.ndarray, axis: int | None = None) -> np.ndarray:
    """The standard deviation of the logarithm in a population that these values make up."""
    return np.std(np.log(values), axis=axis)


def drawn(
    number: int,
    mean: np.ndarray,
    covariance: np.ndarray,
    fastest: float,
    rng: np.random.Generator,
) -> np.ndarray:
    """The life ratio and the ductility ratio of casts whose logarithms are normal. A cast that
    creeps more than `fastest` times as fast as the reference is drawn again, so that one analysis
    covers all of them."""
    found = np.empty((0, 2))
    while len(found) < number:
        more = np.exp(rng.multivariate_normal(mean, covariance, number))
        found = np.concatenate([found, more[more[:, 1] / more[:, 0] <= fastest]])
    return found[:number]


def scatter(point: PointDamage, time: float, casts: np.ndarray) -> dict[str, float]:
    """The deviations of the logarithm of the damage: of these casts, from the weights at the time
    alone, which is exact for a power of time (`power_variance`), of casts that have any of their
    lives with any of their ductilities, and the limit for any link (`damage_variance`)."""
    life, ductility = casts.T
    weight = float(point.weight_of_life(time))
    mixed = weight * np.log(life) + (1 - weight) * np.log(ductility)
    every = point.cast(time, life[:, None], ductility[None, :])
    both = deviation(life), deviation(ductility)
    return {
        "weight of life": weight,
        "deviation": float(deviation(point.cast(time, life, ductility))),
        "from the weights": float(np.std(mixed)),
        "without the link": float(deviation(every)),
        "limit": float(np.hypot(*both)),
    }


def least_scatter(casts: np.ndarray) -> dict[str, float]:
    """The weight of the life for which these casts have the least scatter of the damage, and that
    scatter, for a power of time (`power_variance`)."""
    logs = np.log(casts)
    (life, both), (_, ductility) = np.cov(logs.T, bias=True)
    weight = (ductility - both) / (life + ductility - 2 * both)
    mixed = logs @ np.array([weight, 1 - weight])
    return {"weight of life": float(weight), "deviation": float(np.std(mixed))}


def share_above(points: dict[str, tuple[PointDamage, float]], tested: int, casts: np.ndarray):
    """How often an untested cast has more damage in a component than the highest scatter factor of
    the tested casts allows (`untested_cast`). The casts are taken in groups of `tested + 1`, with
    the untested one last. Each point has the time at which its damage is asked for. The last share
    is that of any component."""
    groups = casts[: len(casts) // (tested + 1) * (tested + 1)].reshape(-1, tested + 1, 2)
    factor = np.max(1 / groups[:, :-1], axis=(1, 2))
    life, ductility = groups[:, -1].T
    above = {
        name: point.cast(time, life, ductility) > factor * point.at(time) * (1 + 1e-12)
        for name, (point, time) in points.items()
    }
    shares = {name: float(np.mean(each)) for name, each in above.items()}
    shares["any of them"] = float(np.mean(np.any(list(above.values()), axis=0)))
    shares["scatter factor itself"] = float(np.mean(np.max(1 / groups[:, -1], axis=1) > factor))
    return {"groups": len(groups), "allowed": 1 / (tested + 1), "shares": shares}


def share_beyond(low: float, high: float, middle: float, size: float) -> float:
    """The probability that a lognormal strength is at most `low` or at least `high`, for the mean
    `middle` and the standard deviation `size` of its logarithm."""
    below, above = (np.log(low) - middle) / size, (np.log(high) - middle) / size
    return float(norm.cdf(below) + norm.sf(above))


def failures(
    point: PointDamage, time: float, strength: np.ndarray, life: float, rate: float
) -> dict[str, float]:
    """The share of casts with one strength each that fail by a time, and the two limits of strength
    between which no cast fails (`failure_of_strength`), for the exponents of the life and the creep
    rate."""
    damage = float(point.at(time))
    low, high = damage ** (1 / life), damage ** (-1 / (rate - life))
    failed = point.cast(time, strength**life, strength ** (life - rate)) >= 1
    outside = (strength <= low) | (strength >= high)
    if np.any(failed & ~outside):
        raise AssertionError("a cast within the limits of strength fails")
    return {
        "damage of the reference": damage,
        "low": low,
        "high": high,
        "failed": float(np.mean(failed)),
    }


def share_that_fails(point: PointDamage, time: float, casts: np.ndarray) -> dict[str, float]:
    """The share of the casts that fail by a time, with three links between their speeds of creep
    and their ductilities: that of the casts, none, and the worst one (`failure_le`)."""
    life, ductility = casts.T
    strain = point.at(ductility / life * time)
    levels = np.concatenate([[-np.inf], strain, ductility])[:, None]
    risk = np.mean(strain > levels, axis=1) + np.mean(ductility <= levels, axis=1)
    return {
        "damage of the reference": float(point.at(time)),
        "own link": float(np.mean(ductility <= strain)),
        "no link": float(np.mean(ductility <= strain[:, None])),
        "worst link": float(min(1.0, risk.min())),
    }
