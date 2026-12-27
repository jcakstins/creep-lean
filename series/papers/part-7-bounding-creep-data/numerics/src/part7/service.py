"""Service in dwells: a plant starts up, runs, and shuts down again."""

from __future__ import annotations

import numpy as np


def service(
    dwells: int, hours: float, *, moving: float = 10.0, steps: tuple[int, int] = (12, 10)
) -> tuple[np.ndarray, np.ndarray]:
    """The times in hours, and the share of the loads and of the temperature differences at each.
    They come on in the time `moving`, stay for the `hours` of a dwell, and go off in the same time.
    After the last dwell they stay on. `steps` are those of a change and of a dwell, which are
    shorter at its start."""
    change = np.linspace(0, 1, steps[0] + 1)[1:]
    dwell = np.linspace(0, 1, steps[1] + 1)[1:] ** 3
    ends = np.concatenate(
        [moving * change, moving + hours * dwell, moving + hours + moving * change]
    )
    shares = np.concatenate([change, np.ones(steps[1]), 1 - change])
    times = np.concatenate([[0.0], *(k * ends[-1] + ends for k in range(dwells))])
    share = np.concatenate([[0.0], np.tile(shares, dwells)])
    return times[: -steps[0]], share[: -steps[0]]


def dwell_creep(
    stress: float,
    hours: np.ndarray,
    rate: float,
    *,
    exponent: float,
    modulus: float,
    follow_up: float,
) -> np.ndarray:
    """The creep strain of a bar that starts from this stress, at which it creeps with this rate per
    hour. The rest of the structure lets its stress fall by `modulus` / `follow_up` for each unit
    of creep strain: `follow_up` is 1 for a bar of fixed length and infinite under a dead load."""
    first = rate * np.asarray(hours, dtype=float)
    if np.isinf(follow_up):
        return first
    whole = follow_up * stress / modulus  # the creep strain that takes away all of the stress
    grown = 1 + (exponent - 1) * first / whole
    return whole * (1 - grown ** (-1 / (exponent - 1)))
