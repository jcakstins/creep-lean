"""A thin layer on a section in tension, without units.

The layer is so thin that the metal keeps the mean stress P. All strains are over the elastic strain
P / E of the metal, and time is counted by the creep strain that the same section without a layer
has then. The layer creeps `slower` times slower than the metal and has `stiffer` times its modulus.
Its stress y, over P, follows

    dy / dx = stiffer (1 - y**n / slower),   and its creep strain is   x - (y - y(0)) / stiffer."""

from __future__ import annotations

import numpy as np
from scipy.integrate import solve_ivp

from part7.carburised import BULK_MODULUS, EXPONENT, LAYER_MODULUS, LAYER_SLOWER

STIFFER = LAYER_MODULUS / BULK_MODULUS


def stress(
    crept: np.ndarray,
    start: float,
    *,
    slower: float = LAYER_SLOWER,
    stiffer: float = STIFFER,
    exponent: float = EXPONENT,
) -> np.ndarray:
    """The stress of the layer over the mean stress, when the section without a layer has these
    creep strains. `start` is its stress when it has formed: 1 if it formed under load, and
    `stiffer` if it was there before the load."""
    crept = np.atleast_1d(np.asarray(crept, dtype=float))
    done = solve_ivp(
        lambda _x, y: stiffer * (1 - y**exponent / slower),
        (0, crept[-1]),
        [start],
        t_eval=crept,
        method="Radau",
        rtol=1e-10,
        atol=1e-12,
    )
    return done.y[0]


def creep(crept: np.ndarray, start: float, **metal: float) -> np.ndarray:
    """The creep strain of the layer at these times."""
    gained = stress(crept, start, **metal) - start
    return np.asarray(crept) - gained / metal.get("stiffer", STIFFER)


def steady_stress(slower: float = LAYER_SLOWER, exponent: float = EXPONENT) -> float:
    """The stress at which the layer creeps as fast as the metal."""
    return slower ** (1 / exponent)
