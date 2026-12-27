"""One steady state that bounds the damage for every course of the change
(`GrowingSolid.harm_le_of_steady` in `lean/Part8/GrowingMetal.lean`)."""

from __future__ import annotations

from typing import NamedTuple

import numpy as np
from scipy.optimize import minimize

from part7.carburised import EXPONENT, LAYER_DUCTILITY, LAYER_SLOWER, RATE, STRESS
from part7.materials import Band
from part7.one_run import Flow

from .layer import Course
from .wall import STRAIN, Strip


class Steady(NamedTuple):
    """The bound, and the steady stress over `STRESS` and the strain rates that give it."""

    bound: float
    stress: np.ndarray
    rate: np.ndarray


def every_course(strip: Strip, hours: float, where: np.ndarray) -> Steady:
    """The mean creep damage of these slices is no more than this after these `hours`, however the
    layer forms: the modulus of the metal in the layer rises in any way, its creep rate may at any
    time be that of the metal, that of the finished layer or anything between them, each with its
    scatter, and its ductility may be the least from the start. Only the metal at the time of the
    load is known, without a layer, and it does not yield."""
    metal = strip.section(Course(np.inf).state(strip.below, 0.0))
    begin = metal.loaded(np.array([strip.tension / STRESS] + [0.0] * (not strip.straight)))
    fast = np.full(len(strip.below), strip.scatter[0])
    slow = 1 / fast
    fast[strip.in_layer] = max(strip.scatter[0], strip.scatter[1] / LAYER_SLOWER)
    slow[strip.in_layer] = min(1 / strip.scatter[0], 1 / strip.scatter[1] / LAYER_SLOWER)
    flow = Flow(Band(EXPONENT, np.sqrt(fast / slow), np.sqrt(fast * slow)), np.eye(1), 1.0)
    weight, time = metal.weight, hours * RATE / STRAIN
    harm = where / (weight @ where) * STRAIN / LAYER_DUCTILITY
    points, own = len(weight), metal.modes / np.linalg.norm(metal.modes, axis=0)
    usual = float(flow.rate(begin, np.ones(points))[-1, 0])

    def unpack(z: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
        extra = float(np.exp(z[0]))
        return extra, metal.relax(z[1 : 1 + points, None]), usual * (own @ z[1 + points :])[:, None]

    def objective(z: np.ndarray) -> tuple[float, np.ndarray]:
        extra, more, rate = unpack(z)
        strain = metal.compliance(more)
        value, x, y = flow.gap(begin + more, rate, extra * harm)
        total = time * float(weight @ value) + float(weight @ (strain * more)[:, 0]) / 2
        by_stress = weight[:, None] * (time * (y - rate) + strain) / extra
        by_rate = weight * time * (x - begin - more)[:, 0] / extra
        harmed = time * float((weight * harm) @ flow.equivalent(y))
        slopes = (
            [harmed - total / extra],
            weight * metal.relax(by_stress / weight[:, None])[:, 0],
            usual * own.T @ by_rate,
        )
        return total / extra, np.concatenate(slopes)

    starts = [
        np.concatenate([[np.log(size)], np.zeros(points), np.linalg.norm(metal.modes, axis=0) * k])
        for size in (1.0, 10.0, 100.0)
        for k in (0.0, 1.0)
    ]
    options = {"maxfun": 4000, "maxiter": 4000, "maxcor": 30, "ftol": 1e-13, "gtol": 1e-10}
    found = min(
        (minimize(objective, z, jac=True, method="L-BFGS-B", options=options) for z in starts),
        key=lambda one: one.fun,
    )
    extra, more, rate = unpack(found.x)
    del extra
    return Steady(float(found.fun), begin + more, rate)
