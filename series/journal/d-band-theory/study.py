"""The numerical results of the article that no technical paper has. It writes study.json.

    cd series/journal
    uv run --locked python d-band-theory/study.py    # 16 minutes of processor time

The models, the runs, the gap and the search for a better trial solution are those of the package
of Part VII. New are the trial solution that is the reference solution itself, a scatter factor of
the square root of 11, the damage in the plate, the size of the region, and a wall that yields in
every heating cycle.
"""

from __future__ import annotations

import json
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize_scalar

from part7.materials import Band
from part7.one_run import OneRun, Run, Trial, on_section
from part7.service import service
from part7.solid import hoop_strain, plate_with_hole
from part7.structure import Structure, section
from part7.yielding import Metal

TARGET = Path(__file__).resolve().parent / "study.json"
EXPONENT = 5
MEASURED = 11**0.5  # a factor of 11 between the limits of the band, as in the tests cited
MOST = "creep strain of the most stressed face"
LEAST = "creep strain of the least stressed face"
DAMAGE = "damage of the least stressed fibre"
EDGE = "extension of the loaded edge"
HOLE = "mean hoop strain at the hole"
HOLE_DAMAGE = "mean damage at the hole"
REACH = 0.5  # of the region at the hole, in radii of the hole
FIBRES = 24
STEPS = (96, 10)  # in a change of temperature and in a dwell of the wall


def reference_trial(one: OneRun, reference: Run) -> Trial:
    """The best bound with the creep strain and the plastic strain of the reference solution, in
    which only the factor k is chosen. For a displacement the elastic solution of k times the unit
    load is added, and nothing else changes."""

    def trial(log: float) -> Trial:
        k = float(np.exp(log))
        plastic = reference.plastic if one.metal else None
        return one._trial(k, reference.creep, plastic)

    found = minimize_scalar(
        lambda log: trial(log).bound,
        bounds=(np.log(1e-4), np.log(1e2)),
        method="bounded",
        options={"xatol": 0.01},
    )
    return trial(found.x)


def upper_curve(one: OneRun) -> Run:
    """The fast solution: at each step and point the upper curve of the band, which is the highest
    rate in tension and the lowest in compression."""
    factor, multiplier = one.flow.band.factor, None
    for _ in range(20):
        run = one.run(factor if multiplier is None else multiplier)
        tension = (run.stress[1:] + run.stress[:-1])[..., 0] > 0
        following = np.where(tension, factor, 1 / factor)
        if multiplier is not None and np.array_equal(following, multiplier):
            return run
        multiplier = following
    raise RuntimeError("the signs of the stresses do not settle")


def compared(one: OneRun, evaluations: int) -> dict[str, float]:
    """The creep part of the quantity in the reference solution, in the solution with the highest
    creep rates and in the most adverse material found, and three bounds on it."""
    reference, adverse = one.run(1.0), one.worst()
    first, other = one.recipe(reference), one.recipe(adverse)
    start = (reference, first) if first.bound < other.bound else (adverse, other)
    values = {
        "reference": reference.value,
        "highest rates": one.run(one.flow.band.factor).value,
        "largest found": adverse.value,
        "bound, reference solution": reference_trial(one, reference).bound,
        "bound, with adjoint solution": first.bound,
        "bound, optimised": one.search(*start, evaluations).bound,
    }
    return {"elastic": one.elastic_value} | {
        name: value - one.elastic_value for name, value in values.items()
    }


def bent_section(points: int, factor: float, question: dict) -> OneRun:
    """The section of Part VII in tension with some bending, for any number of fibres."""
    depth = np.linspace(-1, 1, points)
    structure, times = section(depth, np.full(points, 1 / points)), np.linspace(0, 1, 101)
    load = (structure.modes.T * structure.weight) @ (1 + 0.2 * depth)
    loads = np.tile(load, (len(times), 1))
    return on_section(structure, loads, Band(EXPONENT, factor), times, **question)


def section_row(factor: float, what: str) -> dict:
    question = {
        MOST: {"direction": np.array([1.0, 1])},
        LEAST: {"direction": np.array([1.0, -1])},
        DAMAGE: {"harm": 6.0 * (np.arange(6) == 0)},
    }[what]
    one = bent_section(6, factor, question)
    assert one.run(factor).stress.min() > 0, "so the highest rates are the upper curve"
    return {"factor": factor, "quantity": what} | compared(one, 300)


def region_row(fibres: int) -> dict:
    """The mean damage of the least stressed fibres of a finer section, for a region of this many
    of them."""
    harm = FIBRES / fibres * (np.arange(FIBRES) < fibres)
    one = bent_section(FIBRES, 2.0, {"harm": harm})
    return {"share": fibres / FIBRES} | compared(one, 300)


def plate_row(factor: float, what: str) -> dict:
    """The plate of Part VII. The damage is the mean over the region of its hoop strain."""
    solid, unit = plate_with_hole(8, 5)
    x, y, _ = solid.points.T
    near = np.hypot(x - 1, y) < REACH
    question = {
        EDGE: {"direction": unit},
        HOLE: {"direction": hoop_strain(solid)},
        HOLE_DAMAGE: {"harm": solid.mean(near)},
    }[what]
    times = np.linspace(0, 1, 31) ** 1.5
    one = solid.one_run(0.6 * unit, Band(EXPONENT, factor), times, **question)
    share = float(solid.volume @ near / solid.volume.sum())
    return {"factor": factor, "quantity": what, "share": share} | compared(one, 60)


def heated_wall(
    factor: float, limits: tuple[float, float], thermal: float, steps: tuple[int, int] = STEPS
) -> OneRun:
    """The wall of Part VII's `heated_plate`: six slices that may stretch and not bend, heated three
    times. The yield stress lies within the `limits`, the thermal stress at the faces is `thermal`,
    and the reference rate at a stress of 1 times the length of a dwell is 0.4. The lowest yield
    stress, the modulus and so the yield strain are 1. The quantity is the accumulated creep strain
    of the cold face."""
    times, share = service(3, 1.0, moving=0.01, steps=steps)
    depth, slices = np.linspace(-1, 1, 6), np.full(6, 1 / 6)
    return on_section(
        Structure(slices, np.ones((6, 1))),
        np.zeros((len(times), 1)),
        Band(EXPONENT, factor, 0.4),
        times,
        harm=6.0 * (np.arange(6) == 0),
        metal=Metal(*limits),
        mismatch=thermal * np.outer(share, depth),
    )


def later_flow(run: Run, heating: int) -> float:
    """The largest plastic strain that a slice accumulates after the first heating."""
    return float(np.abs(np.diff(run.plastic[heating:, :, 0], axis=0)).sum(axis=0).max())


def wall_row(
    factor: float, spread: float, thermal: float = 2.5, steps: tuple[int, int] = STEPS
) -> dict:
    """The bound for a yield stress from 1 to `spread`, against materials with either of them."""
    one = heated_wall(factor, (1.0, spread), thermal, steps)
    known = [heated_wall(factor, (y, y), thermal, steps) for y in sorted({1.0, spread})]
    reference = one.run(1.0)
    adverse = max((each.worst(4) for each in known), key=lambda run: run.value)
    return {
        "factor": factor,
        "highest over lowest yield stress": spread,
        "thermal stress": thermal,
        "steps of a change": steps[0],
        "reference": reference.value,
        "highest rates": max(each.run(factor).value for each in known),
        "upper curve": max(upper_curve(each).value for each in known),
        "largest found": adverse.value,
        "bound, reference solution": reference_trial(one, reference).bound,
        "bound, optimised": one.search(reference, one.recipe(reference), 160).bound,
        "plastic strain of the reference solution after the first heating": later_flow(
            reference, steps[0]
        ),
        "plastic strain of the adverse material after the first heating": later_flow(
            adverse, steps[0]
        ),
    }


def falling_curve() -> dict[str, float]:
    """Two equal bars of modulus 1 under the mean stress 1. The first follows one curve, which falls
    above a stress of 1.4. The second creeps at 1/8 to 2 times its stress."""

    def rate(stress: float) -> float:
        return 0.1 * np.interp(stress, [-9, 0, 1, 1.4, 1.8, 9], [0, 0, 0.1, 1, 0.05, 0.05])

    def first_bar(second: float) -> float:
        def creep(_time: float, c: np.ndarray) -> list[float]:
            moved = (c[1] - c[0]) / 2
            return [rate(1 + moved), second * (1 - moved)]

        found = solve_ivp(creep, (0, 4), [0, 0], rtol=1e-9, atol=1e-11, max_step=0.01)
        return float(found.y[0, -1])

    return {"slow": first_bar(1 / 8), "between": first_bar(1 / 2), "fast": first_bar(2.0)}


def yielding_bar() -> dict[str, float]:
    """Three equal bars of modulus 1 that share one strain. The first yields at the stress 1. Under
    the mean stress 0.5 only the second may creep, for a time of 10 and at up to its stress. A mean
    stress of 0.9 follows for an instant, and then again 0.5 for a time of 2, in which the first
    creeps at the rate of its stress and the second at 50 times this rate."""

    def first_bar(second: float) -> float:
        creep, plastic, steps = np.zeros(3), 0.0, 4000

        def stress(mean: float) -> np.ndarray:
            nonlocal plastic
            inelastic = creep + np.array([plastic, 0, 0])
            found = mean + inelastic.mean() - inelastic
            if found[0] > 1:
                plastic += 1.5 * (found[0] - 1)
                return stress(mean)
            return found

        for _ in range(steps):
            creep = creep + 10 / steps * second * stress(0.5) * np.array([0, 1, 0])
        stress(0.9)
        for _ in range(steps):
            creep = creep + 2 / steps * stress(0.5) * np.array([1, 50, 0])
        return float(creep[0])

    return {"slow": first_bar(0.0), "fast": first_bar(1.0)}


def study(pool: ProcessPoolExecutor) -> dict:
    factors = (1.02, 1.1, 1.5, 2.0, MEASURED)
    walls = [(factor, 1.0) for factor in (1.02, 1.2, 1.5, 2.0)]
    walls += [(1.5, spread) for spread in (1.02, 1.05, 1.1, 1.25)]
    jobs: dict[str, list[tuple[Callable, tuple]]] = {
        "plate": [
            (plate_row, (factor, what))
            for factor in (1.2, 2.0, MEASURED)
            for what in (HOLE_DAMAGE, HOLE, EDGE)
        ],
        "region": [(region_row, (fibres,)) for fibres in (1, 2, 4, 8, 12, 24)],
        "section": [
            (section_row, (factor, what)) for factor in factors for what in (MOST, LEAST, DAMAGE)
        ],
        "wall": [(wall_row, case) for case in walls],
        "wall, one law": [(wall_row, (1.0, 1.0, 2.5, (steps, 10))) for steps in (24, 48, 96, 192)],
        "wall, lower thermal stress": [
            (wall_row, (factor, spread, 1.6)) for factor, spread in ((2.0, 1.0), (1.5, 1.05))
        ],
    }
    waiting = {
        name: [pool.submit(row, *case) for row, case in cases] for name, cases in jobs.items()
    }
    return {
        "two bars, curve that falls": falling_curve(),
        "three bars, one yields": yielding_bar(),
        **{name: [each.result() for each in rows] for name, rows in waiting.items()},
    }


def main() -> None:
    with ProcessPoolExecutor() as pool:
        found = study(pool)
    TARGET.write_text(json.dumps(found, indent=1) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
