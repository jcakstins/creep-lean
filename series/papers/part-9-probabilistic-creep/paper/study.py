"""The numerical study of Part IX. It writes results.json next to this file.

uv run python ../paper/study.py           # from numerics/: rewrite results.json
uv run python ../paper/study.py --check   # compare with the stored results
"""

from __future__ import annotations

import argparse
import json
import math
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy import stats

from part9 import steel
from part9.cases import CASES, START, Case, plate
from part9.component import PointDamage
from part9.population import (
    drawn,
    failures,
    least_scatter,
    scatter,
    share_above,
    share_beyond,
    share_that_fails,
)

TARGET = Path(__file__).resolve().parent / "results.json"
TIME = 1000.0
"""The time in h at which the damage is asked for."""
FASTEST = 100.0
"""How much faster than the reference metal a drawn cast may creep."""
PER_DECADE = 30
"""Time steps for each factor of ten in time."""
FINER_PLATE = 16, 10
"""Elements around the hole and across the plate, against 12 and 8 in the study."""
LATER = (TIME, 3000.0, 10000.0)
"""The times in h of the shares of the bars that fail, and of the scatter as time goes on."""
TESTED = 19
GROUPS = 20000
STRENGTHS = 100000
SHOWN = np.geomspace(1, TIME * FASTEST, 41)


def analysis(make: Callable[..., Case], end: float, per_decade: int = PER_DECADE, *mesh) -> Case:
    return make(1 + round(per_decade * np.log10(end / START)), end, *mesh)


def component(name: str) -> tuple[PointDamage, dict]:
    """The analysis of the reference metal for a component."""
    case = analysis(CASES[name], TIME * FASTEST)
    point, stress = case.damage(), case.stress()
    if not point.mean_rate_falls:
        raise AssertionError(f"the mean damage rate rises at some time: {name}")
    return point, {
        "first stress": float(stress[0]),
        "last stress": float(stress[-1]),
        "damage": float(point.at(TIME)),
        "weight of life": float(point.weight_of_life(TIME)),
        "hours": SHOWN.tolist(),
        "history": point.at(SHOWN).tolist(),
        "weights": point.weight_of_life(SHOWN).tolist(),
    }


def finer_steps(name: str) -> float:
    """The damage with twice as many time steps."""
    return float(analysis(CASES[name], TIME, 2 * PER_DECADE).damage().at(TIME))


def finer_mesh() -> float:
    """The damage in the plate with a finer mesh."""
    return float(analysis(plate, TIME, PER_DECADE, *FINER_PLATE).damage().at(TIME))


def of_each_bar(name: str, casts: np.ndarray) -> list[float]:
    """The damage from an analysis of its own for each cast."""
    case = analysis(CASES[name], TIME)
    return [float(case.damage(y / k).at(TIME) / k) for k, y in casts]


def analyses(bars: np.ndarray) -> tuple[dict[str, PointDamage], dict]:
    """All analyses, several at a time. The damage from one analysis is set against that with finer
    steps, with a finer mesh, and from an analysis of its own for every fourth bar, as if each were
    a cast."""
    some = bars[::4]
    with ProcessPoolExecutor() as pool:
        first = {name: pool.submit(component, name) for name in CASES}
        steps = {name: pool.submit(finer_steps, name) for name in CASES}
        mesh = pool.submit(finer_mesh)
        parts = np.array_split(some, 4)
        own = {name: [pool.submit(of_each_bar, name, part) for part in parts] for name in CASES}
        points = {name: job.result()[0] for name, job in first.items()}
        at = {name: float(point.at(TIME)) for name, point in points.items()}
        each = {name: np.concatenate([job.result() for job in jobs]) for name, jobs in own.items()}
        return points, {
            "components": {name: job.result()[1] for name, job in first.items()},
            "finer steps": {name: at[name] / job.result() - 1 for name, job in steps.items()},
            "finer mesh": at["plate with a hole"] / mesh.result() - 1,
            "analysis of each bar": {
                name: float(np.max(np.abs(points[name].cast(TIME, *some.T) / damage - 1)))
                for name, damage in each.items()
            },
        }


def drawn_casts(points: dict[str, PointDamage], bars: np.ndarray, strength: dict) -> dict:
    """Casts drawn from lognormal populations with the means and deviations of the tests."""
    rng, logs = np.random.default_rng(9), np.log(bars)
    casts = drawn(GROUPS * (TESTED + 1), logs.mean(0), np.cov(logs.T, bias=True), FASTEST, rng)
    middle, size = strength["mean strength"], strength["deviation of strength"]
    values = np.exp(rng.normal(middle, size, 2 * STRENGTHS))
    values = values[values**-steel.RATE_EXPONENT <= FASTEST][:STRENGTHS]
    if len(values) < STRENGTHS:
        raise AssertionError("too few casts were drawn")
    found = {
        name: failures(point, TIME, values, steel.LIFE_EXPONENT, steel.RATE_EXPONENT)
        for name, point in points.items()
    }
    for row in found.values():
        row["bound"] = share_beyond(row["low"], row["high"], middle, size)
    weakest = FASTEST ** (-1 / steel.RATE_EXPONENT)
    return {
        "untested cast": share_above({n: (p, TIME) for n, p in points.items()}, TESTED, casts),
        "failures": found,
        "excluded as too fast": share_beyond(weakest, math.inf, middle, size),
    }


def described(casts: np.ndarray) -> dict:
    """The scatter of the ratios, how the speed of creep goes with the ductility, and the scatter
    factors."""
    life, ductility = np.log(casts).T
    speed = ductility - life
    return {
        "number": len(casts),
        "deviation of life": float(np.std(life)),
        "deviation of ductility": float(np.std(ductility)),
        "correlation": float(np.corrcoef(life, ductility)[0, 1]),
        "correlation of speed and ductility": float(np.corrcoef(speed, ductility)[0, 1]),
        "rank correlation of speed and ductility": float(stats.spearmanr(speed, ductility)[0]),
        "highest scatter factor": float(np.max(1 / casts)),
        "least scatter": least_scatter(casts),
    }


def tests() -> dict:
    """The comparison with tests, in the order of `comparison-plan.md`."""
    conditions = ("received", "reannealed")
    names = ("life", "ductility", "rate")
    return {
        "repeats": {name: steel.repeats(name).__dict__ for name in names},
        "one strength": steel.one_strength(),
        "two stresses": {name: steel.two_stresses(name) for name in ("life", "ductility")},
        "untested cast": {condition: steel.untested_cast(condition) for condition in conditions},
        "tubes": steel.tubes(),
        "holds": steel.holds(),
        "long tests": steel.long_tests(),
    }


def study() -> dict:
    life, rate = steel.cast_factors()
    casts = np.column_stack([life, life * rate])
    bars = np.array([[bar.life_ratio, bar.ductility_ratio] for bar in steel.bars()])
    points, found = analyses(bars)
    against = tests()
    return {
        "time": TIME,
        **found,
        "casts": described(casts),
        "bars": described(bars),
        "scatter of casts": {name: scatter(point, TIME, casts) for name, point in points.items()},
        "later scatter of casts": {
            name: [{"time": time, **scatter(point, time, casts)} for time in LATER]
            for name, point in points.items()
        },
        "scatter of bars": {name: scatter(point, TIME, bars) for name, point in points.items()},
        "links": {
            name: [{"time": time, **share_that_fails(point, time, bars)} for time in LATER]
            for name, point in points.items()
        },
        "drawn casts": drawn_casts(points, bars, against["one strength"]),
        "tests": against,
    }


def same(stored: object, fresh: object, where: str = "") -> None:
    """The last digits depend on the processor, so numbers agree to a relative 1e-6, or 1e-9 near
    zero."""
    if isinstance(stored, dict) and isinstance(fresh, dict) and stored.keys() == fresh.keys():
        for key, value in stored.items():
            same(value, fresh[key], f"{where}/{key}")
    elif isinstance(stored, list) and isinstance(fresh, list) and len(stored) == len(fresh):
        for place, pair in enumerate(zip(stored, fresh, strict=True)):
            same(*pair, f"{where}/{place}")
    elif isinstance(stored, float) and isinstance(fresh, float):
        if abs(stored - fresh) > 1e-9 + 1e-6 * abs(stored):
            raise SystemExit(f"results.json has {stored} at {where}, a fresh run {fresh}")
    elif stored != fresh:
        raise SystemExit(f"results.json differs from a fresh run at {where}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="compare, do not write")
    results = json.loads(json.dumps(study()))
    if parser.parse_args().check:
        same(json.loads(TARGET.read_text(encoding="utf-8")), results)
        print("results.json matches a fresh run")
    else:
        TARGET.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        print(f"wrote {TARGET}")


if __name__ == "__main__":
    main()
