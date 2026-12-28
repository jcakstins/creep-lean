"""The numerical study of Part IX. It writes results.json next to this file.

uv run python ../paper/study.py           # from numerics/: rewrite results.json
uv run python ../paper/study.py --check   # compare with the stored results
"""

from __future__ import annotations

import argparse
import json
import math
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy import stats

from part9 import steel
from part9.calculix_casts import damage_of_each, increments, without_step_error
from part9.cases import CASES, START, Case
from part9.component import PointDamage
from part9.population import (
    deviation,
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
"""The time in h at which failures are asked for."""
RELATIVE = (0.1, 1.0, 10.0)
"""The times at which the scatter is asked for, over the redistribution time."""
LEVELS = (0.7, 1.4)
"""The other loads for which the scatter is set against that at the load of the study."""
FASTEST = 100.0
"""How much faster than the reference metal a drawn cast may creep."""
PER_DECADE = 30
"""Time steps for each factor of ten in time."""
FINER_PLATE = 16, 10
"""Elements around the hole and across the plate, against 12 and 8 in the study."""
LATER = (TIME, 3000.0, 10000.0)
"""The times in h of the shares of the bars that fail."""
TESTED = 19
GROUPS = 20000
STRENGTHS = 100000
SHOWN = np.geomspace(1e-3, 10, 41)
"""The times of the curves that are drawn, over the redistribution time."""
IN_CALCULIX = "casts in calculix"
CALCULIX_MESH = 6, 4
"""Elements around the hole and across the plate in the model with a plate for each cast."""
CALCULIX_LEVELS = 1.0, LEVELS[1]
CALCULIX_SHOWN = SHOWN[::5]
"""The times at which CalculiX is set against the curves."""


def analysis(
    name: str, end: float, *mesh: int, per_decade: int = PER_DECADE, level: float = 1.0
) -> Case:
    steps = 1 + round(per_decade * np.log10(end / START))
    return CASES[name].case(steps, end, *mesh, level=level)


def slowing(name: str, case: Case) -> PointDamage:
    """The damage at the point, once it is seen that its mean rate never rises."""
    point = case.damage()
    if not point.mean_rate_falls:
        raise AssertionError(f"the mean damage rate rises at some time: {name}")
    return point


def last_time(casts: np.ndarray, unit: float) -> float:
    """The time in h up to which the analysis must go for the scatter of these casts."""
    return 1.01 * RELATIVE[-1] * unit * np.max(casts[:, 1] / casts[:, 0])


def component(name: str, casts: np.ndarray) -> tuple[PointDamage, dict]:
    """The analysis of the reference metal for a component."""
    made = CASES[name]
    reference, unit = made.reference_stress(), made.redistribution_time()
    case = analysis(name, max(TIME * FASTEST, last_time(casts, unit)))
    point, stress = slowing(name, case), case.stress() / reference
    shown = np.interp(np.log(SHOWN * unit), np.log(case.one.times[1:]), stress[1:])
    return point, {
        "load": made.load,
        "reference stress": float(reference),
        "redistribution time": float(unit),
        "damage": float(point.at(unit)),
        "first stress": float(stress[0]),
        "relative times": SHOWN.tolist(),
        "stress": shown.tolist(),
        "history": point.at(SHOWN * unit).tolist(),
        "weights": point.weight_of_life(SHOWN * unit).tolist(),
        "deviations": [float(deviation(point.cast(x * unit, *casts.T))) for x in SHOWN],
    }


def relative_scatter(name: str, point: PointDamage, casts: np.ndarray, level: float = 1.0) -> list:
    """The scatter at the times `RELATIVE` over the redistribution time."""
    unit = CASES[name].redistribution_time(level)
    return [{"relative time": x, **scatter(point, x * unit, casts)} for x in RELATIVE]


def at_level(name: str, level: float, casts: np.ndarray) -> dict:
    """The scatter in a component at another load, from an analysis of its own."""
    unit = CASES[name].redistribution_time(level)
    point = slowing(name, analysis(name, last_time(casts, unit), level=level))
    rows = relative_scatter(name, point, casts, level)
    return {
        "level": level,
        "redistribution time": float(unit),
        "weights": [row["weight of life"] for row in rows],
        "deviations": [row["deviation"] for row in rows],
    }


def in_calculix(casts: np.ndarray, level: float, parts: int) -> np.ndarray:
    """The damage at the hole of every cast at the times `CALCULIX_SHOWN`, by CalculiX."""
    plate = CASES["plate with a hole"]
    point = plate.case(1, START, *CALCULIX_MESH, level=level).point
    times = increments(CALCULIX_SHOWN, np.max(casts[:, 1] / casts[:, 0]))
    unit, stress = plate.redistribution_time(level), level * plate.load
    found = damage_of_each(casts, stress, point, times * unit, CALCULIX_MESH, parts)
    return found[:, np.searchsorted(times, CALCULIX_SHOWN) - 1]


def from_one_solution(casts: np.ndarray, level: float) -> np.ndarray:
    """The damage at the hole of every cast at the times `SHOWN`, on the mesh of `in_calculix`, from
    one analysis of the reference metal."""
    name = "plate with a hole"
    unit = CASES[name].redistribution_time(level)
    point = slowing(name, analysis(name, last_time(casts, unit), *CALCULIX_MESH, level=level))
    return np.array([point.cast(SHOWN * unit, *cast) for cast in casts])


def against_calculix(level: float, ours: np.ndarray, found: np.ndarray) -> dict:
    """The damage of every cast from one solution, and that from CalculiX for each cast."""
    ratio = ours[:, ::5] / found
    return {
        "level": level,
        "relative times": SHOWN.tolist(),
        "damage": ours.tolist(),
        "deviations": deviation(ours, axis=0).tolist(),
        "relative times in calculix": CALCULIX_SHOWN.tolist(),
        "damage in calculix": found.tolist(),
        "deviations in calculix": deviation(found, axis=0).tolist(),
        "largest difference": float(np.max(np.abs(ratio - 1))),
    }


def finer_steps(name: str) -> float:
    """The damage with twice as many time steps."""
    return float(analysis(name, TIME, per_decade=2 * PER_DECADE).damage().at(TIME))


def finer_mesh() -> float:
    """The damage in the plate with a finer mesh."""
    return float(analysis("plate with a hole", TIME, *FINER_PLATE).damage().at(TIME))


def of_each_bar(name: str, casts: np.ndarray) -> list[float]:
    """The damage from an analysis of its own for each cast."""
    case = analysis(name, TIME)
    return [float(case.damage(y / k).at(TIME) / k) for k, y in casts]


def analyses(bars: np.ndarray, casts: np.ndarray) -> tuple[dict[str, PointDamage], dict]:
    """All analyses, several at a time. The damage from one analysis is set against that with finer
    steps, with a finer mesh, and from an analysis of its own for every fourth bar, as if each were
    a cast. The scatter of the casts is also found at other loads, and CalculiX analyses the plate
    of every cast."""
    some = bars[::4]
    with ProcessPoolExecutor() as pool:
        first = {name: pool.submit(component, name, casts) for name in CASES}
        steps = {name: pool.submit(finer_steps, name) for name in CASES}
        mesh = pool.submit(finer_mesh)
        levels = {name: [pool.submit(at_level, name, v, casts) for v in LEVELS] for name in CASES}
        parts = np.array_split(some, 4)
        own = {name: [pool.submit(of_each_bar, name, part) for part in parts] for name in CASES}
        runs = [[pool.submit(in_calculix, casts, v, k) for k in (1, 2)] for v in CALCULIX_LEVELS]
        ours = [pool.submit(from_one_solution, casts, level) for level in CALCULIX_LEVELS]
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
            "other loads": {name: [job.result() for job in jobs] for name, jobs in levels.items()},
            IN_CALCULIX: [
                against_calculix(
                    v, one.result(), without_step_error(*(job.result() for job in jobs))
                )
                for v, one, jobs in zip(CALCULIX_LEVELS, ours, runs, strict=True)
            ],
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
    points, found = analyses(bars, casts)
    against = tests()
    return {
        "time": TIME,
        **found,
        "casts": described(casts),
        "bars": described(bars),
        "scatter of casts": {
            name: relative_scatter(name, point, casts) for name, point in points.items()
        },
        "links": {
            name: [{"time": time, **share_that_fails(point, time, bars)} for time in LATER]
            for name, point in points.items()
        },
        "drawn casts": drawn_casts(points, bars, against["one strength"]),
        "tests": against,
    }


def same(stored: object, fresh: object, where: str = "", tolerance: float = 1e-6) -> None:
    """The last digits depend on the processor, so numbers agree to a relative `tolerance`, or 1e-9
    near zero. CalculiX prints seven digits, and the damage goes with a high power of the stress."""
    if isinstance(stored, dict) and isinstance(fresh, dict) and stored.keys() == fresh.keys():
        for key, value in stored.items():
            allowed = 1e-5 if key == IN_CALCULIX else tolerance
            same(value, fresh[key], f"{where}/{key}", allowed)
    elif isinstance(stored, list) and isinstance(fresh, list) and len(stored) == len(fresh):
        for place, pair in enumerate(zip(stored, fresh, strict=True)):
            same(*pair, f"{where}/{place}", tolerance)
    elif isinstance(stored, float) and isinstance(fresh, float):
        if abs(stored - fresh) > 1e-9 + tolerance * abs(stored):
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
