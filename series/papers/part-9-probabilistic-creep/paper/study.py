"""The numerical study of Part IX. It writes results.json next to this file.

uv run python ../paper/study.py           # from numerics/: rewrite results.json
uv run python ../paper/study.py --check   # compare with the stored results
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import numpy as np

from part9 import steel
from part9.cases import CASES, Case
from part9.component import PointDamage
from part9.population import drawn, failures, scatter, share_above

TARGET = Path(__file__).resolve().parent / "results.json"
TIME = 1000.0
"""The time in h at which the damage is asked for."""
FASTEST = 100.0
"""How much faster than the reference metal a drawn cast may creep."""
STEPS = 240
TESTED = 19
GROUPS = 20000
STRENGTHS = 100000
SHOWN = np.geomspace(1, TIME * FASTEST, 41)


def components(steps: int = STEPS, end: float = TIME * FASTEST) -> dict[str, Case]:
    return {name: make(steps, end) for name, make in CASES.items()}


def of_components(cases: dict[str, Case], points: dict[str, PointDamage]) -> dict:
    """The analysis of the reference metal for each component."""
    found = {}
    for name, case in cases.items():
        point, stress = points[name], case.stress()
        if not point.mean_rate_falls:
            raise AssertionError(f"the mean damage rate rises at some time: {name}")
        found[name] = {
            "first stress": float(stress[0]),
            "last stress": float(stress[-1]),
            "damage": float(point.at(TIME)),
            "weight of life": float(point.weight_of_life(TIME)),
            "history": point.at(SHOWN).tolist(),
            "weights": point.weight_of_life(SHOWN).tolist(),
        }
    return found


def analysis_of_each_bar(points: dict[str, PointDamage], bars: np.ndarray) -> dict[str, float]:
    """The largest relative difference between the damage from one analysis and from an analysis of
    its own for each of the bars, as if each were a cast."""
    worst = {}
    for name, case in components(end=TIME).items():
        own = np.array([case.damage(y / k).at(TIME) / k for k, y in bars])
        worst[name] = float(np.max(np.abs(points[name].cast(TIME, *bars.T) / own - 1)))
    return worst


def finer(points: dict[str, PointDamage]) -> dict[str, float]:
    """The relative change of the damage with twice as many time steps."""
    again = {name: case.damage() for name, case in components(2 * STEPS).items()}
    return {
        name: float(point.at(TIME) / again[name].at(TIME) - 1) for name, point in points.items()
    }


def drawn_casts(points: dict[str, PointDamage], bars: np.ndarray, strength: dict) -> dict:
    """Casts drawn from lognormal populations with the means and deviations of the tests."""
    rng, logs = np.random.default_rng(9), np.log(bars)
    casts = drawn(GROUPS * (TESTED + 1), logs.mean(0), np.cov(logs.T), FASTEST, rng)
    middle, size = strength["mean strength"], strength["deviation of strength"]
    values = np.exp(rng.normal(middle, size, 2 * STRENGTHS))
    values = values[values**-steel.RATE_EXPONENT <= FASTEST][:STRENGTHS]
    if len(values) < STRENGTHS:
        raise AssertionError("too few casts were drawn")
    return {
        "untested cast": share_above({n: (p, TIME) for n, p in points.items()}, TESTED, casts),
        "failures": {
            name: failures(point, TIME, values, steel.LIFE_EXPONENT, steel.RATE_EXPONENT)
            for name, point in points.items()
        },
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
    cases = components()
    points = {name: case.damage() for name, case in cases.items()}
    bars = np.array([[bar.life_ratio, bar.ductility_ratio] for bar in steel.bars()])
    against = tests()
    return {
        "time": TIME,
        "components": of_components(cases, points),
        "finer steps": finer(points),
        "analysis of each bar": analysis_of_each_bar(points, bars[::4]),
        "bars": {
            "number": len(bars),
            "deviation of life": float(np.std(np.log(bars[:, 0]))),
            "deviation of ductility": float(np.std(np.log(bars[:, 1]))),
            "correlation": float(np.corrcoef(np.log(bars).T)[0, 1]),
        },
        "scatter": {name: scatter(point, TIME, bars) for name, point in points.items()},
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
