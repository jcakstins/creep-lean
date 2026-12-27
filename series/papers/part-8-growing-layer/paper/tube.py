"""The boiler tube with a branch of Part VII, whose layer forms while the tube is in service. It
writes tube.json next to this file.

uv run python ../paper/tube.py courses      # from numerics/: how long the layer takes to form
uv run python ../paper/tube.py properties   # one changed property at a time
uv run python ../paper/tube.py pressures    # a pressure at which the metal yields more
uv run python ../paper/tube.py steps        # twice as many time steps
uv run python ../paper/tube.py bounds       # for every creep rate in the bands

Each takes minutes on three cores and up to 9 GB, so `study.py --check` does not repeat them.
"""

from __future__ import annotations

import json
import sys
from concurrent.futures import Executor, ProcessPoolExecutor
from pathlib import Path

import numpy as np

from part7.carburised import OPEN, SCATTER, STRESS
from part7.regions import FLANK, FLANK_REACH, mean_over
from part8.growing import Path as Run
from part8.layer import ALL, Course, hours_of
from part8.tube import Tube, model

TARGET = Path(__file__).resolve().parent / "tube.json"
LIFE = 250000.0  # hours
LOADING = 10.0  # hours, in which the pressure comes on
FORMED = 20000.0  # hours, the slower of the two courses in the thesis, Section 5.3.1
COURSES = (0.0, 2000.0, FORMED, 100000.0)
PRESSURE = 1.3  # over the usual one
STEPS = (8, 8, 12)  # while the pressure comes on, while the layer forms, and after that
WORKERS = 3  # each may need 3 GB


def times(course: Course, steps: tuple[int, int, int] = STEPS) -> tuple[np.ndarray, np.ndarray]:
    """The ends of the time steps in hours, and the share of the pressure at each."""
    loading, growing, after = steps
    later = LOADING + hours_of(course, LIFE - LOADING, growing, after)
    hours = np.concatenate([np.linspace(0, LOADING, loading + 1), later[1:]])
    return hours, np.minimum(hours / LOADING, 1)


def course(formed: float, changed: frozenset[str] = ALL) -> Course:
    return Course(formed, changed=changed, begins=LOADING if formed else 0.0)


def hoop_stress(tube: Tube, stress: np.ndarray) -> float:
    """The mean hoop stress of the layer at the flank, in MPa."""
    x, y, _ = tube.finished.points.T
    along = np.stack([y * y, x * x, 0 * x, 0 * x, 0 * x, -np.sqrt(2) * x * y], 1)
    along /= (x * x + y * y)[:, None]
    share = tube.finished.volume * mean_over(model(), FLANK, FLANK_REACH, layer=True)
    return float(STRESS * share @ np.sum(along * stress, axis=1))


def row(
    formed: float,
    changed: frozenset[str] = ALL,
    *,
    pressure: float = 1.0,
    total: bool = False,
    steps: tuple[int, int, int] = STEPS,
) -> dict:
    """The run with the usual creep rates."""
    tube = Tube(course(formed, changed))
    hours, share = times(tube.course, steps)
    question = tube.question(hours, pressure * share)
    path: Run = question.forward(total=total)
    each = np.sum(question.weight * question.harm * question.grown(path), axis=1)
    where = question.weight * mean_over(model(), FLANK, FLANK_REACH, layer=True)
    unloaded = path.stress[-1] - question.bodies[-1].loaded(question.loads[-1])
    return {
        "damage": question.value(path),
        "hours": hours,
        "stress": tube.stress_at_flank(path),
        "damage by then": np.concatenate([[0.0], np.cumsum(each)]),
        "creep strain, %": 100 * tube.strain * float(np.sum(question.grown(path) @ where)),
        "hoop stress at the end": hoop_stress(tube, path.stress[-1]),
        "hoop stress after the pressure is off": hoop_stress(tube, unloaded),
        "largest plastic strain, %": 100
        * tube.strain
        * float(np.max(np.linalg.norm(path.plastic.sum(axis=0), axis=1)) * np.sqrt(2 / 3)),
    }


def courses(pool: Executor) -> list[dict]:
    rows = [pool.submit(row, formed) for formed in COURSES]
    return [{"formed": f, **found.result()} for f, found in zip(COURSES, rows, strict=True)]


def properties(pool: Executor) -> dict[str, dict]:
    cases = {"nothing": frozenset(), **{name: frozenset({name}) for name in sorted(ALL)}}
    rows = {name: pool.submit(row, FORMED, changed) for name, changed in cases.items()}
    rows["all four, total form"] = pool.submit(row, FORMED, total=True)
    return {name: found.result() for name, found in rows.items()}


def pressures(pool: Executor) -> list[dict]:
    rows = [pool.submit(row, formed, pressure=PRESSURE) for formed in (0.0, FORMED)]
    return [{"formed": f, **r.result()} for f, r in zip((0.0, FORMED), rows, strict=True)]


def steps(pool: Executor) -> dict:
    return pool.submit(row, FORMED, steps=tuple(2 * n for n in STEPS)).result()


def bounded(formed: float) -> dict[str, float]:
    """The damage for every creep rate in the bands: a bad one, and the bound that one run gives."""
    tube = Tube(course(formed), scatter=(SCATTER, OPEN))
    question = tube.question(*times(tube.course))
    path = question.forward()
    trial = question.recipe(path, question.backward(path))
    worst, _ = question.worst(3)
    return {
        "formed": formed,
        "middle run": question.value(path),
        "worst material found": worst,
        "bound": trial.bound,
    }


def bounds(pool: Executor) -> list[dict]:
    return list(pool.map(bounded, (0.0, FORMED)))


PARTS = {
    "courses": courses,
    "properties": properties,
    "pressures": pressures,
    "steps": steps,
    "bounds": bounds,
}


def main() -> None:
    name = sys.argv[1]
    with ProcessPoolExecutor(WORKERS) as pool:
        fresh = json.loads(json.dumps(PARTS[name](pool), default=np.ndarray.tolist))
    stored = json.loads(TARGET.read_text(encoding="utf-8")) if TARGET.exists() else {}
    TARGET.write_text(json.dumps({**stored, name: fresh}, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {name} in {TARGET}")


if __name__ == "__main__":
    main()
