"""The numerical study of Part VIII. It writes results.json next to this file.

uv run python ../paper/study.py           # from numerics/: rewrite results.json
uv run python ../paper/study.py --check   # compare with the stored results

`tube.py` holds the study of the boiler tube, which takes much longer.
"""

from __future__ import annotations

import argparse
import json
from concurrent.futures import Executor, ProcessPoolExecutor
from pathlib import Path

import numpy as np

from part7.carburised import (
    BULK_DUCTILITY,
    BULK_MODULUS,
    LAYER,
    LAYER_DUCTILITY,
    OPEN,
    SCATTER,
    homogeneous_rate,
)
from part7.service import service
from part8 import held, thin
from part8.bars import Bars
from part8.layer import ALL, Course, hours_of
from part8.steady import every_course
from part8.wall import Strip

TARGET = Path(__file__).resolve().parent / "results.json"
LIFE = 250000.0  # hours
FORMED = 20000.0  # hours, as in tube.py
COURSES = (0.0, 2000.0, FORMED, 100000.0, LIFE)
TENSIONS = (80.0, 100.0, 120.0)  # MPa, below the yield stress of the metal
SUPPORTS = {"stays straight": True, "is free to bend": False}
CREPT = np.geomspace(0.01, 30, 61)  # creep strain without a layer, over the elastic strain
BANDS = (SCATTER, OPEN)
COARSE = (4, 12)  # slices for the searches
WALL = Strip(Course(0.0), 1.0).thickness  # mm
TEST = 200.0  # MPa, a tension above the yield stress of the metal
HARDENINGS = (2000.0, 5000.0, 20000.0)  # MPa, assumed


def thin_layer() -> dict:
    return {
        "creep without a layer": CREPT,
        "formed under load": thin.creep(CREPT, 1.0),
        "there before the load": thin.creep(CREPT, thin.STIFFER),
        "stress, formed under load": thin.stress(CREPT, 1.0),
        "stress, there before the load": thin.stress(CREPT, thin.STIFFER),
        "steady stress": thin.steady_stress(),
    }


def plain(tension: float) -> dict[str, float]:
    """The wall without a layer: its creep strain, and the damage with either ductility."""
    crept = homogeneous_rate(tension) * LIFE
    return {
        "creep strain": crept,
        "over the elastic strain": crept * BULK_MODULUS / tension,
        "damage": crept / BULK_DUCTILITY,
        "damage with the least ductility": crept / LAYER_DUCTILITY,
    }


def wall_row(tension: float, straight: bool, course: Course, *, total: bool = False) -> dict:
    strip, hours = Strip(course, tension, straight), hours_of(course, LIFE)
    question = strip.question(hours, strip.face())
    path = question.forward(total=total)
    unloaded = path.stress[-1] - question.bodies[-1].loaded(question.loads[-1])
    return {
        "damage": question.value(path),
        "creep strain of the face": strip.creep(path)[-1],
        "stress of the face": 200 * float(path.stress[-1, 0, 0]),
        "stress of the face without load": 200 * float(unloaded[0, 0]),
    }


def walls() -> list[dict]:
    """The wall under each tension, for each course and support."""
    return [
        {
            "tension": tension,
            "support": support,
            "plain": plain(tension),
            "courses": [
                {"formed": formed, **wall_row(tension, straight, Course(formed))}
                for formed in COURSES
            ],
            "total form": wall_row(tension, straight, Course(FORMED), total=True),
        }
        for tension in TENSIONS
        for support, straight in SUPPORTS.items()
    ]


def one_property_at_a_time() -> dict[str, dict]:
    """What each changed property does, for a layer that forms and one that is there before."""
    cases = {"nothing": frozenset(), **{name: frozenset({name}) for name in sorted(ALL)}}
    cases["all four"] = ALL
    return {
        name: {
            "formed under load": wall_row(120.0, True, Course(FORMED, changed=changed)),
            "there before the load": wall_row(120.0, True, Course(0.0, changed=changed)),
        }
        for name, changed in cases.items()
    }


def history(formed: float) -> dict:
    """The stress and the creep strain of the face and of the metal below through the life."""
    course = Course(formed)
    strip, hours = Strip(course, 120.0), hours_of(course, LIFE)
    path = strip.question(hours, strip.face()).forward()
    return {
        "hours": hours,
        "stress of the face": 200 * path.stress[:, 0, 0],
        "stress of the metal": 200 * path.stress[:, -1, 0],
        "creep strain of the face": strip.creep(path),
        "creep strain of the metal": strip.creep(path, -1),
    }


def with_dwells(formed: float, dwells: int) -> dict[str, float]:
    """The face of a wall whose load goes off and comes back between dwells."""
    course = Course(formed)
    strip = Strip(course, 120.0)
    hours, share = service(dwells, LIFE / dwells, steps=(6, 48 // dwells + 6))
    question = strip.question(hours, strip.face(), share)
    path = question.forward()
    off = [float(200 * path.stress[k, 0, 0]) for k in np.flatnonzero(share == 0)[1:]]
    return {"formed": formed, "dwells": dwells, "damage": question.value(path), "load off": off}


def bounded(tension: float, support: str, formed: float) -> dict:
    """The face for every creep rate in the bands, when the course is known."""
    course = Course(formed)
    strip = Strip(course, tension, SUPPORTS[support], slices=COARSE, scatter=BANDS)
    question = strip.question(hours_of(course, LIFE, 12, 10), strip.face())
    path = question.forward()
    found = question.search(path, question.recipe(path, question.backward(path)), 400)
    return {
        "tension": tension,
        "support": support,
        "formed": formed,
        "middle run": question.value(path),
        "worst material found": question.worst()[0],
        "bound": found.bound,
    }


def any_course(tension: float, support: str) -> dict:
    """The face for every creep rate in the bands and every course of the change."""
    strip = Strip(Course(FORMED), tension, SUPPORTS[support], slices=COARSE, scatter=BANDS)
    return {
        "tension": tension,
        "support": support,
        "plain and fast, least ductility": SCATTER
        * homogeneous_rate(tension)
        * LIFE
        / LAYER_DUCTILITY,
        "bound": every_course(strip, LIFE, strip.face()).bound,
    }


def bars_above_yield() -> list[dict[str, float]]:
    """Two test bars under 200 MPa, with a layer that was there before the load or forms at once
    after it, for some moduli of the hardening of the metal."""
    hours = np.concatenate([[0.0], np.geomspace(1e-3, LIFE, 300)])
    rows = []
    for hardening in HARDENINGS:
        bars = Bars(TEST, LAYER / WALL, hardening)
        before, under = (bars.run(hours, before=first) for first in (True, False))
        rows.append(
            {
                "tension": TEST,
                "hardening": hardening,
                "stress of the layer at the start": bars.start,
                "stress of the metal at the start": bars.metal(bars.start),
                "creeps more by, %": 100 * float(np.max(before.creep - under.creep)),
                "bound for a metal that only creeps, %": 100 * bars.elastic,
                "still to flow, %": 100 * bars.still_to_flow,
            }
        )
    return rows


def held_cube() -> dict[str, tuple[float, float]]:
    """The stress before and after the modulus grows with the strain held, by CalculiX."""
    return {
        "as it stands": held.stresses(forms_free_of_stress=False),
        "with the formation strain": held.stresses(forms_free_of_stress=True),
    }


def fineness() -> dict[str, float]:
    """The damage of the face with twice as many steps, and with twice as many slices."""
    course, found = Course(FORMED), {}
    for name, steps, slices in (
        ("usual", (24, 24), (10, 20)),
        ("steps", (48, 48), (10, 20)),
        ("slices", (24, 24), (20, 40)),
    ):
        strip = Strip(course, 120.0, slices=slices)
        question = strip.question(hours_of(course, LIFE, *steps), strip.face())
        found[name] = question.value(question.forward())
    return found


def study(pool: Executor) -> dict:
    searched = [
        pool.submit(bounded, tension, support, formed)
        for tension in (100.0, 120.0)
        for support in SUPPORTS
        for formed in (0.0, FORMED)
    ]
    return {
        "thin layer": thin_layer(),
        "layer": {"depth": LAYER, "share of the wall": LAYER / WALL},
        "walls": walls(),
        "one property at a time": one_property_at_a_time(),
        "histories": {name: history(f) for name, f in (("before", 0.0), ("under load", FORMED))},
        "dwells": [with_dwells(formed, n) for formed in (0.0, FORMED) for n in (1, 10)],
        "known course": [row.result() for row in searched],
        "bars above yield": bars_above_yield(),
        "any course": [any_course(t, s) for t in (100.0, 120.0) for s in SUPPORTS],
        "fineness": fineness(),
        "held cube": held_cube(),
    }


def same(stored: object, fresh: object, tolerance: float = 1e-5) -> bool:
    """Whether two results agree. A searched bound depends on where the search stops, so on the
    machine: it may differ by 1 %, as every value of it is a bound."""
    if isinstance(stored, dict) and isinstance(fresh, dict):
        return stored.keys() == fresh.keys() and all(
            same(stored[k], fresh[k], 1e-2 if k == "bound" else tolerance) for k in stored
        )
    if isinstance(stored, list) and isinstance(fresh, list):
        return len(stored) == len(fresh) and all(map(same, stored, fresh))
    if isinstance(stored, float) and isinstance(fresh, float):
        return bool(np.isclose(stored, fresh, rtol=tolerance, atol=1e-7))
    return stored == fresh


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="compare, do not write")
    # numpy numbers become plain ones, as they are after reading the file
    with ProcessPoolExecutor() as pool:
        results = json.loads(json.dumps(study(pool), default=lambda value: value.tolist()))
    if parser.parse_args().check:
        if not same(json.loads(TARGET.read_text(encoding="utf-8")), results):
            raise SystemExit("results.json does not match a fresh run")
        print("results.json matches a fresh run")
    else:
        TARGET.write_text(json.dumps(results, indent=1) + "\n", encoding="utf-8")
        print(f"wrote {TARGET}")


if __name__ == "__main__":
    main()
