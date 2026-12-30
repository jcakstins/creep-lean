"""The bounds from the trial solution that an assessor has first, an ordinary solution with creep
rates in the middle of the band, for the section, the plate, the wall and the pipe, and for the pipe
those of a smaller region and of the measured scatter. The technical paper gives only that of
CalculiX for the pipe. Then the materials of one cast whose creep law has another dependence on the
stress. It writes trials.json next to this file.

uv run --locked python e-band-application/trials.py walls    # seconds
uv run --locked python e-band-application/trials.py wide     # seconds
uv run --locked python e-band-application/trials.py regions  # an hour on two cores and 3 GB
uv run --locked python e-band-application/trials.py rates    # the same
uv run --locked python e-band-application/trials.py casts    # one cast at every point, an hour
uv run --locked python e-band-application/trials.py measured # the measured scatter, an hour
uv run --locked python e-band-application/trials.py checks   # stresses and strains, a minute

The code that solves and bounds is that of the technical paper.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar

from part7.carburised import LAYER_SLOWER, Wall
from part7.held_bar import CREEP_TESTS, relaxations, steel_band
from part7.materials import Band
from part7.one_run import Flow, OneRun, on_section
from part7.solid import hoop_strain, plate_with_hole
from part7.structure import section
from part7.tube_tests import HAYNES_HEAT_1, HAYNES_HEAT_2, HAYNES_SHEET
from part7.tubes import bore_stress

TARGET = Path(__file__).with_suffix(".json")
PAPER = Path(__file__).resolve().parents[2] / "papers/part-7-bounding-creep-data/paper"
DEPTH, SHARE = np.linspace(-1, 1, 6), np.full(6, 1 / 6)  # the section of the technical paper
WIDE = 11  # the scatter of the creep rate of Type 316H steel, Wang et al. (2016)
EXPONENTS = (0.0, 0.4, 0.6, 0.8, 1.2)
"""The exponents of other creep laws of one cast, over that of the reference. With the exponent 0
the creep rate remains constant between the upper and the lower curve of the band."""
CROSSINGS = (150, 180, 210, 240, 270, 300, 360)  # MPa, in the pipe
EVALUATIONS = 300  # as in the technical paper for the section and the wall
REGIONS = {
    "the layer": lambda wall: 1.0 * wall.in_layer,
    "the far face": lambda wall: 1.0 * (wall.depth > wall.thickness - 0.5),
}


def least_bound(one: OneRun, creep: np.ndarray) -> float:
    """The bound from the solution with this creep strain and the best factor k."""

    def bound(share: float) -> float:
        return one.bound(np.exp(share) * one.even_extra, creep)[0]

    return float(minimize_scalar(bound, bounds=(-9, 1), method="bounded").fun)


def the_section(factor: float) -> OneRun:
    """The damage of the least stressed fibre of the section of six fibres."""
    structure, times = section(DEPTH, SHARE), np.linspace(0, 1, 101)
    load = np.array([1.0, 0]) + (structure.modes.T * structure.weight) @ (0.2 * DEPTH)
    loads = np.tile(load, (len(times), 1))
    return on_section(structure, loads, Band(5, factor), times, harm=(DEPTH == -1) / SHARE)


def on_the_section(factor: float) -> dict:
    one = the_section(factor)
    middle = one.run(1.0)
    return {
        "factor": factor,
        "middle run": middle.value,
        "middle of the band": least_bound(one, middle.creep),
    }


def on_the_plate(factor: float) -> dict:
    """The total hoop strain at the hole of the plate of the technical paper."""
    solid, unit = plate_with_hole(8, 5)
    times = np.linspace(0, 1, 31) ** 1.5
    one = solid.one_run(0.6 * unit, Band(5, factor), times, direction=hoop_strain(solid))
    middle = one.run(1.0)
    return {
        "factor": factor,
        "middle run": middle.value,
        "middle of the band": least_bound(one, middle.creep),
    }


def on_the_wall(row: dict) -> dict:
    """The wall of a row of the technical paper. In the second trial solution the layer creeps as
    the bulk does in the middle of its band."""
    wall = Wall(row["tension"], straight=row["wall"] == "stays straight")
    region: Callable = REGIONS[row["damage of"]]
    one = wall.damage(region(wall), row["hours"] * np.linspace(0, 1, 41) ** 3)
    as_bulk = np.where(wall.in_layer, LAYER_SLOWER, 1.0)
    return {key: row[key] for key in ("tension", "hours", "wall", "damage of")} | {
        "middle of the band": least_bound(one, one.run(1.0).creep),
        "layer as the bulk": least_bound(one, one.run(as_bulk).creep),
    }


def walls() -> dict:
    stored = json.loads((PAPER / "results.json").read_text("utf-8"))["carburised wall"]
    rows = stored["rows"] + stored["at 200 MPa over time"]
    return {
        "section": [on_the_section(2.0)],
        "plate": [on_the_plate(2.0)],
        "wall": [on_the_wall(row) for row in rows],
    }


def all_solutions(one: OneRun, ordinary: np.ndarray) -> dict:
    """The solutions and the bounds, as the technical paper computes them for the wall, and the
    bound from the ordinary solution with these creep rates."""
    middle, bad = one.run(1.0), one.worst()
    start = min(((run, one.recipe(run)) for run in (middle, bad)), key=lambda pair: pair[1].bound)
    return {
        "middle run": middle.value,
        "fast run": one.run(one.flow.band.factor).value,
        "worst material found": bad.value,
        "ordinary bound": least_bound(one, one.run(ordinary).creep),
        "bound": one.search(*start, EVALUATIONS).bound,
    }


def wide() -> dict:
    """The section, and the wall that is free to bend after 30 000 hours at 200 MPa, for a creep
    rate of the bulk that scatters by a factor of 11 in all, as measured for the steel of the wall.
    The layer again reaches the highest rate of the bulk, and as far below its own middle."""
    factor = WIDE**0.5
    wall = Wall(200.0, straight=False, scatter=factor, layer_scatter=LAYER_SLOWER * factor)
    times = 30_000 * np.linspace(0, 1, 41) ** 3
    as_bulk = np.where(wall.in_layer, LAYER_SLOWER, 1.0)
    rows = [{"component": "section"} | all_solutions(the_section(factor), np.array(1.0))]
    for name, region in REGIONS.items():
        one = wall.damage(region(wall), times)
        rows.append({"component": f"wall, {name}"} | all_solutions(one, as_bulk))
    return {"wide": rows}


def on_the_pipe(factor: float) -> list[dict]:
    """The mean accumulated creep strain of the pipe, in percent, in the region of the paper at the
    corner and in one of half the size, and the largest value at an integration point there over
    this mean. The searches of the paper are made again for the smaller region only."""
    sys.path.insert(0, str(PAPER))
    import pipe

    model, law = pipe.pipe(), pipe.steel_law(factor)
    away, percent = np.linalg.norm(model.solid.points - pipe.CORNER, axis=1), model.strain_unit(law)
    rows = []
    for reach in (pipe.REACH, pipe.REACH / 2):
        harm = model.solid.mean(np.maximum(1 - (away / reach) ** 2, 0) ** 2)
        one = model.one_run(law, pipe.HOURS, harm=harm)
        middle = one.run(1.0)
        grown = np.sum(one.flow.equivalent(np.diff(middle.creep, axis=0)), axis=0)
        found = {
            "middle run": middle.value,
            "largest at a point": grown[away < reach].max(),
            "middle of the band": least_bound(one, middle.creep),
        }
        if reach < pipe.REACH:
            first = one.recipe(middle)
            found |= {
                "worst material found": one.worst(3).value,
                "bound without a search": first.bound,
                "bound": one.search(middle, first, pipe.EVALUATIONS).bound,
            }
        row = {key: float(100 * percent * value) for key, value in found.items()}
        rows.append({"factor": factor, "reach": reach, "points": int((away < reach).sum())} | row)
    return rows


def regions() -> dict:
    with ProcessPoolExecutor(2) as pool:
        return {"pipe": [row for rows in pool.map(on_the_pipe, (1.2, 2.0)) for row in rows]}


def with_other_rates(factor: float) -> list[dict]:
    """The bound on the creep strain at the corner, in percent, from ordinary solutions with other
    creep rates in the band. The last one is the solution with upper-bound creep data."""
    sys.path.insert(0, str(PAPER))
    import pipe

    one, unit = pipe.ask(factor, pipe.CREPT, pipe.pipe())
    return [
        {
            "factor": factor,
            "share of the band": share,
            "bound": float(unit * least_bound(one, one.run(factor**share).creep)),
        }
        for share in (-1.0, -0.5, 0.5, 1.0)
    ]


def rates() -> dict:
    with ProcessPoolExecutor(2) as pool:
        return {"rates": [row for rows in pool.map(with_other_rates, (1.2, 2.0)) for row in rows]}


@dataclass(frozen=True)
class OneCast(Flow):
    """One material at every point, whose creep rate follows a power law of another exponent within
    the band and the nearer curve of the band elsewhere. It has the reference rate at `crossing`."""

    exponent: float = 0.0
    crossing: float = 1.0

    def _speed(self, active: np.ndarray, multiplier: np.ndarray) -> np.ndarray:
        size = np.maximum(self.scale * np.linalg.norm(active, axis=-1), 1e-9)
        other = (size / self.crossing) ** (self.exponent - self.band.exponent)
        at_most = self.band.factor
        return super()._speed(active, multiplier * np.clip(other, 1 / at_most, at_most))


def of_one_cast(one: OneRun, exponent: float, crossing: float) -> float:
    """The quantity for the material whose exponent is this multiple of that of the reference."""
    band = one.flow.band
    flow = OneCast(band, one.flow.projector, one.flow.scale, exponent * band.exponent, crossing)
    ones = np.ones((len(one.steps), len(one.weight)))
    return one.value(*replace(one, flow=flow).forward(ones))


def casts_in_the_section() -> dict:
    """The largest damage of the least stressed fibre for each exponent, over the stress at which
    the law crosses that of the reference."""
    one, crossings = the_section(2.0), np.geomspace(0.5, 2.5, 161)
    found = {e: [of_one_cast(one, e, at) for at in crossings] for e in EXPONENTS}
    best = {e: int(np.argmax(values)) for e, values in found.items()}
    return {
        "middle run": one.run(1.0).value,
        "fast run": one.run(2.0).value,
        "rows": [
            {"exponent": e, "crossing": crossings[k], "value": found[e][k]} for e, k in best.items()
        ],
    }


def casts_in_the_pipe(factor: float) -> dict:
    """The creep strain at the corner of the pipe, in percent, for the same laws, which cross that
    of the reference at 150 to 360 MPa."""
    sys.path.insert(0, str(PAPER))
    import pipe

    (one, unit), stress = pipe.ask(factor, pipe.CREPT, pipe.pipe()), pipe.steel_law(factor).stress
    fast = one.value(*one.forward(np.full((len(one.steps), len(one.weight)), factor)))
    return {
        "factor": factor,
        "fast run": float(unit * fast),
        "rows": [
            {
                "exponent": e,
                "crossing": crossing,
                "value": float(unit * of_one_cast(one, e, crossing / stress)),
            }
            for e, crossing in product(EXPONENTS, CROSSINGS)
        ],
    }


def casts() -> dict:
    in_the_pipe = [casts_in_the_pipe(factor) for factor in (1.2, 2.0)]
    return {"casts": {"section": casts_in_the_section(), "pipe": in_the_pipe}}


def measured() -> dict:
    """The creep strain at the corner of the pipe, in percent, for the scatter that the creep tests
    of its steel have."""
    sys.path.insert(0, str(PAPER))
    import pipe

    factor = steel_band().factor
    one, unit = pipe.ask(factor, pipe.CREPT, pipe.pipe())
    middle = one.run(1.0)
    first = one.recipe(middle)
    values = {
        "middle run": middle.value,
        "fast run": one.run(factor).value,
        "worst material found": one.worst(3).value,
        "middle of the band": least_bound(one, middle.creep),
        "bound without a search": first.bound,
        "bound": one.search(middle, first, pipe.EVALUATIONS).bound,
    }
    return {
        "measured": {"factor": factor} | {key: float(unit * value) for key, value in values.items()}
    }


def stresses_in_the_pipe() -> dict:
    """The elastic equivalent stress in the region at the corner, in MPa, and the shares of the
    creep strain there that the reference collects below and above the stresses of the creep
    tests."""
    sys.path.insert(0, str(PAPER))
    import pipe

    one, _ = pipe.ask(2.0, pipe.CREPT, pipe.pipe())
    flow, unit, region = one.flow, pipe.steel_law(2.0).stress, one.weight * one.harm
    run = one.run(1.0)

    def equivalent(stress: np.ndarray) -> np.ndarray:
        return unit * flow.scale * np.linalg.norm(stress @ flow.projector, axis=-1)

    elastic, size = equivalent(one.elastic[-1]), equivalent((run.stress[1:] + run.stress[:-1]) / 2)
    grown = flow.equivalent(np.diff(run.creep, axis=0)) * region
    return {
        "elastic, mean": float(elastic @ region / region.sum()),
        "elastic, highest": float(elastic[region > 0].max()),
        "creep below the tests": float(grown[size < min(CREEP_TESTS)].sum() / grown.sum()),
        "creep above the tests": float(grown[size > max(CREEP_TESTS)].sum() / grown.sum()),
    }


def tubes_by_ranges() -> dict:
    """The tubes of Haynes 25, if a tube counts as tested where its temperature and its bore stress
    lie, each by itself, within those of the sheet, and their largest bore strain."""
    stored = json.loads((PAPER / "results.json").read_text("utf-8"))["published tests"]
    exponent = stored["Haynes 25, band from sheet"]["exponent"]
    sheet, count = HAYNES_SHEET, np.zeros(2, dtype=int)
    heats = (HAYNES_HEAT_1, HAYNES_HEAT_2)
    for tubes, row in zip(heats, stored["strain at failure"], strict=False):
        covered = np.ones(len(tubes.life), dtype=bool)
        for own, tested in (
            (tubes.temperature, sheet.temperature),
            (bore_stress(tubes, exponent), sheet.stress),
        ):
            covered &= (own >= tested.min()) & (own <= tested.max())
        ratio, slow = (
            np.array(row["each tube"][key])
            for key in ("measured over fast run", "slow run over fast run")
        )
        count += [covered.sum(), (covered & (ratio >= slow) & (ratio <= 1)).sum()]
    return {
        "within the ranges": int(count[0]),
        "of them in the limits": int(count[1]),
        "largest bore strain": float(max(tubes.bore_strain.max() for tubes in heats)),
    }


def relaxation_readings() -> dict:
    """The readings after a reload, and those at stresses outside the range of the creep tests."""
    runs = [run for bar in (270, 300) for run in relaxations(bar) if run.reload]
    stress = np.concatenate([run.stress[1:] for run in runs])
    return {
        "readings": len(stress),
        "below": int((stress < min(CREEP_TESTS)).sum()),
        "above": int((stress > max(CREEP_TESTS)).sum()),
    }


def checks() -> dict:
    return {
        "checks": {
            "pipe": stresses_in_the_pipe(),
            "tubes": tubes_by_ranges(),
            "relaxation": relaxation_readings(),
        }
    }


def main() -> None:
    tasks = (walls, wide, regions, rates, casts, measured, checks)
    fresh = {task.__name__: task for task in tasks}[sys.argv[1]]()
    stored = json.loads(TARGET.read_text("utf-8")) if TARGET.exists() else {}
    TARGET.write_text(json.dumps(stored | fresh, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
