"""The numerical study of Part VII. It writes results.json next to this file.

uv run python ../paper/study.py           # from numerics/: rewrite results.json
uv run python ../paper/study.py --check   # compare with the stored results
"""

from __future__ import annotations

import argparse
import itertools
import json
from concurrent.futures import Executor, ProcessPoolExecutor
from dataclasses import asdict, replace
from functools import partial
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

from part7.carburised import (
    BULK_DUCTILITY,
    BULK_MODULUS,
    EXPONENT,
    LAYER,
    LAYER_DUCTILITY,
    OPEN,
    SCATTER,
    STRESS,
    Wall,
    homogeneous_rate,
    layer_from_bulk_strain,
)
from part7.carburised_bars import published_bars
from part7.held_bar import (
    MODULUS,
    Relaxation,
    fit_parts,
    histories,
    limits,
    relaxations,
    relaxed,
    steel_band,
    steel_delayed,
)
from part7.materials import Band
from part7.one_run import OneRun, on_section
from part7.runs import history, worst_material
from part7.service import dwell_creep, service
from part7.solid import hoop_strain, plate_with_hole
from part7.structure import Structure, bars, fixed_axis_beam, section, tube
from part7.tube_tests import (
    HAYNES_HEAT_1,
    HAYNES_HEAT_2,
    HAYNES_SHEET,
    N155_THICK,
    N155_THIN,
    Tubes,
)
from part7.tubes import CreepBand, among, bore_strain, bore_stress, fit_band, fit_band_to_tubes
from part7.yielding import Metal

TARGET = Path(__file__).resolve().parent / "results.json"
RADIUS = np.linspace(1.05, 1.95, 10)
STRUCTURES = {
    "bars": bars(np.array([0.05, 0.15, 0.3, 0.5])),
    "fixed-axis beam": fixed_axis_beam(np.linspace(0, 1, 9), np.full(9, 1 / 9)),
    "tube": tube(RADIUS, np.full(10, 0.1)),
}
DEPTH = np.linspace(-1, 1, 6)
SHARE = np.full(6, 1 / 6)
PLATE = plate_with_hole(8, 5)


def nominal(structure: Structure) -> np.ndarray:
    """The load that a unit stress at every point balances."""
    return (structure.modes.T * structure.weight) @ np.ones(len(structure.weight))


def two_runs() -> list[dict]:
    """Materials without a law against the two runs, and what the runs say about stress."""
    rng, rows = np.random.default_rng(2026), []
    times = np.linspace(0, 8, 41)
    band = Band(5, 2)
    for name, structure in STRUCTURES.items():
        unit = nominal(structure)
        for loading, factor in (("steady", lambda _t: 1.0), ("reversing", lambda t: np.cos(2 * t))):

            def load(time: float, unit=unit, factor=factor) -> np.ndarray:
                return unit * factor(time)

            slow = history(structure, load, band.slow, times)
            fast = history(structure, load, band.fast, times)
            runs = np.array(
                [
                    history(structure, load, band.hidden(len(structure.weight), rng), times)
                    for _ in range(20)
                ]
            )
            inside = np.all((runs >= slow - 1e-7) & (runs <= fast + 1e-7), axis=(1, 2))
            assert inside.all(), "a material left the two runs: B1 or the code is wrong"
            # the stress that the two runs guarantee at the end, against the stresses that occur
            elastic, taken = structure.elastic_stress(load(times[-1])), structure.redistribution
            low = elastic + taken @ slow[-1] - fast[-1]
            high = elastic + taken @ fast[-1] - slow[-1]
            stress = elastic + runs[:, -1] @ structure.coupling.T
            rows.append(
                {
                    "structure": name,
                    "load": loading,
                    "materials": len(runs),
                    "inside": int(inside.sum()),
                    "strain slow, last point": slow[-1, -1],
                    "strain fast, last point": fast[-1, -1],
                    "strain found, last point": [runs[:, -1, -1].min(), runs[:, -1, -1].max()],
                    "stress guaranteed, last point": [low[-1], high[-1]],
                    "stress found, last point": [stress[:, -1].min(), stress[:, -1].max()],
                }
            )
    return rows


def sections() -> dict:
    """Random sections that can stretch and bend: how many pass the test for two runs."""
    rng = np.random.default_rng(1)
    three = [
        section(rng.uniform(-1, 1, k), 10 ** rng.uniform(-3, 0, k)).two_runs_suffice()
        for k in rng.integers(3, 9, 2000)
    ]
    assert not any(three), "a section with three depths passed: E1 or the code is wrong"
    return {"sections with three or more depths": len(three), "that two runs bound": sum(three)}


def three_fibres() -> list[dict]:
    """Three equal fibres in tension, free to bend, the last `k` times as fast as the others. The
    steady state has the stresses 1 + x, 1 - 2x, 1 + x with (1 + k)(1 + x)^n = 2 (1 - 2x)^n."""
    three, rows = section(np.array([-1.0, 0, 1]), np.ones(3)), []
    for exponent, k in itertools.product((1, 5, 10), (0.5, 0.25, 0.0)):
        root = (2 / (1 + k)) ** (1 / exponent)
        steady = (1 + (root - 1) / (1 + 2 * root)) ** exponent
        rate = Band(exponent, 2).scaled(np.array([1, 1, k]))
        creep = history(three, lambda _t: np.array([3.0, 0]), rate, np.array([0.0, 40.0, 50.0]))
        measured = (creep[2, 0] - creep[1, 0]) / 10
        assert abs(measured / steady - 1) < 1e-4
        rows.append({"exponent": exponent, "k": k, "creep rate over that of the fast run": steady})
    return rows


def worst() -> list[dict]:
    """A section in tension with some bending: the fast run against the worst materials found."""
    structure, load, rows = section(DEPTH, SHARE), np.array([1.0, 0.1]), []
    for factor, time in itertools.product((1.2, 1.5, 2.0), (0.3, 1.0)):
        band, ends = Band(5, factor), np.array([0.0, time])
        fast = history(structure, lambda _t: load, band.fast, ends)[-1]
        mixtures = np.array(
            [
                history(structure, lambda _t: load, band.scaled(np.array(m)), ends)[-1]
                for m in itertools.product((factor, 1 / factor), repeat=len(DEPTH))
            ]
        ).max(axis=0)
        for point, where in ((0, "least stressed fibre"), (5, "most stressed fibre")):
            search = worst_material(structure, load, band, point, time, steps=200)
            assert search >= mixtures[point] * (1 - 1e-3)
            rows.append(
                {
                    "factor": factor,
                    "time": time,
                    "point": where,
                    "fast run": fast[point],
                    "worst of all 64 mixtures": mixtures[point],
                    "worst found by the adjoint": search,
                }
            )
    return rows


def one_run_row(one: OneRun, factor: float, what: str, evaluations: int) -> dict:
    """The bound from one trial run against the middle and the fast run and the worst material that
    forward and backward runs find. A search may start from the middle run or from the worst."""
    middle, bad = one.run(1.0), one.worst()
    recipe, other = one.recipe(middle), one.recipe(bad)
    start = (middle, recipe) if recipe.bound < other.bound else (bad, other)
    return {
        "factor": factor,
        "quantity": what,
        "middle run": middle.value,
        "fast run": one.run(factor).value,
        "worst material found": bad.value,
        "bound without a search": recipe.bound,
        "bound": one.search(*start, evaluations).bound,
    }


def section_row(factor: float, what: str) -> dict:
    structure, times = section(DEPTH, SHARE), np.linspace(0, 1, 101)
    load = np.array([1.0, 0]) + (structure.modes.T * structure.weight) @ (0.2 * DEPTH)
    question = {
        "strain of the most stressed face": {"direction": np.array([1.0, 1])},
        "strain of the least stressed face": {"direction": np.array([1.0, -1])},
        "damage of the least stressed fibre": {"harm": (DEPTH == -1) / SHARE},
    }[what]
    one = on_section(structure, np.tile(load, (len(times), 1)), Band(5, factor), times, **question)
    return one_run_row(one, factor, what, 300)


def plate_row(factor: float, what: str) -> dict:
    solid, unit = PLATE
    question = {
        "stretch of the loaded edge": {"direction": unit},
        "hoop strain at the hole": {"direction": hoop_strain(solid)},
    }[what]
    one = solid.one_run(0.6 * unit, Band(5, factor), np.linspace(0, 1, 31) ** 1.5, **question)
    return one_run_row(one, factor, what, 60)


def one_run(pool: Executor) -> dict:
    whats = (
        "strain of the most stressed face",
        "strain of the least stressed face",
        "damage of the least stressed fibre",
    )
    faces = itertools.product((1.02, 1.1, 1.5, 2.0), whats)
    places = itertools.product(
        (1.2, 2.0), ("stretch of the loaded edge", "hoop strain at the hole")
    )
    on_faces, in_plate = (
        [pool.submit(row, *case) for case in cases]
        for row, cases in ((section_row, faces), (plate_row, places))
    )
    return {
        "section of six fibres": [row.result() for row in on_faces],
        f"plate with a hole, {len(PLATE[0].cells)} tetrahedra": [row.result() for row in in_plate],
    }


def wall_row(tension: float, hours: float, support: str, where: str) -> dict:
    """The mean creep damage of a part of the carburised wall: what usual estimates give, the worst
    material that exists, and the bound."""
    wall = Wall(tension, straight=support == "stays straight")
    one = wall.damage(WALL_PARTS[where](wall), hours * np.linspace(0, 1, 41) ** 3)
    layer, factor = wall.in_layer, wall.band().factor
    measured = np.where(layer, 1.0, wall.scatter)
    bad = one.worst()
    even = (
        np.where(layer, factor**share, wall.scatter**other)
        for share, other in itertools.product(np.linspace(-1, 1, 9), (-1, 0, 1))
    )
    first = [one.recipe(run) for run in (bad, one.run(1.0))]
    ductility = wall.ductility[WALL_PARTS[where](wall) > 0].min()
    return {
        "tension": tension,
        "hours": hours,
        "wall": support,
        "damage of": where,
        "no layer, fast metal": hours * wall.scatter * homogeneous_rate(tension) / ductility,
        "measured rates": one.run(1.0).value,
        "measured layer, fast metal": one.run(measured).value,
        "all fast": one.run(factor).value,
        "slow layer, fast metal": one.run(np.where(layer, 1 / factor, factor)).value,
        "worst with one layer rate and one metal rate": max(one.run(m).value for m in even),
        "worst material found": bad.value,
        "bound without a search": min(trial.bound for trial in first),
        "bound": one.search(bad, first[0], 300).bound,
    }


WALL_PARTS = {
    "the layer": lambda wall: 1.0 * wall.in_layer,
    "the far face": lambda wall: 1.0 * (wall.depth > wall.thickness - 0.5),
}


def worst_wall() -> dict:
    """Where the worst material found creeps fast, at the end, for each part of the wall that
    bends."""
    rows = {}
    for where, part in WALL_PARTS.items():
        wall = Wall(200.0, straight=False)
        one = wall.damage(part(wall), 30000 * np.linspace(0, 1, 41) ** 3)
        rows[where] = one.raises(one.worst()).mean(axis=0).tolist()
    return {"depth": wall.depth.tolist(), "share of the time that it creeps fast": rows}


def better_data(where: str, scatter: float, layer_scatter: float) -> dict:
    """The bound for the wall that bends at 200 MPa, if tests had narrowed the band."""
    wall = Wall(200.0, straight=False, scatter=scatter, layer_scatter=layer_scatter)
    one = wall.damage(WALL_PARTS[where](wall), 30000 * np.linspace(0, 1, 41) ** 3)
    bad = one.worst()
    return {
        "damage of": where,
        "scatter of the metal": scatter,
        "scatter of the layer": layer_scatter,
        "worst material found": bad.value,
        "bound": one.search(bad, one.recipe(bad), 300).bound,
    }


def slow_layers() -> dict[str, float]:
    """The damage of the far face of the wall that bends, over fast metal, for the slowest layer in
    the band and for one that does not creep, after 30 000 h at 200 MPa."""
    wall = Wall(200.0, straight=False)
    slowest = wall.layer_slower * wall.layer_scatter
    fast_metal = np.where(wall.in_layer, 1.0, wall.scatter)
    times = 30000 * np.linspace(0, 1, 41) ** 3

    def far_face(slower: float) -> float:
        layered = replace(wall, layer_slower=slower)
        return layered.damage(WALL_PARTS["the far face"](layered), times).run(fast_metal).value

    return {"slowest of the band": far_face(slowest), "no creep": far_face(1e9)}


LAYERS = {
    "all": {},
    "modulus only": {"layer_slower": 1.0},
    "creep rate only": {"layer_modulus": BULK_MODULUS},
}
"""The layers of `by_area_share`: with all the changes of carburisation or with one of them."""


def crept(share: float, support: str, hours: float, layer: str = "all") -> tuple[float, float]:
    """The creep strain of the last sixth of the metal and that of the layer after a time at 200 MPa
    with the usual rates, over the creep strain of a wall without a layer. The layer has this share
    of the area."""
    wall = Wall(
        200.0,
        straight=support == "stays straight",
        thickness=LAYER / share,
        slices=(4, 60),
        **LAYERS[layer],
    )
    times = hours * np.linspace(0, 1, 41) ** 3
    alone = hours * homogeneous_rate(200.0)
    parts = wall.depth > 5 / 6 * wall.thickness, wall.in_layer
    questions = [wall.damage(1.0 * part, times) for part in parts]
    creep = questions[0].forward(np.ones((len(times) - 1, len(wall.depth)))).creep
    ductility = (BULK_DUCTILITY, LAYER_DUCTILITY)
    far, layer = (q.value(creep) * d / alone for q, d in zip(questions, ductility, strict=True))
    return far, layer


def by_area_share() -> dict:
    """At which share of the wall a layer matters."""
    shares = (0.0025, 0.005, 0.01, 0.02, 0.035, 0.05, 1 / 12, 0.12, 1 / 6, 0.25, 0.4)
    rows = [
        {
            "share": share,
            "wall": support,
            "hours": hours,
            "layer": layer,
            **dict(
                zip(("metal", "in the layer"), crept(share, support, hours, layer), strict=True)
            ),
        }
        for support, hours, layer, share in itertools.product(
            ("stays straight", "is free to bend"), (1e3, 3e4, 3e5), LAYERS, shares
        )
    ]
    ductilities = LAYER_DUCTILITY / BULK_DUCTILITY
    return {
        "rows": rows,
        "share at which the damage of the metal changes by 10 %": {
            support: brentq(lambda x, s=support: abs(crept(x, s, 3e4)[0] - 1) - 0.1, 0.005, 0.1)
            for support in ("stays straight", "is free to bend")
        },
        "share above which the layer has less damage than metal alone": {
            support: brentq(lambda x, s=support: crept(x, s, 3e4)[1] - ductilities, 0.01, 0.6)
            for support in ("stays straight", "is free to bend")
        },
    }


def thin_layer() -> list[dict]:
    """The damage of a layer of 0.25 % of a straight wall: by the solution of the wall, from the
    total strain of the bulk without a layer, and from its creep strain. The bulk creeps at the
    highest rate of the band, and the layer at that rate or at its measured one."""
    rows, share = [], 0.0025
    for (tension, hours), fast in itertools.product(((100.0, 2.5e5), (160.0, 1e5)), (True, False)):
        wall = Wall(tension, straight=True, thickness=LAYER / share, slices=(1, 1))
        one = wall.damage(1.0 * wall.in_layer, hours * np.linspace(0, 1, 401) ** 3)
        slower = 1.0 if fast else wall.layer_scatter
        layer = wall.scatter if fast else 1 / wall.layer_slower
        over_usual = np.where(wall.in_layer, wall.layer_scatter / slower, wall.scatter)
        alone = layer_from_bulk_strain(tension, hours, wall.scatter, layer)
        rows.append(
            {
                "tension": tension,
                "hours": hours,
                "share": share,
                "layer": "as fast as the bulk" if fast else "measured rate",
                "wall": one.run(over_usual).value,
                "from the total strain": alone / LAYER_DUCTILITY,
                "from the creep strain": hours
                * wall.scatter
                * homogeneous_rate(tension)
                / LAYER_DUCTILITY,
            }
        )
    return rows


def carburised_wall(pool: Executor) -> dict:
    loads = ((160.0, 1e5), (200.0, 3e4), (240.0, 1e4))
    cases = [
        (*load, support, where)
        for load, support, where in itertools.product(
            loads, ("stays straight", "is free to bend"), WALL_PARTS
        )
    ]
    history = [
        (200.0, hours, "is free to bend", where)
        for where, hours in itertools.product(WALL_PARTS, (1e3, 3e3, 1e4, 2e4, 4e4, 5e4))
    ]
    rows, later = ([pool.submit(wall_row, *case) for case in some] for some in (cases, history))
    bands = ((SCATTER, OPEN), (SCATTER, 2.0), (1.2, OPEN), (1.2, 2.0))
    narrowed = [
        pool.submit(better_data, where, *band)
        for where, band in itertools.product(WALL_PARTS, bands)
    ]
    return {
        "rows": [row.result() for row in rows],
        "at 200 MPa over time": [row.result() for row in later],
        "better data at 200 MPa": [row.result() for row in narrowed],
        "worst": worst_wall(),
        "by area share": by_area_share(),
        "a thin layer after the bulk": thin_layer(),
        "slow layers over fast metal, far face": slow_layers(),
    }


DWELL = 10000.0
"""Hours between two shut-downs of the boilers, as the thesis gives them."""


def one_dwell() -> dict:
    """The creep strain of one dwell of a bar of the metal, held by structures of several stiffness,
    for the slowest and the fastest metal in the band."""

    def strain(stress: float, hours: np.ndarray, follow_up: float, speed: float) -> np.ndarray:
        rate = speed * homogeneous_rate(stress)
        law = {"exponent": EXPONENT, "modulus": BULK_MODULUS}
        return dwell_creep(stress, hours, rate, follow_up=follow_up, **law)

    hours, stresses = DWELL * np.linspace(0, 1, 61) ** 2, np.linspace(100, 300, 41)
    follow_ups = {"dead load": np.inf, "Z = 3": 3.0, "Z = 1": 1.0}
    ends = {
        name: [np.array([strain(s, DWELL, z, f) for s in stresses]) for f in (1 / SCATTER, SCATTER)]
        for name, z in follow_ups.items()
    }
    return {
        "hours": hours,
        "creep strain at 200 MPa, %": {
            name: [100 * strain(200.0, hours, z, speed) for speed in (1 / SCATTER, 1, SCATTER)]
            for name, z in follow_ups.items()
        },
        "stress at the start": stresses,
        "fast over slow": {name: fast / slow for name, (slow, fast) in ends.items()},
    }


def heated_row(thermal: float, dwells: int, where: str) -> dict:
    """The mean creep damage in a part of the carburised wall that is pulled and heated from one
    side, in one long dwell or in several, over the same time."""
    wall = Wall(100.0, straight=True)
    hours, share = service(dwells, 250000 / dwells, steps=(12, 30 if dwells == 1 else 10))
    one = wall.damage(WALL_PARTS[where](wall), hours, share=share, thermal=thermal, yields=True)
    middle, fast = one.run(1.0), one.run(one.flow.band.factor)
    start = one.elastic + one.relax(middle.creep + middle.plastic)
    stress = STRESS * start[..., 0] * np.sqrt(wall.stiffness) @ (wall.share * wall.in_layer)
    on = np.flatnonzero((share[1:] == 1) & (share[:-1] < 1)) + 1
    later = middle.plastic[np.flatnonzero(share == 1)[29 if dwells == 1 else 9] + 1 :, :, 0]
    flowed = 100 * STRESS / BULK_MODULUS / np.sqrt(wall.stiffness) * np.abs(np.diff(later, axis=0))
    return {
        "thermal stress": thermal,
        "dwells": dwells,
        "damage of": where,
        "middle run": middle.value,
        "all fast": fast.value,
        "all slow": one.run(1 / one.flow.band.factor).value,
        "worst material found": one.worst(4).value,
        "bound": one.search(middle, one.recipe(middle), 64).bound,
        "stress of the layer at the start of the first and the last dwell": [
            stress[on[0]] / (wall.share @ wall.in_layer),
            stress[on[-1]] / (wall.share @ wall.in_layer),
        ],
        "plastic strain after the first dwell, %": float(flowed.sum(axis=0).max(initial=0)),
    }


def heated_plate(factor: float, spread: float) -> dict:
    """The harm at the cold face of a wall of one metal that may stretch and not bend, after three
    dwells with an elastic thermal stress of 1.6 times the least yield stress. The metal yields at
    this stress or at one up to `spread` times higher."""
    times, share = service(3, 1.0, moving=0.01, steps=(24, 10))
    question = {
        "times": times,
        "mismatch": 1.6 * np.outer(share, DEPTH),
        "harm": (DEPTH == -1) / SHARE,
        "band": Band(5, factor, 0.4),
    }
    wall, nothing = Structure(SHARE, np.ones((6, 1))), np.zeros((len(times), 1))
    one, *known = (
        on_section(wall, nothing, metal=Metal(*limits), **question)
        for limits in ((1.0, spread), (1.0, 1.0), (spread, spread))
    )
    middle = one.run(1.0)
    return {
        "factor": factor,
        "yield stress, highest over least": spread,
        "middle run": middle.value,
        "worst material found": max(each.worst(4).value for each in known),
        "bound": one.search(middle, one.recipe(middle), 160).bound,
    }


def real_loads(pool: Executor) -> dict:
    """Loads that come and go, thermal stress, and what holds a hot spot."""
    walls = itertools.product((-100.0, -50.0, 0.0, 50.0, 100.0), (1, 25), WALL_PARTS)
    plates = [(factor, 1.0) for factor in (1.02, 1.2, 1.5, 2.0)]
    plates += [(1.5, spread) for spread in (1.02, 1.05, 1.1, 1.25)]
    walls, plates = (
        [pool.submit(row, *case) for case in cases]
        for row, cases in ((heated_row, walls), (heated_plate, plates))
    )
    return {
        "one dwell": one_dwell(),
        "heated carburised wall": [row.result() for row in walls],
        "heated plate that yields": [row.result() for row in plates],
    }


SHOWN = ("relaxation 270 R3", "relaxation 270 R7", "relaxation 300 R3", "relaxation 300 R8")
"""The relaxation runs that the figure of the paper shows: early and late ones of both bars."""


def relaxation_tests() -> dict:
    """The measured stress of two bars of steel, held at a fixed length 15 times, against the limits
    that creep tests of other bars give (L1 to L4)."""
    band, rows = steel_band(), []
    runs = relaxations(270) + relaxations(300)
    delayed = {
        "no delayed strain": None,
        "mean delayed strain": steel_delayed(np.nanmean),
        "largest delayed strain": steel_delayed(np.nanmax),
    }

    def outside(run: Relaxation, low: np.ndarray, high: np.ndarray) -> np.ndarray:
        return np.maximum(np.maximum(low - run.stress, run.stress - high), 0)[1:]

    for run in runs:
        row = {
            "run": run.name,
            "creep strain before, %": run.crept,
            "first stress": run.stress[0],
            "last stress": run.stress[-1],
            "hours": run.time[-1],
            "readings": len(run.time) - 1,
        }
        for name, strain in delayed.items():
            low, middle, high = limits(run, band, strain)
            away = outside(run, low, high)
            row[name] = {
                "readings inside": int((away < 0.01).sum()),
                "largest miss": away.max(),
                "last limits": [low[-1], high[-1]],
                "mean error of the middle": np.abs(middle - run.stress)[1:].mean(),
            }
        rows.append(row)
    # The bars have a past. A steel with the mean delayed strain goes through it, and then creeps on
    # the edges of the band.
    parts, growing, beyond = fit_parts(delayed["mean delayed strain"]), 0, np.zeros(2)
    for same_bar in (relaxations(270), relaxations(300)):
        states = histories(same_bar, parts)
        pairs = itertools.pairwise(same_bar)
        for (before, run), (reload, begun) in zip(pairs, states[1:], strict=True):
            reach = run.crept + 100 * run.stress[0] / MODULUS
            lacks = parts.gain * before.stress[-1] - reload
            growing += bool(np.any(lacks > 0.1 * 100 / MODULUS))  # by more than 0.1 MPa
            low, _, high = limits(run, band, delayed["largest delayed strain"])
            fast = relaxed(run, partial(band.fast, reach=reach), parts, begun)
            slow = relaxed(run, partial(band.slow, start=run.crept), parts, begun)
            beyond = np.maximum(beyond, [np.max(low - fast), np.max(slow - high)])
    # would the comparison notice a wrong band?
    reloaded = [run for run in runs if run.reload]
    strain, checks = delayed["largest delayed strain"], {}
    for name, other, past in (
        ("band of the creep tests", band, True),
        ("the same with the factor 2", replace(band, factor=2.0), True),
        ("creep before the run left out", band, False),
    ):
        misses = []
        for run in reloaded:
            low, _, high = limits(run if past else run._replace(crept=0.0), other, strain)
            misses.append(outside(run, low, high))
        checks[name] = {
            "readings inside": int(sum((m < 0.01).sum() for m in misses)),
            "readings": int(sum(len(m) for m in misses)),
            "largest miss": max(m.max() for m in misses),
        }
    return {
        "factor of the band": band.factor,
        "runs": rows,
        "reloaded runs": checks,
        "a steel with the past of the bars": {
            "runs with a part still growing at the reload": growing,
            "furthest beyond the limits, fast and slow edge": beyond,
        },
        "shown": [
            {
                "run": run.name,
                "creep strain before, %": run.crept,
                "hours held before": run.hold,
                "hours": run.time[1:],
                "stress": run.stress[1:],
                "limits": [edge[1:] for edge in limits(run, band, strain)[::2]],
                "lower limit without delayed strain": limits(run, band).low[1:],
            }
            for run in runs
            if run.name in SHOWN
        ],
    }


def band_as_dict(band: CreepBand) -> dict:
    return {"exponent": band.exponent, "times the fit": [band.low, band.high]}


def against_tests(
    name: str, tubes: Tubes, band: CreepBand, temperature: np.ndarray, stress: np.ndarray
) -> dict:
    """The bore strain that each tube had at failure against its slow run and its fast run. `among`
    are the tubes whose temperature and bore stress lie among the tests that gave the band."""
    at_bore = bore_stress(tubes, band.exponent)
    count = range(len(tubes.life))
    slow = np.array([bore_strain(tubes, i, band, band.low) for i in count])
    fast = np.array([bore_strain(tubes, i, band, band.high) for i in count])
    measured = tubes.bore_strain
    inside = (measured >= slow) & (measured <= fast)
    covered = among(tubes, at_bore, temperature, stress)
    return {
        "tubes": name,
        "number": len(measured),
        "inside the two runs": int(inside.sum()),
        "among the tests": int(covered.sum()),
        "among and inside": int((covered & inside).sum()),
        "below the slow run": int((measured < slow).sum()),
        "above the fast run": int((measured > fast).sum()),
        "greatest measured over fast run, among": (measured / fast)[covered].max(initial=0),
        "greatest measured over fast run": (measured / fast).max(),
        "each tube": {
            "measured over fast run": measured / fast,
            "slow run over fast run": slow / fast,
            "among the tests": covered,
        },
    }


def matched_heats() -> list[dict]:
    """The two heats of Haynes 25 at the same temperature and pressure. Life is failure strain over
    creep rate, so the ratio of the lives is the product of the other two ratios."""
    rows = []
    conditions = [
        set(zip(h.temperature, h.pressure, strict=True)) for h in (HAYNES_HEAT_1, HAYNES_HEAT_2)
    ]
    for temperature, pressure in sorted(conditions[0] & conditions[1]):
        life, rate, strain = [], [], []
        for heat in (HAYNES_HEAT_1, HAYNES_HEAT_2):
            same_test = (heat.temperature == temperature) & (heat.pressure == pressure)
            life.append(np.log(heat.life[same_test]).mean())
            strain.append(np.log(heat.bore_strain[same_test]).mean())
            rate.append(strain[-1] - life[-1])
        rows.append(
            {
                "temperature K": temperature,
                "pressure MPa": pressure,
                "life, heat 1 over heat 2": np.exp(life[0] - life[1]),
                "creep rate, heat 2 over heat 1": np.exp(rate[1] - rate[0]),
                "failure strain, heat 1 over heat 2": np.exp(strain[0] - strain[1]),
            }
        )
    return rows


def published_tests() -> dict:
    """Two alloys: the band from one set of tests, the two runs, and the tubes of another set."""
    sheet = HAYNES_SHEET
    haynes = fit_band(sheet.temperature, sheet.stress, sheet.rate)
    thin = fit_band_to_tubes(N155_THIN)
    least = sheet.strain.min()
    return {
        "Haynes 25, band from sheet": band_as_dict(haynes),
        "N-155, band from thin tubes": band_as_dict(thin),
        "strain at failure": [
            against_tests(name, heat, haynes, sheet.temperature, sheet.stress)
            for name, heat in (
                ("Haynes 25, heat 1", HAYNES_HEAT_1),
                ("Haynes 25, heat 2", HAYNES_HEAT_2),
            )
        ]
        + [
            against_tests(
                "N-155, thick tubes",
                N155_THICK,
                thin,
                N155_THIN.temperature,
                bore_stress(N155_THIN, thin.exponent),
            )
        ],
        "least failure strain of sheet": least,
        "tubes that failed below it": {
            "heat 1": int((HAYNES_HEAT_1.bore_strain < least).sum()),
            "heat 2": int((HAYNES_HEAT_2.bore_strain < least).sum()),
        },
        "two heats of Haynes 25, same test": matched_heats(),
    }


def study(pool: Executor) -> dict:
    return {
        "two runs": two_runs(),
        "sections": sections(),
        "three fibres": three_fibres(),
        "worst material": worst(),
        "one run": one_run(pool),
        "carburised wall": carburised_wall(pool),
        "real loads": real_loads(pool),
        "relaxation tests": relaxation_tests(),
        "published tests": published_tests(),
        "carburised bars": [
            {**asdict(bar), "amplification of the layer": bar.layer_amplification}
            for bar in published_bars()
        ],
    }


def plain(value: object) -> object:
    """A numpy number or array as json can hold it."""
    return value.tolist() if isinstance(value, np.ndarray) else float(value)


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
        results = json.loads(json.dumps(study(pool), default=plain))
    if parser.parse_args().check:
        if not same(json.loads(TARGET.read_text(encoding="utf-8")), results):
            raise SystemExit("results.json does not match a fresh run")
        print("results.json matches a fresh run")
    else:
        TARGET.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        print(f"wrote {TARGET}")


if __name__ == "__main__":
    main()
