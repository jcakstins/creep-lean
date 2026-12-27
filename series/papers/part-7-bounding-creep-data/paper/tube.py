"""A boiler tube with a branch and a carburised layer outside: what each property of the layer
does, how deep a layer must be to matter, and the bounds. It writes tube.json next to this file.

uv run python ../paper/tube.py properties   # from numerics/: one changed property at a time
uv run python ../paper/tube.py depths       # layers of other depths
uv run python ../paper/tube.py bounds       # for every creep rate in the bands
uv run python ../paper/tube.py dwells       # with start-ups and shut-downs between dwells
uv run python ../paper/tube.py meshes       # other element sizes
uv run python ../paper/tube.py steps        # other time steps, on the coarsest of these meshes
uv run python ../paper/tube.py calculix     # the same runs by CalculiX alone

Each takes minutes on three cores and up to 12 GB, so `study.py --check` does not repeat them.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import Executor, ProcessPoolExecutor
from dataclasses import replace
from functools import lru_cache
from importlib.resources import files
from pathlib import Path

import numpy as np

from part7.calculix import Law, Model
from part7.carburised import (
    BULK_DUCTILITY,
    BULK_MODULUS,
    BULK_YIELD,
    EXPONENT,
    LAYER,
    LAYER_DUCTILITY,
    LAYER_MODULUS,
    LAYER_SLOWER,
    LAYER_YIELD,
    OPEN,
    RATE,
    SCATTER,
    STRESS,
)
from part7.carburised_bars import share_of_ring
from part7.materials import Band
from part7.one_run import OneRun
from part7.regions import FLANK, FLANK_REACH, in_layer, mean_over
from part7.service import service
from part7.yielding import Metal

TARGET = Path(__file__).resolve().parent / "tube.json"
MESHER = Path(__file__).resolve().parents[1] / "numerics" / "mesh" / "branch.py"
SHAPE = tomllib.loads(MESHER.with_name("tube.toml").read_text(encoding="utf-8"))
LIFE = 250000.0  # hours
LOADING, DWELL = 16, 24  # time steps
STEADY = service(1, LIFE, steps=(LOADING, DWELL))
DWELLS, PRESSURES = 5, (1.0, 1.3)  # the pressures over the usual one
DEPTHS = (0.0625, 0.125, 0.25, 0.5, 1.0)  # mm
SCALES = (2**0.5, 1.0, 2**-0.5)
FINER = {"usual": (1, 1), "while the pressure comes on": (2, 1), "in the dwell": (1, 4)}
"""How many times more steps while the pressure comes on, and in the dwell."""
WORKERS = 3  # each may need 4 GB
EVALUATIONS = 64  # of the bound, in each search

EDGE = np.array([SHAPE["pipe"]["inside"], 0.0, SHAPE["branch"]["inside"]])
SITES = {
    "layer at the flank": (FLANK, FLANK_REACH, True),
    "metal below the flank": (FLANK, FLANK_REACH, False),
    "metal at the edge of the bores": (EDGE, 2.0, False),
}
"""The centre of each region, its reach in mm, and whether it is in the layer or in the metal."""
BOUNDED = ("layer at the flank", "metal at the edge of the bores")

METAL = {
    "modulus": BULK_MODULUS,
    "yield stress": BULK_YIELD,
    "creep rate": 1.0,
    "ductility": BULK_DUCTILITY,
}
CARBURISED = {
    "modulus": LAYER_MODULUS,
    "yield stress": LAYER_YIELD,
    "creep rate": 1 / LAYER_SLOWER,
    "ductility": LAYER_DUCTILITY,
}
"""The properties of the metal and of the layer; creep rates are over that of the metal."""


@lru_cache(maxsize=1)
def tube(depth: float = LAYER, scale: float = 1.0) -> Model:
    """The model with a layer of this depth and elements of `scale` times the usual size. Only the
    last one is kept, as each holds a gigabyte or more."""
    if (depth, scale) == (LAYER, 1.0):
        return Model.read(files("part7") / "tube.inp")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "tube.inp"
        command = ["uv", "run", "--quiet", "--script", str(MESHER), "tube"]
        subprocess.run([*command, str(scale), str(depth), str(path)], check=True)
        return Model.read(path)


def area_share(depth: float, tube: str = "pipe") -> float:
    """The share of the layer in the area of the wall of a tube."""
    return share_of_ring(SHAPE[tube]["outside"], depth, SHAPE[tube]["inside"])


def properties(model: Model, changed: set[str]) -> dict[str, np.ndarray]:
    """The properties of each element, if carburisation changes only these."""
    layer = model.element_set("LAYER")
    return {
        name: np.where(layer & (name in changed), CARBURISED[name], value)
        for name, value in METAL.items()
    }


def harm(model: Model, site: str) -> np.ndarray:
    """The weights of a mean over a region, which fall smoothly to zero at its edge."""
    return mean_over(model, *SITES[site])


def ask(
    model: Model,
    changed: set[str] = frozenset(METAL),
    site: str = "layer at the flank",
    scatter: tuple[float, float] = (1.0, 1.0),
    yields: bool = True,
    history: tuple[np.ndarray, np.ndarray] = STEADY,
) -> OneRun:
    """The mean creep damage of a region, for these scatters of the metal and of the layer. They
    yield at their usual stresses, or not at all. `history` is the times and the share of the usual
    pressure at each."""
    own = properties(model, changed)
    solid = replace(model.solid, modulus=own["modulus"] / own["modulus"].max())
    unit = STRESS / own["modulus"].max()
    at = {name: solid.at_points(value) for name, value in own.items()}
    band = Band(EXPONENT, np.where(in_layer(model), *scatter[::-1]), at["creep rate"])
    hours, share = history
    limit = at["yield stress"] / STRESS
    return solid.one_run(
        np.outer(share, model.load / STRESS),
        band,
        hours * RATE / unit,
        harm=harm(model, site) * unit / at["ductility"],
        metal=Metal(limit, limit) if yields else None,
    )


def damages(model: Model, changed: set[str], one: OneRun, creep: np.ndarray) -> dict[str, float]:
    """The mean creep damage of each region at the end of this run."""
    own = properties(model, changed)
    strain = STRESS / own["modulus"].max() / model.solid.at_points(own["ductility"])
    return {site: replace(one, harm=harm(model, site) * strain).value(creep) for site in SITES}


def row(changed: set[str], yields: bool = True, depth: float = LAYER, scale: float = 1.0) -> dict:
    """The run with the usual creep rates."""
    model = tube(depth, scale)
    one, own = ask(model, changed, yields=yields), properties(model, changed)
    creep, plastic = one.forward(np.ones((len(one.steps), len(one.weight))))
    active = (one.elastic + one.relax(creep + plastic)) @ one.flow.projector
    stress = STRESS * one.flow.scale * np.linalg.norm(active, axis=-1)
    flowed = 100 * STRESS / own["modulus"].max() * one.flow.equivalent(plastic[LOADING])
    share = {site: one.weight * harm(model, site) for site in SITES}
    return {
        "elements": len(model.solid.cells),
        "unknown displacements": len(model.solid.free),
        "damage": damages(model, changed, one, creep),
        "stress at the start": {site: float(stress[LOADING] @ w) for site, w in share.items()},
        "stress at the end": {site: float(stress[-1] @ w) for site, w in share.items()},
        "plastic strain, %": {site: float(flowed @ w) for site, w in share.items()},
    }


def one_at_a_time(pool: Executor) -> dict:
    cases = {
        "nothing": (set(),),
        **{name: ({name},) for name in METAL},
        "all four": (set(METAL),),
        "nothing, no yield": (set(), False),
        "all four, no yield": (set(METAL), False),
    }
    rows = {name: pool.submit(row, *case) for name, case in cases.items()}
    return {name: found.result() for name, found in rows.items()}


def depths(pool: Executor) -> list[dict]:
    """The same tubes with other layers. `without` has the metal in the place of the layer."""
    rows = [[pool.submit(row, c, True, d) for c in (set(METAL), set())] for d in DEPTHS]
    return [
        {
            "depth": depth,
            "area share of the tube": area_share(depth),
            "area share of the branch": area_share(depth, "branch"),
            "with": layered.result(),
            "without": plain.result(),
        }
        for depth, (layered, plain) in zip(DEPTHS, rows, strict=True)
    ]


def meshes(pool: Executor) -> list[dict]:
    """The usual run on other meshes, one after the other, as the finest needs most of the
    memory."""
    return [
        {"scale": scale, **pool.submit(row, set(METAL), True, LAYER, scale).result()}
        for scale in SCALES
    ]


def step_row(more: tuple[int, int]) -> dict[str, float]:
    """The damage of the usual run with this many times more steps, on the coarsest mesh."""
    model, changed = tube(LAYER, SCALES[0]), set(METAL)
    history = service(1, LIFE, steps=(more[0] * LOADING, more[1] * DWELL))
    one = ask(model, changed, history=history)
    creep, _ = one.forward(np.ones((len(one.steps), len(one.weight))))
    return damages(model, changed, one, creep)


def time_steps(pool: Executor) -> dict[str, dict[str, float]]:
    rows = {name: pool.submit(step_row, more) for name, more in FINER.items()}
    return {name: found.result() for name, found in rows.items()}


def question(site: str) -> OneRun:
    """The damage of this place for every creep rate in the bands."""
    return ask(tube(), site=site, scatter=(SCATTER, OPEN))


def bounded(site: str) -> dict[str, float]:
    """The bound from the run with the usual creep rates, and how far the search for a better trial
    takes it down."""
    one = question(site)
    middle = one.run(1.0)
    recipe = one.recipe(middle)
    better = one.search(middle, recipe, EVALUATIONS, memory=8)
    return {"middle run": middle.value, "bound of the recipe": recipe.bound, "bound": better.bound}


def found(site: str) -> dict[str, float]:
    """What some of the creep rates in the bands do."""
    one = question(site)
    fast = one.forward(np.full((len(one.steps), len(one.weight)), one.flow.band.factor))
    return {"all fast": one.value(*fast), "worst material found": one.worst(3).value}


def bounds(pool: Executor) -> dict[str, dict]:
    """One place after the other, as a search needs a third of the memory."""
    rows = {}
    for site in BOUNDED:
        parts = [pool.submit(part, site) for part in (found, bounded)]
        rows[site] = {name: value for part in parts for name, value in part.result().items()}
    return rows


def dwell_row(pressure: float, count: int) -> dict:
    """The run with the usual creep rates, for one long dwell or several short ones."""
    model, (hours, share) = tube(), service(count, LIFE / count, steps=(LOADING, DWELL // 2))
    one = ask(model, history=(hours, pressure * share))
    creep, plastic = one.forward(np.ones((len(one.steps), len(one.weight))))
    flowed = (
        100
        * one.flow.equivalent(np.diff(plastic, axis=0)).sum(axis=0)
        * model.strain_unit(Law(one.flow.band, RATE, STRESS))
    )
    return {
        "pressure": pressure,
        "dwells": count,
        "damage": damages(model, set(METAL), one, creep),
        "plastic strain, %": {
            site: float(flowed @ (one.weight * harm(model, site))) for site in SITES
        },
    }


def dwells(pool: Executor) -> list[dict]:
    rows = [pool.submit(dwell_row, p, count) for p in PRESSURES for count in (1, DWELLS)]
    return [row.result() for row in rows]


def plastic_by_calculix() -> dict:
    """The plastic strain in the metal at the edge of the bores as the load comes on, in percent."""
    model, own = tube(), properties(tube(), set(METAL))
    one = ask(model)
    weight = one.weight * harm(model, "metal at the edge of the bores")
    theirs = model.plastic_run(own["yield stress"], LOADING)
    ours = one.run(1.0).plastic[LOADING] * STRESS / model.modulus
    return {
        "here": float(100 * one.flow.equivalent(ours) @ weight),
        "by CalculiX": float(100 * one.flow.equivalent(theirs) @ weight),
        "difference over the solid": float(np.linalg.norm(ours - theirs) / np.linalg.norm(theirs)),
    }


def creep_by_calculix(parts: int) -> dict[str, float]:
    """The damage of the usual materials without yield, by CalculiX."""
    model = tube()
    middle = model.solid.at_points(properties(model, set(METAL))["creep rate"])
    law = Law(Band(EXPONENT, 1.0, middle), RATE, STRESS)
    hours = STEADY[0][LOADING:] - STEADY[0][LOADING]  # here the load comes on at once
    creep = model.creep_run(law, np.ones(len(model.solid.cells)), hours, parts).creep
    one = ask(model, yields=False)
    return damages(model, set(METAL), one, creep / model.strain_unit(law))


def calculix(pool: Executor) -> dict:
    plastic = pool.submit(plastic_by_calculix)
    creep = {parts: pool.submit(creep_by_calculix, parts) for parts in (1, 2)}
    return {
        "plastic strain": plastic.result(),
        "damage without yield": {f"{n} increments": run.result() for n, run in creep.items()},
    }


PARTS = {
    "properties": one_at_a_time,
    "depths": depths,
    "meshes": meshes,
    "steps": time_steps,
    "bounds": bounds,
    "dwells": dwells,
    "calculix": calculix,
}


def main() -> None:
    with ProcessPoolExecutor(WORKERS) as pool:
        fresh = json.loads(json.dumps(PARTS[sys.argv[1]](pool)))
    stored = json.loads(TARGET.read_text(encoding="utf-8")) if TARGET.exists() else {}
    TARGET.write_text(json.dumps({**stored, sys.argv[1]: fresh}, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {sys.argv[1]} in {TARGET}")


if __name__ == "__main__":
    main()
