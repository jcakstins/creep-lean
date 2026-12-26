"""A boiler tube with a branch and a carburised layer outside: what each property of the layer
does, how deep a layer must be to matter, and the bounds. It writes tube.json next to this file.

uv run python ../paper/tube.py properties   # from numerics/: one changed property at a time
uv run python ../paper/tube.py depths       # layers of other depths
uv run python ../paper/tube.py bounds       # for every creep rate in the bands
uv run python ../paper/tube.py meshes       # other element sizes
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

TARGET = Path(__file__).resolve().parent / "tube.json"
MESHER = Path(__file__).resolve().parents[1] / "numerics" / "mesh" / "branch.py"
SHAPE = tomllib.loads(MESHER.with_name("tube.toml").read_text(encoding="utf-8"))
HOURS = 250000 * np.linspace(0, 1, 25) ** 4
DEPTHS = (0.0625, 0.125, 0.25, 0.5, 1.0)  # mm
SCALES = (2**0.5, 1.0, 2**-0.5)
WORKERS = 3  # each may need 4 GB

FLANK = np.array([17.1, 19.1, 0.0])  # mm, where the elastic stress of the layer is highest
EDGE = np.array([SHAPE["pipe"]["inside"], 0.0, SHAPE["branch"]["inside"]])
SITES = {
    "layer at the flank": (FLANK, 4.0, True),
    "metal below the flank": (FLANK, 4.0, False),
    "metal at the edge of the bores": (EDGE, 2.0, False),
}
"""The centre of each region, its reach in mm, and whether it is in the layer or in the metal."""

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


def in_layer(model: Model) -> np.ndarray:
    return model.solid.at_points(model.element_set("LAYER")).astype(bool)


def properties(model: Model, changed: set[str]) -> dict[str, np.ndarray]:
    """The properties of each element, if carburisation changes only these."""
    layer = model.element_set("LAYER")
    return {
        name: np.where(layer & (name in changed), CARBURISED[name], value)
        for name, value in METAL.items()
    }


def harm(model: Model, site: str) -> np.ndarray:
    """The weights of a mean over a region, which fall smoothly to zero at its edge."""
    centre, reach, layer = SITES[site]
    away = np.linalg.norm(model.solid.points - centre, axis=1) / reach
    return model.solid.mean(np.maximum(1 - away**2, 0) ** 2 * (in_layer(model) == layer))


def ask(
    model: Model,
    changed: set[str] = frozenset(METAL),
    site: str = "layer at the flank",
    scatter: tuple[float, float] = (1.0, 1.0),
    yields: float = 1.0,
) -> OneRun:
    """The mean creep damage of a region, for these scatters of the metal and of the layer. The
    yield stresses are `yields` times those of the materials."""
    own = properties(model, changed)
    solid = replace(model.solid, modulus=own["modulus"] / own["modulus"].max())
    unit = STRESS / own["modulus"].max()
    at = {name: solid.at_points(value) for name, value in own.items()}
    band = Band(EXPONENT, np.where(in_layer(model), *scatter[::-1]), at["creep rate"])
    return solid.one_run(
        model.load / STRESS,
        band,
        HOURS * RATE / unit,
        harm=harm(model, site) * unit / at["ductility"],
        yields=yields * at["yield stress"] / STRESS,
    )


def damages(model: Model, changed: set[str], one: OneRun, creep: np.ndarray) -> dict[str, float]:
    """The mean creep damage of each region at the end of this run."""
    own = properties(model, changed)
    strain = STRESS / own["modulus"].max() / model.solid.at_points(own["ductility"])
    return {site: replace(one, harm=harm(model, site) * strain).value(creep) for site in SITES}


def row(changed: set[str], yields: float = 1.0, depth: float = LAYER, scale: float = 1.0) -> dict:
    """The run with the usual creep rates."""
    model = tube(depth, scale)
    one, own = ask(model, changed, yields=yields), properties(model, changed)
    creep = one.forward(np.ones((len(one.steps), len(one.weight))))
    active = (one.elastic + one.relax(creep)) @ one.flow.projector
    stress = STRESS * one.flow.scale * np.linalg.norm(active, axis=-1)
    limit = yields * model.solid.at_points(own["yield stress"])
    plastic = 100 * STRESS / own["modulus"].max() * one.flow.equivalent(one.start)
    share = {site: one.weight * harm(model, site) for site in SITES}
    return {
        "elements": len(model.solid.cells),
        "unknown displacements": len(model.solid.free),
        "damage": damages(model, changed, one, creep),
        "stress at the start": {site: float(stress[0] @ w) for site, w in share.items()},
        "stress at the end": {site: float(stress[-1] @ w) for site, w in share.items()},
        "plastic strain, %": {site: float(plastic @ w) for site, w in share.items()},
        "largest stress in creep over the yield stress": float((stress[1:] / limit).max()),
    }


def one_at_a_time(pool: Executor) -> dict:
    cases = {
        "nothing": (set(), 1.0),
        **{name: ({name}, 1.0) for name in METAL},
        "all four": (set(METAL), 1.0),
        "nothing, no yield": (set(), np.inf),
        "all four, no yield": (set(METAL), np.inf),
    }
    rows = {name: pool.submit(row, *case) for name, case in cases.items()}
    return {name: found.result() for name, found in rows.items()}


def depths(pool: Executor) -> list[dict]:
    """The same tubes with other layers. `without` has the metal in the place of the layer."""
    rows = [[pool.submit(row, c, 1.0, d) for c in (set(METAL), set())] for d in DEPTHS]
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
        {"scale": scale, **pool.submit(row, set(METAL), 1.0, LAYER, scale).result()}
        for scale in SCALES
    ]


def bounds(site: str) -> dict:
    """The bound for every creep rate in the bands. The trial starts from the plastic strain of the
    metal at its usual yield stress."""
    model = tube()
    one, layer = ask(model, site=site, scatter=(SCATTER, OPEN)), in_layer(model)
    middle, bad = one.run(1.0), one.worst(3)
    found = {
        "middle run": middle.value,
        "all fast": one.run(one.flow.band.factor).value,
        "worst material found": bad.value,
    }
    for name, run in (("middle run", middle), ("worst material", bad)):
        trial = one.recipe(run)
        needs = STRESS * one.highest_stress(trial)
        found[f"bound from the {name}"] = {
            "bound": trial.bound,
            "least yield stress of the metal": float(needs[~layer].max()),
            "least yield stress of the layer": float(needs[layer].max()),
        }
    return found


def all_bounds(pool: Executor) -> dict[str, dict]:
    sites = ("layer at the flank", "metal at the edge of the bores")
    rows = [pool.submit(bounds, site) for site in sites]
    return {site: found.result() for site, found in zip(sites, rows, strict=True)}


def plastic_by_calculix() -> dict:
    """The plastic strain in the metal at the edge of the bores as the load comes on, in percent."""
    model, own = tube(), properties(tube(), set(METAL))
    one = ask(model)
    weight = one.weight * harm(model, "metal at the edge of the bores")
    theirs = model.plastic_run(own["yield stress"], 8)
    ours = one.start * STRESS / model.modulus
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
    creep = model.creep_run(law, np.ones(len(model.solid.cells)), HOURS, parts).creep
    one = ask(model, yields=np.inf)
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
    "bounds": all_bounds,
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
