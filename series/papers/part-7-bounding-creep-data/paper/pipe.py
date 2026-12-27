"""The steam pipe with a branch in three dimensions: the bounds, runs of CalculiX, and what a finer
mesh changes. It writes pipe.json next to this file.

uv run python ../paper/pipe.py bounds     # from numerics/: the bounds and the runs of CalculiX
uv run python ../paper/pipe.py meshes     # the same questions on a family of meshes
uv run python ../paper/pipe.py search     # closer bounds, by a search for better trials

Each takes up to an hour on four cores and 12 GB, so `study.py --check` does not repeat them.
The tests make the same comparisons on a small plate.
"""

from __future__ import annotations

import itertools
import json
import subprocess
import sys
import tempfile
from concurrent.futures import Executor, ProcessPoolExecutor
from functools import cache
from importlib.resources import files
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar

from part7.calculix import Law, Model
from part7.held_bar import CREEP_TESTS, creep_curve, rate_at, steel_band
from part7.materials import Band
from part7.one_run import OneRun

TARGET = Path(__file__).resolve().parent / "pipe.json"
MESHER = Path(__file__).resolve().parents[1] / "numerics" / "mesh" / "branch.py"
SCALES = (2**0.5, 1.0, 2**-0.5, 0.5)
HOURS = 5000 * np.linspace(0, 1, 25) ** 4
CORNER, REACH = np.array([80.0, 0, 32]), 16.0  # mm, where the two bores meet
PRESSURE, INSIDE, OUTSIDE = 30.0, 80.0, 100.0
AT_CORNER, FAR = "hoop strain at the corner", "hoop strain far from the branch"
CREPT = "accumulated creep strain at the corner"
CASES = list(itertools.product((1.2, 2.0), (AT_CORNER, FAR, CREPT)))
EVALUATIONS = 150  # of the bound in each search, which may stop at any time


def steel_law(factor: float) -> Law:
    """Norton's law through the least creep rates of the steel of `held_bar`."""
    levels = steel_band().levels
    least = [min(rate_at(creep_curve(s), level) for level in levels) / 100 for s in CREEP_TESTS]
    exponent, rate = np.polyfit(np.log(np.array(CREEP_TESTS) / 240), np.log(least), 1)
    return Law(Band(float(exponent), factor), float(np.exp(rate)), 240.0)


@cache
def pipe(path: Path | None = None) -> Model:
    return Model.read(path or files("part7") / "pipe.inp")


def question(model: Model, what: str) -> dict[str, np.ndarray]:
    """A mean over a region. The weight falls smoothly to zero at its edge, as a region with a sharp
    edge changes with the mesh."""
    x, y, z = model.solid.points.T
    away = np.linalg.norm(model.solid.points - CORNER, axis=1) / REACH
    corner = np.maximum(1 - away**2, 0) ** 2
    if what == CREPT:
        return {"harm": model.solid.mean(corner)}
    hoop = np.stack([-y, x, 0 * x], axis=1) / np.hypot(x, y)[:, None]
    where = {AT_CORNER: corner, FAR: np.clip((z - 160) / 40, 0, 1)}[what]
    return {"direction": model.solid.mean_strain(where, hoop)}


def ask(factor: float, what: str, model: Model) -> tuple[OneRun, float]:
    """The question, and what turns its strains into percent."""
    law = steel_law(factor)
    return model.one_run(law, HOURS, **question(model, what)), 100 * model.strain_unit(law)


def bounds(factor: float, what: str, model: Model | None = None) -> dict:
    one, percent = ask(factor, what, model or pipe())
    middle = one.run(1.0)
    bad = one.worst(3)
    return {
        "factor": factor,
        "quantity": what,
        "elastic": one.elastic_value * percent,
        "middle run": middle.value * percent,
        "fast run": one.run(factor).value * percent,
        "worst material found": bad.value * percent,
        "bound without a search": one.recipe(middle).bound * percent,
    }


def mixtures() -> dict[str, np.ndarray]:
    """Whether each element creeps at the fast edge of the band, or else at the slow one."""
    model = pipe()
    cells = len(model.solid.cells)
    one, _ = ask(1.2, CREPT, model)
    raises = one.raises(one.run(1.0)).reshape(len(one.steps), cells, -1)
    return {
        "all fast": np.ones(cells, dtype=bool),
        "each element fast or slow by chance": np.random.default_rng(7).random(cells) < 0.5,
        "fast where it raises the creep at the corner": raises.mean(axis=(0, 2)) > 0.5,
    }


def read_off(creep: np.ndarray, displacements: np.ndarray) -> dict[str, float]:
    """The three quantities in percent, from the output of CalculiX."""
    model, found = pipe(), {}
    for what in (AT_CORNER, FAR):
        found[what] = 100 * float(displacements[-1] @ question(model, what)["direction"])
    one, percent = ask(1.2, CREPT, model)
    found[CREPT] = percent * one.value(creep / model.strain_unit(steel_law(1.2)))
    return found


def by_calculix(multiplier: np.ndarray, parts: int) -> dict[str, float]:
    run = pipe().creep_run(steel_law(1.0), multiplier, HOURS, parts)
    return read_off(run.creep, run.displacements)


def bound_by_calculix(factor: float, what: str) -> float:
    """The bound from one run of CalculiX with the middle of the band. For a strain the run
    carries a small extra load. For the accumulated creep it is the run under the load itself,
    and the best `extra` is found afterwards."""
    model = pipe()
    one, percent = ask(factor, what, model)
    law, unit = steel_law(factor), model.strain_unit(steel_law(factor))
    even, metal = one.even_extra, np.ones(len(model.solid.cells))
    if what == CREPT:
        creep = model.creep_run(law, metal, HOURS, 2).creep / unit
        found = minimize_scalar(
            lambda share: one.bound(np.exp(share) * even, creep)[0],
            bounds=(-9, 0),
            method="bounded",
        )
        return found.fun * percent
    extra = {1.2: 0.012, 2.0: 0.025}[factor] * even
    force = extra * law.stress * question(model, what)["direction"]
    creep = model.creep_run(law, metal, HOURS, 2, force).creep / unit
    return one.bound(extra, creep)[0] * percent


def all_bounds(pool: Executor) -> dict:
    model = pipe()
    middle = [pool.submit(by_calculix, np.ones(len(model.solid.cells)), n) for n in (2, 4)]
    single = [pool.submit(bound_by_calculix, *case) for case in CASES]
    runs = {
        factor: {
            name: pool.submit(by_calculix, np.where(fast, factor, 1 / factor), 2)
            for name, fast in mixtures().items()
        }
        for factor in (1.2, 2.0)
    }
    rows = [pool.submit(bounds, *case) for case in CASES]
    law, (coarse, fine) = steel_law(1.0), (run.result() for run in middle)
    return {
        "exponent": law.band.exponent,
        "rate at 240 MPa per hour": law.rate,
        "middle run by CalculiX": {
            what: {
                "2 increments": coarse[what],
                "4 increments": fine[what],
                "error removed": 2 * fine[what] - coarse[what],
            }
            for what in coarse
        },
        "rows": [
            {
                **row.result(),
                "bound from one run of CalculiX": bound.result(),
                "runs of CalculiX": {n: run.result()[what] for n, run in runs[factor].items()},
            }
            for (factor, what), row, bound in zip(CASES, rows, single, strict=True)
        ],
    }


def faces(cells: np.ndarray) -> np.ndarray:
    """The faces of these elements: three corners, anticlockwise from outside, then the nodes
    between them."""
    sides = ((0, 2, 1, 6, 5, 4), (0, 1, 3, 4, 8, 7), (1, 2, 3, 5, 9, 8), (2, 0, 3, 6, 7, 9))
    return np.concatenate([cells[:, side] for side in sides])


def on_faces(corners: np.ndarray, shares: np.ndarray) -> np.ndarray:
    """Points on curved faces, given by the places of the six nodes of each. A row of `shares` says
    how much of a point belongs to each corner."""
    p, q, r = shares.T
    values = [p * (2 * p - 1), q * (2 * q - 1), r * (2 * r - 1), 4 * p * q, 4 * q * r, 4 * r * p]
    return np.einsum("ng,fnj->fgj", values, corners)


def distance_from_the_bore(model: Model) -> float:
    """How far the curved faces of the elements lie from the true bore of the pipe, at most."""
    shares = np.array([[a / 6, b / 6, 1 - a / 6 - b / 6] for a in range(7) for b in range(7 - a)])
    corners = model.solid.nodes[faces(model.solid.cells)]
    on = np.all(np.abs(np.hypot(*corners[:, :3, :2].T).T - INSIDE) < 1e-3, axis=1)
    places = on_faces(corners[on], shares)
    return float(np.abs(np.hypot(places[..., 0], places[..., 1]) - INSIDE).max())


def lame() -> float:
    """The mean elastic hoop strain of a closed tube in percent, by Lame's equations. With the
    pull p k = p a^2 / (b^2 - a^2) of the ends the hoop strain at r is k (1 - 2 nu + (1 + nu) b^2
    / r^2) / E, and the mean of 1 / r^2 over the wall is 2 log(b / a) / (b^2 - a^2)."""
    modulus, poisson = pipe().elastic[0]
    wall = OUTSIDE**2 - INSIDE**2
    pull = PRESSURE * INSIDE**2 / wall
    mean = 2 * np.log(OUTSIDE / INSIDE) / wall
    return 100 * pull / modulus * (1 - 2 * poisson + (1 + poisson) * OUTSIDE**2 * mean)


def on_mesh(scale: float) -> dict:
    """The questions on one mesh. The finest one gets the middle run only."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "branch.inp"
        command = [
            "uv",
            "run",
            "--quiet",
            "--script",
            str(MESHER),
            "pipe",
            str(scale),
            "0",
            str(path),
        ]
        subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
        model = Model.read(path)
    solid = model.solid
    one, percent = ask(1.2, CREPT, model)
    run = one.forward(np.ones((len(HOURS) - 1, len(solid.volume)))).creep
    law = steel_law(1.2)
    left = solid.displacements(solid.forces(solid.hooke(run[-1])))
    elastic = solid.displacements(model.load) / law.stress
    strains = {what: question(model, what)["direction"] for what in (AT_CORNER, FAR)}
    row = {
        "scale": scale,
        "elements": len(solid.cells),
        "unknown displacements": len(solid.free),
        "volume": float(solid.volume.sum()),
        "distance from the bore": distance_from_the_bore(model),
        "elastic": {what: float(v @ elastic) * percent for what, v in strains.items()},
        "middle run": {
            **{what: float(v @ (elastic + left)) * percent for what, v in strains.items()},
            CREPT: one.value(run) * percent,
        },
    }
    if scale > min(SCALES):
        row["bounds"] = [bounds(1.2, what, model) for what in (AT_CORNER, CREPT)]
    return row


def meshes(pool: Executor) -> dict:
    return {"by the equations of Lame": lame(), "rows": list(pool.map(on_mesh, SCALES))}


def searched(factor: float, what: str) -> dict:
    """A closer bound: the trial from the middle run, improved by minimisation."""
    one, percent = ask(factor, what, pipe())
    middle = one.run(1.0)
    found = one.search(middle, one.recipe(middle), EVALUATIONS)
    return {"factor": factor, "quantity": what, "bound": found.bound * percent}


def search(pool: Executor) -> dict:
    return {"evaluations": EVALUATIONS, "rows": list(pool.map(searched, *zip(*CASES, strict=True)))}


def main() -> None:
    part = {"bounds": all_bounds, "meshes": meshes, "search": search}[sys.argv[1]]
    with ProcessPoolExecutor(4) as pool:
        fresh = json.loads(json.dumps(part(pool), default=float))
    stored = json.loads(TARGET.read_text(encoding="utf-8")) if TARGET.exists() else {}
    TARGET.write_text(json.dumps({**stored, sys.argv[1]: fresh}, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {sys.argv[1]} in {TARGET}")


if __name__ == "__main__":
    main()
