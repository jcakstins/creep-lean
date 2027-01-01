"""Least times from calculix_life.py for a plate and for a pipe.

    uv run tool_tables.py            compare them with results/, in about two minutes on 4 cores
    uv run tool_tables.py --write    write them

First the plate with one crack in the middle that crack_life.py also has: how close is the least
time to the life? Then the pipe of example.py."""

from __future__ import annotations

import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import crack_life
import numpy as np
from calculix_life import Model, early, same_component
from common.results import Table, keep
from early_creep import pipe_time
from example import DEPTHS, LAW, deck, grown, write
from scipy.interpolate import CubicSpline

LENGTHS = np.arange(2, 13) / 20  # of the crack, the plate being 1 wide


def enclosure(case: tuple[float, float]) -> tuple[float, float]:
    """The creep power of the whole plate from both sides, for a mesh of 40 by 10 elements."""
    n, length = case
    x, y = np.linspace(0, 1, 41), np.linspace(0, 0.5, 11)
    text = deck("CPS8R", x, y, lambda a: abs(a - 0.5) < length / 2 - 1e-9, 1, n, 1.0)
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "plate.inp"
        path.write_text(text, encoding="utf-8")
        found = Model.read(path).bounds()
    return 2 * found.lower, 2 * found.upper


def c_star(case: tuple[float, float]) -> float:
    n, length = case
    size = 200
    middle, half = size // 2, round(length * size / 2)
    ligament = np.ones(size + 1, bool)
    ligament[middle - half + 1 : middle + half] = False
    plate = crack_life.Plate(n, 0.5, size)
    force = plate.load(ligament, np.ones(size + 1, bool))
    ring = min(0.12, (1 - length) / 2, length / 2)
    return plate.release(middle + half, 1, 0, ring) * force ** -(n + 1)


def plate_table(pool) -> Table:
    rows = []
    fine = np.linspace(LENGTHS[0], LENGTHS[-1], 4001)
    for n in (3.0, 10.0):
        cases = [(n, length) for length in LENGTHS]
        first = pool.map_async(c_star, cases, chunksize=1)
        lower, upper = np.array(pool.map(enclosure, cases, chunksize=1)).T
        middle = CubicSpline(LENGTHS, np.log((lower + upper) / 2))
        slope = np.exp(middle(fine)) * middle(fine, 1)
        other = np.exp(CubicSpline(LENGTHS, np.log(first.get()))(fine))
        lives = [np.trapezoid(c**-crack_life.Q, fine) / 2 for c in (slope, other)]
        for step in (10, 2, 1):
            power = np.array([lower[0], *upper[step::step]])
            least = crack_life.in_steps(LENGTHS[::step], power, 2)
            rows.append(
                [n, len(power), least, *(x for life in lives for x in (life, least / life))]
            )
    return Table(
        "Plate of width and length 1 in plane stress with one crack in the middle that grows from "
        f"0.1 to 0.6, q = {crack_life.Q}: least time from the creep powers at some crack lengths",
        {
            "n": "none",
            "crack lengths": "none",
            "least time": "none",
            "life, C* from the slope of the creep power": "none",
            "least time over this life": "none",
            "life, C* of crack_life.py": "none",
            "least time over that life": "none",
        },
        rows,
    )


def enclosed(model: Model) -> tuple[float, float]:
    return model.bounds()[:2]


def pipe_table(pool, late: float) -> Table:
    """The steps of calculix_life.py with the files of example.py."""
    with tempfile.TemporaryDirectory() as folder:
        models = [Model.read(path) for path in write(Path(folder))]
    area = np.array([grown(depth) for depth in DEPTHS])
    same_component(models, area, LAW["copies"])  # refuses files that differ not only by the crack
    lower, upper = LAW["copies"] * np.array(pool.map(enclosed, models, chunksize=1)).T
    power, q = np.array([lower[0], *upper[1:]]), LAW["exponent"]
    times = [[None, None]]
    for k in range(2, len(area) + 1):
        least = crack_life.in_steps(area[:k], power[:k], LAW["front"], q) / LAW["growth"]
        times.append([least, early(least, late, q)])
    return Table(
        "Pipe of example.py with a ring crack that grows from the outside: creep power of the "
        "component from both sides, and least time to each depth of the crack",
        {
            "depth": "mm",
            "added area": "mm2",
            "creep power, lower value": "N mm/h",
            "creep power, upper value": "N mm/h",
            "least time in steady creep": "h",
            "least time with early creep": "h",
        },
        [[*row, *pair] for *row, pair in zip(DEPTHS, area, lower, upper, times, strict=True)],
    )


def pipe_law(late: float) -> Table:
    return Table(
        "Pipe of example.py: law of crack growth, length of a front and number of its copies, and "
        "redistribution time",
        {
            "D": "mm/h per (N/(mm h))^q",
            "q": "none",
            "longest front": "mm",
            "copies": "none",
            "redistribution time": "h",
        },
        [[*LAW.values(), late]],
    )


def main() -> None:
    late = pipe_time()
    with Pool(4) as pool:
        found = {
            "least-time-plate": plate_table(pool),
            "least-time-pipe": pipe_table(pool, late),
            "least-time-pipe-law": pipe_law(late),
        }
    keep(__file__, found, "--write" in sys.argv)


if __name__ == "__main__":
    main()
