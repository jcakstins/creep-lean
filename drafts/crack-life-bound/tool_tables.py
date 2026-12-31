"""The two tables of README.md on calculix_life.py.

    python tool_tables.py            print them, in about two minutes
    python tool_tables.py --write    put them into README.md

First the plate with one crack in the middle that crack_life.py also has: how close is the least
time to the life? Then the pipe of example.py."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import crack_life
import numpy as np
from calculix_life import Model, down
from early_creep import pipe_time, write
from example import deck
from scipy.interpolate import CubicSpline

HERE = Path(__file__).parent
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


def plate_table(pool) -> str:
    rows = [
        "| n | Crack lengths | Least time | Life, C\\* from the slope of Ω | Ratio "
        "| Life, C\\* of crack_life.py | Ratio |",
        "|---|---|---|---|---|---|---|",
    ]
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
            parts = [f"{life:.4f} | {least / life:.2f}" for life in lives]
            rows.append(f"| {n:g} | {len(power)} | {down(least)} | {' | '.join(parts)} |")
    return "\n".join(rows)


def pipe_table() -> str:
    with tempfile.TemporaryDirectory() as folder:
        run = [sys.executable, "-B", str(HERE / "example.py"), "."]
        command = subprocess.run(run, cwd=folder, check=True, capture_output=True, text=True).stdout
        command = f"{command.strip()} --redistribution {pipe_time():.3g}"
        run = [sys.executable, "-B", str(HERE / "calculix_life.py"), *command.split()[2:]]
        printed = subprocess.run(run, cwd=folder, check=True, capture_output=True, text=True).stdout
    return f"```text\n$ {command}\n{printed.strip()}\n```"


if __name__ == "__main__":
    with Pool(4) as workers:
        found = {"plate": plate_table(workers)}
    found["pipe"] = pipe_table()
    print("\n\n".join(found.values()))
    if "--write" in sys.argv:
        write(found)
