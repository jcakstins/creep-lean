"""The theorems on the stress exponent tried with simulated dislocations (dislocations.c).

    uv run sum_rule.py            16 runs for each number, in about 10 minutes on 4 cores. They are
                                  compared with results/ and agree within the scatter
    uv run sum_rule.py --write    write these files, with 64 runs, in 40 minutes

The runs are chaotic: a difference in the last digit of one step grows until two runs agree only
within the scatter. The library is therefore compiled with the arithmetic of IEEE 754 and for no
special processor. Two instruction sets then gave the same numbers.

Every run has its own random numbers, so no two runs are copies of each other. The program was
written to meet condition 1 of record.md. So an exponent sum that is not 3, beyond the scatter and
the error of the finite step, means an error in the program or in the reasoning. It says nothing
about steel."""

from __future__ import annotations

import ctypes
import subprocess
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from common.results import Table, keep, load

HERE = Path(__file__).parent
SEEDS = 64 if "--write" in sys.argv else 16
FIRST = 100_000 if "--write" in sys.argv else 1  # the long run shares no random numbers with it
FACTOR = 1.5  # in the direct test of Theorem 1
NAMES = ["stress", "cell", "core", "path", "width", "friction"]
SIGN = np.array([1, -1, -1, -1, -1, 1])  # in the sum rule
MATERIALS = {
    "weak friction": [1, 12, 0.2, 3, 3, 0.15],
    "strong friction": [1, 12, 0.2, 3, 3, 0.4],
}
# Table 1: the material, and how many times larger and smaller each quantity is taken
SLOPES = [("weak friction", 1.25), ("strong friction", 1.25), ("weak friction", 1.5)]
FREE_CELL = 15  # without friction, for a rate that hardly depends on the cell
CLIMB = 0.05  # climb speed over glide speed at the same force
APART = 4  # standard errors by which the means of two sets of runs may differ


def library():
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder) / "dislocations.so"
        flags = ["-O3", "-ffp-contract=off", "-shared", "-fPIC"]
        run = ["gcc", *flags, "-o", str(out), str(HERE / "dislocations.c"), "-lm"]
        subprocess.run(run, check=True)
        lib = ctypes.CDLL(str(out))
    real = ctypes.c_double
    lib.run.argtypes = [real] * 9 + [ctypes.c_uint64, ctypes.POINTER(real)]
    lib.run.restype = ctypes.c_long
    lib.prepare()
    return lib


def start() -> None:
    global LIB
    LIB = library()


def rate(case: tuple) -> tuple[float, float]:
    """Creep rate and density. The time is the same in units of 1 / stress^2."""
    *setting, seed = case
    out = (ctypes.c_double * 3)()
    unit = setting[0] ** -2
    if LIB.run(*setting, CLIMB, 60 * unit, 260 * unit, seed, out) < 0:
        raise RuntimeError(f"too many dislocations: {case}")
    return out[0], out[1]


class Runs:
    """Collects the runs first, so that they can be done in parallel, and gives means after."""

    def __init__(self) -> None:
        self.cases: list[tuple] = []

    def add(self, setting) -> slice:
        first = len(self.cases)
        self.cases += [(*map(float, setting), FIRST + first + k) for k in range(SEEDS)]
        return slice(first, first + SEEDS)

    def do(self) -> None:
        with Pool(4, start) as pool:
            self.found = np.array(pool.map(rate, self.cases, chunksize=1))

    def log(self, part: slice, what: int = 0) -> tuple[float, float]:
        """The logarithm of the mean, and its standard error."""
        found = self.found[part, what]
        return np.log(found.mean()), found.std(ddof=1) / found.mean() / SEEDS**0.5


def sum_rule(runs: Runs, slopes: dict) -> Table:
    """Each exponent is a difference quotient, with its standard error beside it."""
    values = np.empty((len(NAMES), len(SLOPES), 2))
    for (column, k), (up, down) in slopes.items():
        (a, da), (b, db) = runs.log(up), runs.log(down)
        width = 2 * np.log(SLOPES[column][1])
        values[k, column] = (a - b) / width, np.hypot(da, db) / width
    total = np.column_stack([SIGN @ values[..., 0], np.sqrt((values[..., 1] ** 2).sum(0))])
    columns = {"exponent of": ""}
    for name, step in SLOPES:
        case = f"{name}, {step:g} times larger and smaller"
        columns |= {case: "none", f"standard error, {case}": "none"}
    names = [*NAMES, "stress + friction - lengths"]
    rows = [[name, *row.ravel()] for name, row in zip(names, [*values, total], strict=True)]
    return Table(
        "Exponents of the creep rate of simulated dislocations, and their sum", columns, rows
    )


def no_friction(runs: Runs, free: dict) -> Table:
    rows = []
    for s, part in free.items():
        (a, da), (n, dn) = runs.log(part), runs.log(part, 1)
        rate, density = np.exp(a) / s**3, np.exp(n) / s**2
        rows.append([s, rate, rate * da, density, density * dn])
    return Table(
        "Simulated dislocations without friction, with all lengths but the cell set by the stress",
        {
            "stress": "none",
            "creep rate over stress^3": "none",
            "standard error of the rate": "none",
            "density over stress^2": "none",
            "standard error of the density": "none",
        },
        rows,
    )


def together(runs: Runs, trades: dict) -> Table:
    """The direct test of Theorem 1, which gives FACTOR**3."""
    rows = []
    for name, (higher, longer) in trades.items():
        (a, da), (b, db) = runs.log(higher), runs.log(longer)
        rows.append([name, np.exp(a - b), np.exp(a - b) * np.hypot(da, db)])
    return Table(
        f"Creep rate at {FACTOR:g} times the stress, over that at {FACTOR:g} times the lengths and "
        f"1/{FACTOR:g} of the friction. Theorem 1 gives {FACTOR**3:g}",
        {"material": "", "ratio of the rates": "none", "standard error": "none"},
        rows,
    )


def simulate() -> dict[str, Table]:
    runs = Runs()
    slopes = {}
    for column, (name, step) in enumerate(SLOPES):
        for k in range(len(NAMES)):
            up, down = np.array(MATERIALS[name], float), np.array(MATERIALS[name], float)
            up[k] *= step
            down[k] /= step
            slopes[column, k] = runs.add(up), runs.add(down)
    trades = {}
    for name, base in MATERIALS.items():
        higher, longer = np.array(base, float), np.array(base, float)
        higher[0] *= FACTOR
        longer[1:5] *= FACTOR
        longer[5] /= FACTOR
        trades[name] = runs.add(higher), runs.add(longer)
    free = {s: runs.add([s, FREE_CELL, 0.2 / s, 3 / s, 3 / s, 0]) for s in (0.8, 1, 1.25)}
    runs.do()
    return {
        "sum-rule": sum_rule(runs, slopes),
        "together": together(runs, trades),
        "no-friction": no_friction(runs, free),
    }


def compare(tables: dict[str, Table]) -> None:
    """Every mean against the one in the result file. The column after a mean is its error."""
    for name, table in tables.items():
        print(f"{table}\n")
        for old, new in zip(load(f"creep-exponent/{name}").rows, table.rows, strict=True):
            (a, da), (b, db) = (np.array([row[1::2], row[2::2]], float) for row in (old, new))
            if (np.abs(a - b) > APART * np.hypot(da, db)).any():
                raise SystemExit(f"{name}, {new[0]}: {a} in the file, {b} now")


def exact() -> float:
    """The factor of the rate at twice the stress and friction and half the lengths, with the same
    random numbers. A computer multiplies by 2 without an error, so it is 8 to the last digit."""
    start()
    base = np.array(MATERIALS["strong friction"], float)
    return rate((*base * 2.0**SIGN, 1))[0] / rate((*base, 1))[0]


def main() -> None:
    if exact() != 8:
        raise SystemExit("the program does not meet condition 1 of record.md")
    found = simulate()
    if "--write" in sys.argv:
        keep(__file__, found, write=True)
    else:
        compare(found)


if __name__ == "__main__":
    main()
