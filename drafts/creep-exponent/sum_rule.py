"""The results of README.md tried with simulated dislocations (dislocations.c).

    python sum_rule.py            print the tables, with 16 runs for each number, in about 6 minutes
    python sum_rule.py --write    put them into README.md, with 64 runs, in 25 minutes

Every run has its own random numbers, so no two runs are copies of each other. The program was
written to meet condition 1 of README.md. So an exponent sum that is not 3, beyond the scatter and
the error of the finite step, means an error in the program or in the reasoning. It says nothing
about steel."""

from __future__ import annotations

import ctypes
import re
import subprocess
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import numpy as np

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


def library():
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder) / "dislocations.so"
        flags = ["-O3", "-march=native", "-ffast-math", "-shared", "-fPIC"]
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


def tables() -> dict[str, str]:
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

    heads = (f"{name}, {step:g} times larger and smaller" for name, step in SLOPES)
    rows = [f"| Exponent of | {' | '.join(heads)} |", "|---|" + "---|" * len(SLOPES)]
    values = np.empty((len(NAMES), len(SLOPES), 2))
    for (column, k), (up, down) in slopes.items():
        (a, da), (b, db) = runs.log(up), runs.log(down)
        width = 2 * np.log(SLOPES[column][1])
        values[k, column] = (a - b) / width, np.hypot(da, db) / width
    for k, quantity in enumerate(NAMES):
        cells = " | ".join(f"{v:.2f} ± {e:.2f}" for v, e in values[k])
        rows.append(f"| {quantity} | {cells} |")
    total = SIGN @ values[..., 0], np.sqrt((values[..., 1] ** 2).sum(0))
    cells = " | ".join(f"**{v:.2f} ± {e:.2f}**" for v, e in zip(*total, strict=True))
    rows.append(f"| **stress + friction - lengths** | {cells} |")

    other = [
        f"| Material | Rate at {FACTOR:g} times the stress, over the rate at {FACTOR:g} times the "
        f"lengths and 1/{FACTOR:g} of the friction | {FACTOR:g}³ |"
    ]
    other.append("|---|---|---|")
    for name, (higher, longer) in trades.items():
        (a, da), (b, db) = runs.log(higher), runs.log(longer)
        found, error = np.exp(a - b), np.exp(a - b) * np.hypot(da, db)
        other.append(f"| {name} | {found:.2f} ± {error:.2f} | {FACTOR**3:.2f} |")

    last = ["| Stress | Creep rate over stress³ | Density over stress² |", "|---|---|---|"]
    for s, part in free.items():
        (a, da), (n, dn) = runs.log(part), runs.log(part, 1)
        r, rho = np.exp(a) / s**3, np.exp(n) / s**2
        last.append(f"| {s:g} | {r:.3f} ± {r * da:.3f} | {rho:.3f} ± {rho * dn:.3f} |")
    return {name: "\n".join(t) for name, t in (("sum", rows), ("trade", other), ("free", last))}


def exact() -> float:
    """The factor of the rate at twice the stress and friction and half the lengths, with the same
    random numbers. A computer multiplies by 2 without an error, so it is 8 to the last digit."""
    start()
    base = np.array(MATERIALS["strong friction"], float)
    return rate((*base * 2.0**SIGN, 1))[0] / rate((*base, 1))[0]


if __name__ == "__main__":
    if exact() != 8:
        raise SystemExit("the program does not meet condition 1 of README.md")
    found = tables()
    print("\n\n".join(found.values()))
    if "--write" in sys.argv:
        page = (HERE / "README.md").read_text(encoding="utf-8")
        for name, table in found.items():
            pattern = rf"(<!-- {name} -->\n).*?(<!-- end of {name} -->)"
            page, count = re.subn(
                pattern, lambda m, t=table: f"{m[1]}{t}\n{m[2]}", page, flags=re.DOTALL
            )
            if count != 1:
                raise SystemExit(f"README.md has no place for the table {name}")
        (HERE / "README.md").write_text(page, encoding="utf-8")
