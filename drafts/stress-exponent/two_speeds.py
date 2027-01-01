"""Creep rate of simulated edge dislocations whose mobility is reduced below an obstacle strength (two_speeds.c).

    python two_speeds.py            simulate the smallest cell with 8 runs for each value, and print
    python two_speeds.py --write    all cells, about an hour, and write data/two_speeds.csv
    python two_speeds.py --table    put the stored values into README.md

All lengths scale with 1/stress, so rate/stress³ depends on stress/strength, on the reduction factor and on
the size of the cell in units of 1/stress. The stress is therefore 1 in every run, and the strength is varied."""

# ruff: noqa: E501  (rows of tables)
from __future__ import annotations

import csv
import ctypes
import math
import re
import subprocess
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import numpy as np

HERE = Path(__file__).parent
DATA = HERE / "data/two_speeds.csv"
CORE, PATH, WIDTH, CLIMB = 0.2, 3, 3, 0.05  # as Table 3 of the draft creep-exponent
RATIOS = [0.3, 0.4, 0.5, 0.55, 0.6, 0.65, 0.7, 0.75, 0.8, 0.9, 1.0, 1.25, 2.0]  # stress/strength
# reduction factor of the mobility, side of the cell, factor on the time step, number of runs
SETS = [(100, 15, 1, 32), (100, 15, 0.25, 16), (100, 22, 1, 8), (100, 30, 1, 4)]
SETS += [(1000, 15, 1, 32), (1000, 22, 1, 8)]


def library():
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder) / "two_speeds.so"
        flags = ["-O3", "-march=native", "-ffast-math", "-shared", "-fPIC"]
        run = ["gcc", *flags, "-o", str(out), str(HERE / "two_speeds.c"), "-lm"]
        subprocess.run(run, check=True)
        lib = ctypes.CDLL(str(out))
    real = ctypes.c_double
    lib.run.argtypes = [real] * 11 + [ctypes.c_uint64, ctypes.POINTER(real)]
    lib.run.restype = ctypes.c_long
    lib.prepare()
    return lib


def start() -> None:
    global LIB
    LIB = library()


def unit(ratio: float, slower: float) -> float:
    """Unit of the simulated time, chosen by trial so that the slower dislocations move far enough."""
    bounds = (0.52, 0.2), (0.68, 0.05), (0.72, 0.02), (0.78, 0.003)
    return max(1.0, slower * next((share for bound, share in bounds if ratio < bound), 0))


def rate(case: tuple) -> float:
    ratio, slower, cell, fine, seed = case
    out = (ctypes.c_double * 3)()
    t = unit(ratio, slower)
    setting = 1, cell, CORE, PATH, WIDTH, 1 / ratio, slower, CLIMB, 60 * t, 260 * t, fine
    if LIB.run(*setting, seed, out) < 0:
        raise RuntimeError(f"too many dislocations: {case}")
    return out[0]


def exact() -> float:
    """The rate at twice the stress and strength and half the lengths, over the rate, with the same
    random numbers. The speeds are proportional to the forces, so it is 8 to the last digit."""
    start()
    found = []
    for c in (1, 2):
        out = (ctypes.c_double * 3)()
        lengths = 15 / c, CORE / c, PATH / c, WIDTH / c
        LIB.run(c, *lengths, c / 0.7, 100, CLIMB, 60 / c**2, 260 / c**2, 1, 1, out)
        found.append(out[0])
    return found[1] / found[0]


def table(found: dict) -> str:
    """Rate/stress³ for every set, the largest exponent between neighbours, and the mean exponent."""
    heads = [
        f"S = {s}, L = {cell}{', fine time step' if fine < 1 else ''}" for s, cell, fine in found
    ]
    lines = [f"| σ/s | {' | '.join(heads)} |", "|---|" + "---|" * len(heads)]
    for k, ratio in enumerate(RATIOS):
        cells = []
        for mean, error in found.values():
            digits = 1 - math.floor(math.log10(mean[k]))
            cells.append(f"{mean[k]:.{digits}f} ± {error[k]:.{digits}f}")
        lines.append(f"| {ratio:g} | {' | '.join(cells)} |")
    x = np.log(RATIOS)
    largest, means = [], []
    for mean, error in found.values():
        n = 3 + np.diff(np.log(mean)) / np.diff(x)
        relative = error / mean
        k = int(n.argmax())
        dn = math.hypot(relative[k], relative[k + 1]) / (x[k + 1] - x[k])
        largest.append(f"{n[k]:.0f} ± {dn:.0f} ({RATIOS[k]:g} to {RATIOS[k + 1]:g})")
        a, b = RATIOS.index(0.3), RATIOS.index(1.0)
        means.append(f"{3 + math.log(mean[b] / mean[a]) / (x[b] - x[a]):.1f}")
    lines.append(f"| largest n (interval of σ/s) | {' | '.join(largest)} |")
    lines.append(f"| mean n, σ/s from 0.3 to 1 | {' | '.join(means)} |")
    return "\n".join(lines)


def stored() -> dict:
    """Set -> rates and standard errors, from data/two_speeds.csv."""
    found: dict[tuple, list] = {}
    with DATA.open(encoding="utf-8") as file:
        for r in csv.DictReader(file):
            key = int(r["slower"]), int(r["cell"]), float(r["step"])
            found.setdefault(key, []).append([float(r["rate"]), float(r["error"])])
    return {k: np.array(v).T for k, v in found.items()}


def page() -> None:
    """The table of README.md from data/two_speeds.csv, without a simulation."""
    text = (HERE / "README.md").read_text(encoding="utf-8")
    pattern = r"(<!-- two speeds -->\n).*?(<!-- end of two speeds -->)"
    text, count = re.subn(
        pattern, lambda m: f"{m[1]}{table(stored())}\n{m[2]}", text, flags=re.DOTALL
    )
    if count != 1:
        raise SystemExit("README.md has no place for the table")
    (HERE / "README.md").write_text(text, encoding="utf-8")


def main() -> None:
    if exact() != 8:
        raise SystemExit("the program does not meet condition (a) of README.md")
    write = "--write" in sys.argv
    sets = SETS if write else [(100, 15, 1, 8), (1000, 15, 1, 8)]
    found, rows = {}, []
    with Pool(4, start) as pool:
        for i, (slower, cell, fine, count) in enumerate(sets):
            cases = [
                (x, slower, cell, fine, 10**6 * i + 1000 * k + j)
                for k, x in enumerate(RATIOS)
                for j in range(count)
            ]
            values = np.array(pool.map(rate, cases, chunksize=1)).reshape(len(RATIOS), count)
            mean, error = values.mean(1), values.std(1, ddof=1) / count**0.5
            found[slower, cell, fine] = mean, error
            rows += [
                [slower, cell, fine, x, f"{a:.5g}", f"{b:.2g}", count]
                for x, a, b in zip(RATIOS, mean, error, strict=True)
            ]
            print(slower, cell, fine, "done", flush=True)
    print(table(found))
    if write:
        with DATA.open("w", encoding="utf-8", newline="") as file:
            out = csv.writer(file, lineterminator="\n")
            out.writerow(["slower", "cell", "step", "ratio", "rate", "error", "runs"])
            out.writerows(rows)


if __name__ == "__main__":
    main() if "--table" not in sys.argv else page()
