"""Creep of simulated dislocations that are held below a strength and free above it (two_speeds.c).

    python two_speeds.py            print the tables with 8 runs for each number, in about 3 minutes
    python two_speeds.py --write    put them into README.md and data/two_speeds.csv, with 32 runs, in 12 minutes

All lengths go as 1/stress, so only the strength is fixed and creep rate/stress³ depends on stress/strength
alone. The stress is therefore 1 in every run, and the strength is changed."""

# ruff: noqa: E501  (rows of tables)
from __future__ import annotations

import csv
import ctypes
import re
import subprocess
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import numpy as np

HERE = Path(__file__).parent
SEEDS = 32 if "--write" in sys.argv else 8
CELL, CORE, PATH, WIDTH, CLIMB = 15, 0.2, 3, 3, 0.05  # as Table 3 of the draft creep-exponent
RATIOS = [0.3, 0.4, 0.5, 0.55, 0.6, 0.65, 0.7, 0.75, 0.8, 0.9, 1.0, 1.25, 2.0]  # stress/strength
SLOWER = [100, 1000, 3000]  # how many times slower a held dislocation is


def library():
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder) / "two_speeds.so"
        flags = ["-O3", "-march=native", "-ffast-math", "-shared", "-fPIC"]
        run = ["gcc", *flags, "-o", str(out), str(HERE / "two_speeds.c"), "-lm"]
        subprocess.run(run, check=True)
        lib = ctypes.CDLL(str(out))
    real = ctypes.c_double
    lib.run.argtypes = [real] * 10 + [ctypes.c_uint64, ctypes.POINTER(real)]
    lib.run.restype = ctypes.c_long
    lib.prepare()
    return lib


def start() -> None:
    global LIB
    LIB = library()


def unit(ratio: float, slower: float) -> float:
    """The time in which the slower of the two kinds moves far enough, by trial."""
    share = 0.05 if ratio < 0.68 else 0.02 if ratio < 0.72 else 0.003 if ratio < 0.78 else 0
    return max(1.0, share * slower)


def rate(case: tuple) -> tuple[float, float]:
    ratio, slower, longer, seed = case
    out = (ctypes.c_double * 3)()
    t = unit(ratio, slower) * longer
    setting = 1, CELL, CORE, PATH, WIDTH, 1 / ratio, slower, CLIMB, 60 * t, 260 * t
    if LIB.run(*setting, seed, out) < 0:
        raise RuntimeError(f"too many dislocations: {case}")
    return out[0], out[1]


def exact() -> float:
    """The rate at twice the stress and strength and half the lengths, over the rate, with the same
    random numbers. The speeds are proportional to the forces, so it is 8 to the last digit."""
    start()
    found = []
    for c in (1, 2):
        out = (ctypes.c_double * 3)()
        lengths = CELL / c, CORE / c, PATH / c, WIDTH / c
        LIB.run(c, *lengths, c / 0.7, 100, CLIMB, 60 / c**2, 260 / c**2, 1, out)
        found.append(out[0])
    return found[1] / found[0]


def main() -> None:
    if exact() != 8:
        raise SystemExit("the program does not meet condition (a) of README.md")
    cases = [(x, s, 1, 0) for s in SLOWER for x in RATIOS]
    cases += [(x, 1000, 3, 0) for x in (0.5, 0.6, 0.7)]  # three times as long
    runs = [(*c[:3], 1000 * k + j) for k, c in enumerate(cases) for j in range(SEEDS)]
    with Pool(4, start) as pool:
        found = np.array(pool.map(rate, runs, chunksize=1)).reshape(len(cases), SEEDS, 2)
    mean, error = found[..., 0].mean(1), found[..., 0].std(1, ddof=1) / SEEDS**0.5
    size = len(RATIOS)
    long, dlong = mean[size * len(SLOWER) :], error[size * len(SLOWER) :]
    mean, error = (v[: size * len(SLOWER)].reshape(len(SLOWER), size) for v in (mean, error))

    head = " | ".join(f"{s} times slower: rate/σ³ | n" for s in SLOWER)
    lines = [f"| Stress over strength | {head} |", "|---|" + "---|---|" * len(SLOWER)]
    x = np.log(RATIOS)
    n = 3 + np.diff(np.log(mean), axis=1) / np.diff(x)
    dn = np.hypot((error / mean)[:, 1:], (error / mean)[:, :-1]) / np.diff(x)
    for k, ratio in enumerate(RATIOS):
        cells = []
        for j in range(len(SLOWER)):
            slope = f"{n[j, k - 1]:.1f} ± {dn[j, k - 1]:.1f}" if k else ""
            cells.append(f"{mean[j, k]:.2g} ± {error[j, k]:.1g} | {slope}")
        lines.append(f"| {ratio:g} | {' | '.join(cells)} |")
    first, last = RATIOS.index(0.5), RATIOS.index(0.8)
    gain = np.log(mean[:, last] / mean[:, first])
    over = 3 + gain / (x[last] - x[first])
    lines.append(
        "| **mean n from 0.5 to 0.8** | " + " | ".join(f" | **{v:.1f}**" for v in over) + " |"
    )
    print("\n".join(lines))
    for ratio, a, da in zip((0.5, 0.6, 0.7), long, dlong, strict=True):
        b, db = (v[1, RATIOS.index(ratio)] for v in (mean, error))
        print(
            f"{ratio}: three times as long {a:.3g} ± {da:.1g}, as in the table {b:.3g} ± {db:.1g}"
        )
    if "--write" in sys.argv:
        with (HERE / "data/two_speeds.csv").open("w", encoding="utf-8", newline="") as file:
            out = csv.writer(file, lineterminator="\n")
            out.writerow(["slower", "ratio", "rate", "error"])
            for j, s in enumerate(SLOWER):
                for k, ratio in enumerate(RATIOS):
                    out.writerow([s, ratio, f"{mean[j, k]:.5g}", f"{error[j, k]:.2g}"])
        page = (HERE / "README.md").read_text(encoding="utf-8")
        pattern = r"(<!-- two speeds -->\n).*?(<!-- end of two speeds -->)"
        text = "\n".join(lines)
        page, count = re.subn(pattern, lambda m: f"{m[1]}{text}\n{m[2]}", page, flags=re.DOTALL)
        if count != 1:
            raise SystemExit("README.md has no place for the table")
        (HERE / "README.md").write_text(page, encoding="utf-8")


if __name__ == "__main__":
    main()
