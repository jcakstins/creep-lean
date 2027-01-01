"""Input files of CalculiX to try calculix_life.py with, and to test it.

    uv run example.py folder

writes four files of a pipe with a ring crack that grows from the outside, and prints the command to
run then. The pipe and its loads are made up. The creep law and the least ductility are those of
Type 316H steel at 550 C in Part VII of the series, with the creep rate taken twice as high. The
growth law is that of Part VI, 3 (C*)^0.85 over the ductility in mm/h and MJ/m2h, times 50 for plane
strain.
"""

from __future__ import annotations

import sys
from collections.abc import Callable
from pathlib import Path

import numpy as np


def deck(
    kind: str,
    x: np.ndarray,
    y: np.ndarray,
    cracked: Callable[[float], bool],
    constant: float,
    exponent: float,
    force: float,
    *,
    thick: float = 1.0,
    pressure: float = 0.0,
    modulus: float = 1.0,
) -> str:
    """A rectangle, or a tube when `kind` is CAX. Its lower side is a plane of symmetry with the
    crack where `cracked` says so. Its upper side moves as one under `force`. `pressure` acts on the
    left."""
    family, count = kind[:3], int(kind[3])
    step = 2 if count > 4 else 1
    if step == 2:
        x, y = (np.sort(np.concatenate([a, (a[1:] + a[:-1]) / 2])) for a in (x, y))
    number: dict[tuple[int, int], int] = {}
    nodes, elements, inner = [], [], []
    for j in range(len(y)):
        for i in range(len(x)):
            if count != 8 or i % 2 == 0 or j % 2 == 0:
                number[i, j] = len(number) + 1
                nodes.append(f"{number[i, j]}, {x[i]:.12g}, {y[j]:.12g}")
    for j in range(0, len(y) - 1, step):
        for i in range(0, len(x) - 1, step):
            corners = [(i, j), (i + step, j), (i + step, j + step), (i, j + step)]
            for own in [[0, 1, 2], [0, 2, 3]] if count in (3, 6) else [[0, 1, 2, 3]]:
                around = [corners[k] for k in own]
                pairs = zip(around, around[1:] + around[:1], strict=True)
                middles = [((a + c) // 2, (b + d) // 2) for (a, b), (c, d) in pairs]
                entries = around + (middles if step == 2 else [])
                elements.append(", ".join(str(number[p]) for p in entries))
                if i == 0 and own[-1] == 3:
                    inner.append(f"{len(elements)}, P{len(own)}, {pressure:.12g}")
    top = [number[i, len(y) - 1] for i in range(len(x))]
    ligament = [number[i, 0] for i in range(len(x)) if not cracked(x[i])]
    ties = [f"2\n{node}, 2, 1., {top[0]}, 2, -1." for node in top[1:]]
    lines = ["*NODE, NSET=ALL", *nodes, f"*ELEMENT, TYPE={kind}, ELSET=BODY"]
    lines += [f"{k + 1}, {entries}" for k, entries in enumerate(elements)]
    lines += ["*NSET, NSET=LIGAMENT", *map(str, ligament), "*NSET, NSET=TOP", *map(str, top)]
    lines += ["*EQUATION", *ties, "*BOUNDARY", "LIGAMENT, 2, 2"]
    if family != "CAX":
        lines += (
            [f"{top[-1]}, 1, 1"]
            if not pressure
            else [f"{node}, 1, 1" for node in right(number, x, y)]
        )
    lines += ["*MATERIAL, NAME=STEEL", "*ELASTIC", f"{modulus:.12g}, 0.3", "*CREEP, LAW=NORTON"]
    lines += [f"{constant:.12g}, {exponent:.12g}, 0.", "*SOLID SECTION, ELSET=BODY, MATERIAL=STEEL"]
    lines += [f"{thick:.12g}", "*STEP", "*STATIC", "*CLOAD", f"{top[0]}, 2, {force * thick:.12g}"]
    lines += ["*DLOAD", *inner] if pressure else []
    return "\n".join([*lines, "*END STEP", ""])


def right(number: dict[tuple[int, int], int], x: np.ndarray, y: np.ndarray) -> list[int]:
    return [number[len(x) - 1, j] for j in range(len(y))]


INNER, OUTER, HEIGHT = 150.0, 190.0, 80.0  # mm, for half of the length
MODULUS = 157e3  # MPa


def pipe(depth: float) -> str:
    """The upper half of the pipe with a ring crack so deep."""
    pressure = 17.0  # MPa
    axial = 90.0  # MPa, mean axial stress from the weight of the pipework and the pressure
    constant, exponent = 2 * 8.876e-35 * 3600, 10.18  # per hour, stress in MPa
    x, y = np.linspace(INNER, OUTER, 21), np.linspace(0, HEIGHT, 21)
    force, tip = axial * np.pi * (OUTER**2 - INNER**2), OUTER - depth + 1e-6
    return deck(
        "CAX8R", x, y, lambda r: r > tip, constant, exponent, force,
        pressure=pressure, modulus=MODULUS,
    )  # fmt: skip


DEPTHS = (4, 8, 12, 16)  # mm, of the crack in the four files
DUCTILITY, EXPONENT = 0.026, 0.85
LAW = {
    "growth": 50 * 3 / DUCTILITY / 1000**EXPONENT,  # C* in N/mm h, which is 1/1000 MJ/m2h
    "exponent": EXPONENT,
    "front": 2 * np.pi * (OUTER - DEPTHS[0]),
    "copies": 2,
}


def grown(depth: float) -> float:
    """The cracked area that is added from the first depth on."""
    return np.pi * ((OUTER - DEPTHS[0]) ** 2 - (OUTER - depth) ** 2)


def write(folder: Path) -> list[Path]:
    """Writes the input files, one for each depth."""
    folder.mkdir(parents=True, exist_ok=True)
    paths = [folder / f"pipe_{depth:02d}.inp" for depth in DEPTHS]
    for path, depth in zip(paths, DEPTHS, strict=True):
        path.write_text(pipe(depth), encoding="utf-8")
    return paths


def main(folder: Path) -> None:
    files = zip(write(folder), DEPTHS, strict=True)
    print(
        "uv run calculix_life.py",
        *(f"{path}={grown(depth):.6g}" for path, depth in files),
        *(f"--{name} {value:.5g}" for name, value in LAW.items()),
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))
