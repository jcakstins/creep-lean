"""Data of the graphs on the energy at a crack tip. Four minutes on 4 cores, with numpy, scipy and
sympy.

uv run data/crack-tip-energy-extract.py

The curves come from the finite element programs of drafts/crack-tip-energy, on the finer mesh. The
other numbers are read from the tables of its README, so that a graph and a table cannot differ.
"""

import json
from multiprocessing import Pool
from pathlib import Path

import numpy as np
import opening_mode
import tip_numbers
from common.tables import printed
from scipy.integrate import quad

HERE = Path(__file__).resolve().parent
README = "crack-tip-energy/README.md"
RADII = (1e-1, 1e-2, 1e-3, 1e-4, 1e-5)  # columns of the flux in Tables 3 and 4
ANTI = 72  # cells along the radius in anti-plane shear, the finer mesh of tip_numbers.py
FINE = {"anti": 2 * ANTI**2, "open": 2 * opening_mode.MESHES[-1] ** 2}  # all cells


def short(x):
    return float(f"{x:.4g}")


def thin(o, top):
    """radius, flux and dissipation inside, at 5 radii for each factor of ten"""
    low = np.ceil(5 * np.log10(o[0, 0])) / 5
    grid = 10 ** np.arange(max(low, -5.4), np.log10(top) + 1e-9, 0.2)
    at = [np.exp(np.interp(np.log(grid), np.log(o[:, 0]), np.log(np.abs(o[:, k])))) for k in (1, 2)]
    return {
        "r": [short(x) for x in grid],
        "flux": [short(x) for x in at[0]],
        "inside": [short(x) for x in at[1]],
    }


def curve(case):
    mode, n, size = case
    if mode == "anti":
        o, res = tip_numbers.solve(n, size, 1e-6, ANTI)
        assert res < 1e-5
        supply = o[-1, 1]
    else:
        last = None
        for m in (4.0, 6.0):  # as in opening_mode.crack_case
            if m < n:
                last, _ = opening_mode.solve(m, size, 1e-6, 45, last)
        for nx in opening_mode.MESHES:
            last, o = opening_mode.solve(n, size, 1e-6, nx, last)
        supply = None
    out = thin(o, size / 2)
    if supply:
        out["supply"] = short(supply)
    return f"{mode}-{size:g}-{n:g}", out


def family(q):
    """C(q) of section 2.1: 2 int_0^pi sin(t/2) sin^(1-q) t int_0^t sin^(q-2) f sin(f/2) df dt"""

    def inner(t):  # f = t u^(1/q) takes the singular point away
        def g(u):
            f = t * u ** (1 / q)
            return np.sin(f) ** (q - 2) * np.sin(f / 2) * t / q * u ** (1 / q - 1)

        return quad(g, 0, 1, limit=200)[0]

    def outer(u):  # t = pi - pi u^(1/(2-q))
        d = np.pi * u ** (1 / (2 - q))
        return np.cos(d / 2) * np.sin(d) ** (1 - q) * inner(np.pi - d) * d / u / (2 - q)

    return 2 * quad(outer, 1e-9, 1, limit=200, epsrel=1e-7)[0]


def numbers(cells):
    return [float(c) for c in cells]


def cracks():
    """Tables 3 and 4: one entry for each exponent, size of the body and mesh."""
    found = []
    for mode, name, title in (("anti", "numbers", "Table 3"), ("open", "opening mode", "Table 4")):
        for n, size, cells, *row in printed(README, name, f"**{title}")[1]:
            slope, _, stress, limit, gap = row[len(RADII) :]
            found.append(
                {
                    "mode": mode,
                    "n": float(n),
                    "R": float(size),
                    "cells": int(cells),
                    "flux": numbers(row[: len(RADII)]),
                    "slope": float(slope),
                    "stress": float(stress),
                    "limit": float(limit),
                    "gap": float(gap.rstrip(" %")),
                }
            )
    return found


def compare(table, curves):
    """The curves are those of the tables."""
    for t in table:
        if t["cells"] != FINE[t["mode"]]:
            continue
        c = curves[f"{t['mode']}-{t['R']:g}-{t['n']:g}"]
        here = np.exp(np.interp(np.log(RADII), np.log(c["r"]), np.log(c["flux"])))
        assert np.abs(here / t["flux"] - 1).max() < 0.01, (t, here)


def main():
    exponents = opening_mode.EXPONENTS[::-1]
    cases = [
        (mode, n, size) for mode in ("open", "anti") for n in exponents for size in (1.0, 100.0)
    ]
    with Pool(4) as pool:
        curves = dict(pool.map(curve, cases, 1))
    tables = {
        "cracks": cracks(),
        "random": [
            {"n": float(n), "s": float(s), "flux": numbers(flux)}
            for n, s, *flux in printed(README, "numbers", "**Table 1")[1]
        ],
        "wake": [numbers(row[1:]) for row in printed(README, "numbers", "**Table 2")[1]],
        "elastic": [numbers(row[2:]) for row in printed(README, "opening mode", "**Table 5")[1]],
    }
    compare(tables["cracks"], curves)
    powers = [[round(q, 2), short(family(q))] for q in np.arange(0.5, 1.951, 0.05)]
    for name, value in {"curves": curves, "family": powers, "tables": tables}.items():
        path = HERE / f"crack-tip-energy-{name}.json"
        path.write_text(json.dumps(value, separators=(",", ":")) + "\n")
        print(path.name, path.stat().st_size)


if __name__ == "__main__":
    main()
