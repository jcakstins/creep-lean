"""Data of the graphs on the energy at a crack tip. Four minutes on 4 cores, with numpy, scipy and sympy.

python -B data/crack-tip-energy-extract.py

The curves come from the finite element programs of drafts/crack-tip-energy, on the finer mesh. The other
numbers are read from the tables of its README, so that a graph and a table cannot differ.
"""

import json
import re
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.integrate import quad

HERE = Path(__file__).resolve().parent
DRAFT = HERE.parent.parent / "crack-tip-energy"
sys.path.insert(0, str(DRAFT))
import opening_mode
import tip_numbers

EXPONENTS = (2.0, 2.5, 3.0, 4.0, 6.0, 9.82)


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
        o, res = tip_numbers.solve(n, size, 1e-6, 72)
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


def rows(text, title):
    """rows of the table that follows the title"""
    part = text.split(f"**{title}", 1)[1]
    lines = re.search(r"\n\n((?:\|.*\n)+)", part)[1].strip().split("\n")
    return [[c.strip() for c in x.strip("|").split("|")] for x in lines[2:]]


if __name__ == "__main__":
    text = (DRAFT / "README.md").read_text()
    with Pool(4) as pool:
        cases = [(m, n, s) for m in ("open", "anti") for n in EXPONENTS[::-1] for s in (1.0, 100.0)]
        curves = dict(pool.map(curve, cases, 1))
    table = []
    for mode, title in (("anti", "Table 3"), ("open", "Table 4")):
        for c in rows(text, title):
            table.append(
                {
                    "mode": mode,
                    "n": float(c[0]),
                    "R": float(c[1]),
                    "cells": int(c[2]),
                    "flux": [float(x) for x in c[3:8]],
                    "slope": float(c[8]),
                    "stress": float(c[10]),
                    "limit": float(c[11]),
                    "gap": float(c[12].rstrip(" %")),
                }
            )
    for t in table:  # the curves are those of the tables
        if t["cells"] in (10368, 16200):
            c = curves[f"{t['mode']}-{t['R']:g}-{t['n']:g}"]
            for r, f in zip((1e-1, 1e-2, 1e-3, 1e-4, 1e-5), t["flux"], strict=True):
                here = np.exp(np.interp(np.log(r), np.log(c["r"]), np.log(c["flux"])))
                assert abs(here / f - 1) < 0.01, (t, r, here, f)
    random = [
        {"n": float(c[0]), "s": float(c[1]), "flux": [float(x) for x in c[2:]]}
        for c in rows(text, "Table 1")
    ]
    wake = [[float(x) for x in c[1:]] for c in rows(text, "Table 2")]
    elastic = [[float(x) for x in c[2:]] for c in rows(text, "Table 5")]
    for name, value in (
        ("curves", curves),
        ("family", [[round(q, 2), short(family(q))] for q in np.arange(0.5, 1.951, 0.05)]),
        ("tables", {"cracks": table, "random": random, "wake": wake, "elastic": elastic}),
    ):
        path = HERE / f"crack-tip-energy-{name}.json"
        path.write_text(json.dumps(value, separators=(",", ":")) + "\n")
        print(path.name, path.stat().st_size)
