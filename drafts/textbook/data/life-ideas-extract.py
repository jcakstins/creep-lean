"""Data of the graphs on two cracks in a plate and on an increase of the load, from crack_life.py of
drafts/crack-life-bound and open-load-increase.py of this folder.

    uv run data/life-ideas-extract.py             writes life-ideas.json, in about an hour
    uv run data/life-ideas-extract.py growth      calculates only one of its three parts anew:
                                                  growth, arrangements or increase

The plate has the width and length 1, n = 3, and the two cracks "two of unequal length" of
crack_life.py. `growth` is their growth by v = C*^q. `arrangements` are the creep powers after
growth of the same two cracks in all ways in which each tip moves by multiples of 0.02.
"""

import importlib
import json
import sys
from itertools import product
from pathlib import Path

import crack_life
import numpy as np
from common.results import rounded

STORE = Path(__file__).resolve().parent / "life-ideas.json"
N, HEIGHT, NAME = 3.0, 0.5, "two of unequal length"
START = crack_life.CASES[NAME][0]  # in hundredths of the width
UNIT, MOST = 2, 30  # steps and greatest sum of the growth, in hundredths
MOMENTS = (0.01, 0.02, 0.03, 0.05, 0.1, 0.2, 0.3, 0.5, 1.0, 2.0, 3.0)


def short(values, form=".4g"):
    return [rounded(float(v), form) for v in values]


class Recorded(crack_life.Plate):
    """A plate that remembers at which nodes its tips were at each step."""

    def __init__(self, *args):
        super().__init__(*args)
        self.tips, self.now = [], []
        seen.append(self)

    def load(self, low, high):
        self.now = []
        self.tips.append(self.now)
        return super().load(low, high)

    def release(self, node, *args):
        self.now.append(node / self.nx)
        return super().release(node, *args)


seen = []


def growth(nx=200, states=40):
    """Grown area, creep power, released part and jumps of `states` states between the start
    and the end, and the places of the tips, with `nx` elements across the width."""
    crack_life.Plate = Recorded
    low = [(a * nx // 100, b * nx // 100) for a, b in START]
    rows, tips = crack_life.grow(N, HEIGHT, low, [], nx), seen[-1].tips
    every = np.unique(np.linspace(0, len(rows) - 1, states).round().astype(int))
    joined = np.flatnonzero(np.diff(rows[:, 6]) > 0)  # the state before and after two cracks join
    keep = np.unique([*every, *joined, *(joined + 1)])
    return {
        "elements": nx,
        "area": short(rows[keep, 1]),
        "power": short(rows[keep, 3]),
        "released": short(rows[keep, 4]),
        "jumps": short(rows[keep, 6]),
        "tips": [short(sorted(tips[k]), ".3g") for k in keep],
    }


def moved(least):
    """The cracks after each growth of the four tips, with the growth, in hundredths. `least` is the
    smallest ligament between two cracks or between a crack and the edge."""
    (a, b), (c, d) = START
    room = c - b
    for p, q, r, s in product(range(0, MOST + 1, UNIT), repeat=4):
        together = q + r == room
        if p + q + r + s > MOST or (q + r > room - least and not together) or (together and q):
            continue
        if 0 < a - p < least or a < p or 100 - least < d + s:
            continue
        cracks = [(a - p, d + s)] if together else [(a - p, b + q), (c - r, d + s)]
        yield p + q + r + s, cracks


def arrangements(nx=200):
    """All arrangements by their grown area, each with its creep power and the places of its tips
    in hundredths. With 200 elements the smallest ligament has as many as the program needs."""
    found, plate, start = {}, crack_life.Plate(N, HEIGHT, nx), None
    for area, cracks in moved(100 * crack_life.LEAST / nx):
        whole = np.ones(nx + 1, bool)
        for a, b in cracks:
            whole[a * nx // 100 + (a > 0) : b * nx // 100] = False
        plate.u = start  # of the cracks before the growth, so that no crack has to close again
        power = 2 * HEIGHT * plate.load(whole, np.ones(nx + 1, bool)) ** -N / (N + 1)
        start = plate.u if start is None else start
        assert power <= crack_life.strips(N, HEIGHT, sum(b - a for a, b in cracks) / 100)
        found.setdefault(area, []).append((power, [x for c in cracks for x in c]))
    return [
        {"area": area / 100, "states": [[*short([p]), *tips] for p, tips in sorted(all_)]}
        for area, all_ in sorted(found.items())
    ]


def increase():
    """C(t) at the times MOMENTS after a first loading and after an increase of the load."""
    program = importlib.import_module("open-load-increase")
    program.TIMES = MOMENTS
    values = program.calculate(program.FINE)[:, :, 1].reshape(len(program.LOADS), -1, len(MOMENTS))
    return {"time": MOMENTS, "values": [[short(v, ".6g") for v in body] for body in values]}


PARTS = {
    "growth": growth,
    "arrangements": arrangements,
    "increase": increase,
}


def main(names):
    found = json.loads(STORE.read_text(encoding="utf-8")) if STORE.exists() else {}
    for name in names or PARTS:
        found[name] = PARTS[name]()
        STORE.write_text(json.dumps(found, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main(sys.argv[1:])
