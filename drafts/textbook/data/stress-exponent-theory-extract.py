"""Extracts the data of graphs/stress-exponent-theory.js from the drafts:
uv run data/stress-exponent-theory-extract.py"""

import json
from itertools import batched
from pathlib import Path

from common.results import load, rounded
from common.tables import read

HERE = Path(__file__).resolve().parent


def brief(values, form):
    return [rounded(v, form) for v in values]


def write(name, value):
    text = json.dumps(value, separators=(",", ":"), ensure_ascii=False)
    (HERE / f"stress-exponent-theory-{name}.json").write_text(text + "\n", encoding="utf-8")


def simulation():
    """Creep rates with a mobility that is reduced below a strength, and rates without friction."""
    sets = {}
    for r in read("stress-exponent/data/two_speeds.csv"):
        if float(r["step"]) == 1:
            point = [float(r[k]) for k in ("ratio", "rate", "error")]
            sets.setdefault((int(r["slower"]), int(r["cell"])), []).append(point)
    return {
        "source": "stress-exponent/data/two_speeds.csv (time step 1) and "
        "creep-exponent/results/no-friction.json",
        "sets": [{"S": slower, "L": cell, "points": p} for (slower, cell), p in sets.items()],
        "free": [
            [float(stress), *brief(rate, ".3f")]
            for stress, *rate, _, _ in load("creep-exponent/no-friction").rows
        ],
    }


def sums():
    """The exponents of stress, lengths and friction, and their sum."""
    table = load("creep-exponent/sum-rule")
    return {
        "source": "creep-exponent/results/sum-rule.json",
        "columns": list(table.columns)[1::2],
        "rows": {
            name: [list(pair) for pair in batched(brief(values, ".2f"), 2, strict=True)]
            for name, *values in table.rows
        },
    }


if __name__ == "__main__":
    write("simulation", simulation())
    write("sums", sums())
