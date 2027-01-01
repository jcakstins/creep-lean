"""Extracts the data of graphs/stress-exponent-theory.js from the drafts:
uv run data/stress-exponent-theory-extract.py"""

import json
from pathlib import Path

from common.tables import printed, read

HERE = Path(__file__).resolve().parent
README = "creep-exponent/README.md"


def pair(cell):
    """Value and standard error."""
    return [float(v) for v in cell.split(" ± ")]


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
    _, rows = printed(README, "free")
    return {
        "source": "stress-exponent/data/two_speeds.csv (time step 1) and Table 3 of "
        "creep-exponent/README.md",
        "sets": [{"S": slower, "L": cell, "points": p} for (slower, cell), p in sets.items()],
        "free": [[float(stress), *pair(rate)] for stress, rate, _ in rows],
    }


def sums():
    """The exponents of stress, lengths and friction, and their sum."""
    head, rows = printed(README, "sum")
    return {
        "source": "Table 1 of creep-exponent/README.md",
        "columns": head[1:],
        "rows": {name: [pair(cell) for cell in cells] for name, *cells in rows},
    }


if __name__ == "__main__":
    write("simulation", simulation())
    write("sums", sums())
