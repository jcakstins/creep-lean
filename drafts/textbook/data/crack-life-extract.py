"""Extracts the data on the guaranteed life of a body with cracks from the files of
drafts/crack-life-bound.

    uv run data/crack-life-extract.py        writes crack-life-plate.json and crack-life-tests.json

The plate comes from theory.html (finite elements of crack_life.py), its upper bounds from
crack_life.py, the tables from README.md, and the random components from early_creep.py (1000 cases,
some seconds).
"""

import json
import re
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from common.tables import DRAFTS, printed
from crack_life import local, strips
from early_creep import random_case

HERE = Path(__file__).resolve().parent
DRAFT = "crack-life-bound"


def short(values, digits=4):
    return [float(f"{v:.{digits}g}") for v in values]


def number(cell):
    return None if cell == "–" else float(cell)


def table(name, words=0):
    """Rows of a table of README.md. The first `words` columns stay words."""
    _, rows = printed(f"{DRAFT}/README.md", name)
    return [[*row[:words], *map(number, row[words:])] for row in rows]


def plate():
    text = (DRAFTS / DRAFT / "theory.html").read_text(encoding="utf-8")
    data = json.loads(re.search(r"/\* data \*/(.*?)/\* end of data \*/", text, re.DOTALL)[1])
    for n in ("3", "10"):
        cuts = np.array(data["a"])
        data[n]["ligament"] = short(strips(float(n), 0.5, cuts))
        data[n]["local"] = short([local(float(n), 0.5, c, False) for c in cuts])
        data[n]["whole"] = float(f"{strips(float(n), 0.5, 0.0):.5g}")
    return data


def tests():
    with Pool(4) as pool:
        random = np.array(pool.map(random_case, range(1000), 20))
    at = np.linspace(0, 1, 101)
    return {
        "many": table("many", words=1),
        "symmetric": table("symmetric", words=1),
        "plate": table("plate"),
        "early": table("early"),
        "random": {
            "share": short(at),
            "many": short(np.quantile(random[:, 0], at)),
            "three": short(np.quantile(random[:, 1], at)),
        },
    }


if __name__ == "__main__":
    for name, value in {"plate": plate(), "tests": tests()}.items():
        (HERE / f"crack-life-{name}.json").write_text(
            json.dumps(value, ensure_ascii=False), encoding="utf-8"
        )
