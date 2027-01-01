"""Extracts the data on the guaranteed life of a body with cracks from the files of drafts/crack-life-bound.

    python -B crack-life-extract.py        writes crack-life-plate.json and crack-life-tests.json

The plate comes from theory.html (finite elements of crack_life.py), its upper bounds from crack_life.py, the
tables from README.md, and the random components from early_creep.py (1000 cases, some seconds).
"""

import json
import re
import sys
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRAFT = HERE.parents[1] / "crack-life-bound"
sys.path.insert(0, str(DRAFT))
import numpy as np
from crack_life import local, strips
from early_creep import random_case

README = (DRAFT / "README.md").read_text(encoding="utf-8")


def short(values, digits=4):
    return [float(f"{v:.{digits}g}") for v in values]


def table(name):
    lines = re.search(rf"<!-- {name} -->\n(.*?)\n<!--", README, re.DOTALL)[1].splitlines()
    return [[c.strip().replace("\\", "") for c in x.strip("|").split("|")] for x in lines[2:]]


def plate():
    text = (DRAFT / "theory.html").read_text(encoding="utf-8")
    data = json.loads(re.search(r"/\* data \*/(.*?)/\* end of data \*/", text, re.DOTALL)[1])
    for n in ("3", "10"):
        cuts = np.array(data["a"])
        data[n]["ligament"] = short(strips(float(n), 0.5, cuts))
        data[n]["local"] = short([local(float(n), 0.5, c, False) for c in cuts])
        data[n]["whole"] = float(f"{strips(float(n), 0.5, 0.0):.5g}")
    return data


def tests():
    number = lambda c: None if c == "–" else float(c)
    with Pool(4) as pool:
        random = np.array(pool.map(random_case, range(1000), 20))
    at = np.linspace(0, 1, 101)
    return {
        "many": [[r[0], *map(number, r[1:])] for r in table("many")],
        "symmetric": [[r[0], *map(number, r[1:])] for r in table("symmetric")],
        "plate": [[*map(number, r)] for r in table("plate")],
        "early": [[*map(number, r)] for r in table("early")],
        "random": {"share": short(at), "many": short(np.quantile(random[:, 0], at)), "three": short(np.quantile(random[:, 1], at))},
    }


if __name__ == "__main__":
    for name, value in {"plate": plate(), "tests": tests()}.items():
        (HERE / f"crack-life-{name}.json").write_text(json.dumps(value, ensure_ascii=False), encoding="utf-8")
