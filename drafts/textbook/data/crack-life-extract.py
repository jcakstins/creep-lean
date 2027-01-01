"""Data of the graphs on the guaranteed life of a body with cracks, from drafts/crack-life-bound.

    uv run data/crack-life-extract.py        writes crack-life-plate.json and crack-life-tests.json

The plate and the tables come from the result files, the upper bounds of the plate from
crack_life.py, and the random components from early_creep.py (1000 cases, some seconds).
"""

import json
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from calculix_life import down
from common.results import load, rounded
from crack_life import growing_crack, local, strips
from early_creep import random_case

HERE = Path(__file__).resolve().parent


def short(values):
    return [rounded(v, ".4g") for v in values]


def brief(name):
    """The rows of a result with two decimals."""
    return [
        [c if c is None or isinstance(c, str) else rounded(c, ".2f") for c in row]
        for row in load(f"crack-life-bound/{name}").rows
    ]


def files():
    """Least times from the files of CalculiX, never rounded up, and two lives with their ratios."""
    return [
        [float(n), float(lengths), float(down(least))]
        + [rounded(v, form) for v, form in zip(lives, (".4f", ".2f") * 2, strict=True)]
        for n, lengths, least, *lives in load("crack-life-bound/least-time-plate").rows
    ]


def plate():
    data = growing_crack()
    for n in ("3", "10"):
        cuts = np.array(data["a"])
        data[n]["ligament"] = short(strips(float(n), 0.5, cuts))
        data[n]["local"] = short([local(float(n), 0.5, c, False) for c in cuts])
        data[n]["whole"] = rounded(strips(float(n), 0.5, 0.0), ".5g")
    return data


def tests():
    with Pool(4) as pool:
        random = np.array(pool.map(random_case, range(1000), 20))
    at = np.linspace(0, 1, 101)
    return {
        "many": brief("several-cracks"),
        "symmetric": brief("two-equal-tips"),
        "plate": files(),
        "early": brief("early-creep-plate"),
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
