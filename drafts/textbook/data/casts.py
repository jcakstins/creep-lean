"""Extracts data/casts.json from the stored results of part-9-probabilistic-creep.

Run from any folder: python3 casts.py
"""

import csv
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
PART = HERE.parents[2] / "series" / "papers" / "part-9-probabilistic-creep"
NAME = {
    "constant stress": ["bar", "Bar under constant stress", "120 MPa"],
    "tube wall": ["tube", "Bore of a tube under internal pressure", "75 MPa, internal pressure"],
    "plate with a hole": ["plate", "Edge of a hole in a plate", "70 MPa, tension"],
    "held bar": ["held", "Bar held at constant length", "200 MPa, initial stress"],
}
MISPRINT = "807"
"""The cast with a misprint in one of its factors, which the source of the results leaves out."""


def two(value: float) -> str:
    """Two figures, with a comma from 10,000."""
    if value >= 100:
        digits = len(str(int(value))) - 2
        value = round(value / 10**digits) * 10**digits
        return f"{value:,}" if value >= 10000 else str(value)
    return f"{value:.2g}" if value < 1 else f"{value:.1f}" if value < 10 else f"{value:.0f}"


def percent(share: float) -> str:
    return "0" if share == 0 else f"{100 * share:.2f}" if share < 0.01 else two(100 * share)


def curves(results: dict) -> dict:
    """Stress over reference stress, damage, weight of life and scatter on one grid of times."""
    found = {}
    for name, (key, *_) in NAME.items():
        c = results["components"][name]
        found[key] = {
            "hours": round(c["redistribution time"], 3),
            "stress": [round(x, 4) for x in c["stress"]],
            "damage": [float(f"{x:.5g}") for x in c["history"]],
            "weight": [round(x, 4) for x in c["weights"]],
            "scatter": [round(x, 4) for x in c["deviations"]],
        }
    return found


def casts() -> list[list[float]]:
    """Life ratio and creep rate ratio of each cast."""
    path = PART / "numerics" / "src" / "part9" / "data" / "laws.csv"
    with path.open(encoding="utf-8") as file:
        return [
            [float(r["life"]), float(r["rate"])]
            for r in csv.DictReader(file)
            if r["cast"] != MISPRINT
        ]


def components(results: dict) -> dict:
    head = [
        "Component",
        "Load",
        "Reference stress (MPa)",
        "$\\tred$ (h)",
        "Stress at the start, over the reference stress",
        "Stress at $10\\,\\tred$, over the reference stress",
        "Damage of the reference material at $\\tred$",
    ]
    rows = [
        [
            title,
            load,
            f"{c['reference stress']:.0f}",
            two(c["redistribution time"]),
            f"{c['first stress']:.2f}",
            f"{c['stress'][-1]:.2f}",
            f"{c['damage']:.2g}",
        ]
        for name, (_, title, load) in NAME.items()
        for c in [results["components"][name]]
    ]
    return {"head": head, "rows": rows}


def scatter(results: dict) -> dict:
    head = [
        "Component",
        "$t/\\tred$",
        "$\\lifeweight$",
        "18 casts",
        "Power of time",
        "Upper limit",
    ]
    rows = [
        [
            NAME[name][1],
            f"{r['relative time']:g}",
            f"{r['weight of life']:.2f}",
            f"{r['deviation']:.2f}",
            f"{r['from the weights']:.2f}",
            f"{r['limit']:.2f}",
        ]
        for name, rows in results["scatter of casts"].items()
        for r in rows
    ]
    return {"head": head, "rows": rows}


def links(results: dict) -> dict:
    head = [
        "Component",
        "Time (h)",
        "Damage of the reference material",
        "Measured pairs (%)",
        "Independent (%)",
        "Least favourable (%)",
    ]
    rows = [
        [
            NAME[name][1],
            f"{r['time']:,.0f}" if r["time"] >= 10000 else f"{r['time']:.0f}",
            f"{r['damage of the reference']:.2g}",
            *(percent(r[k]) for k in ("own link", "no link", "worst link")),
        ]
        for name, rows in results["links"].items()
        for r in rows
        if name != "held bar"
    ]
    return {"head": head, "rows": rows}


def outwards(value: float, rounding) -> str:
    """Limit of an interval with two figures. The printed interval is not narrower."""
    step = 10 ** (math.floor(math.log10(value)) - 1)
    return two(rounding(value / step) * step)


def holds(results: dict) -> dict:
    head = [
        "Other cast",
        "Hold (min)",
        "Measured ratio",
        "95 % interval",
        "From the lives",
        "From the ductilities",
    ]
    rows = [
        [
            r["cast"],
            f"{r['hold']:g}",
            two(r["damage ratio"]),
            outwards(r["from"], math.floor)
            + (f" to {outwards(r['to'], math.ceil)}" if r["to"] else ", no upper end"),
            two(r["ratio of lives"]),
            two(r["ratio of ductilities"]),
        ]
        for r in sorted(results["tests"]["holds"], key=lambda r: (r["cast"], r["hold"]))
    ]
    return {"head": head, "rows": rows}


def main():
    results = json.loads((PART / "paper" / "results.json").read_text(encoding="utf-8"))
    times = results["components"]["tube wall"]["relative times"]
    tables = {
        "components": components(results),
        "scatter": scatter(results),
        "links": links(results),
        "holds": holds(results),
    }
    data = {
        "times": [float(f"{t:.6g}") for t in times],
        "curves": curves(results),
        "casts": casts(),
        "tables": tables,
    }
    text = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    (HERE / "casts.json").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
