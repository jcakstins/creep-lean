"""Tables and stored values for the chapter on crack growth under varying load, from the stored
results of series/papers/part-6-crack-growth.

From drafts/textbook: python3 data/load-history.py
"""

import json
import math
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
PAPERS = BOOK.parent.parent / "series" / "papers"
DATA = BOOK / "data"


def fixed(value, digits=2, turn=round):
    """A number with `digits` decimals. An upper bound is turned up with math.ceil."""
    scale = 10**digits
    return f"{turn(value * scale - (1e-9 if turn is math.ceil else 0)) / scale:.{digits}f}"


def table(head, rows):
    return {"head": head, "rows": [[str(cell) for cell in row] for row in rows]}


def dwells(study):
    """Growth load of computed dwells over the bound for every creep law."""
    found = study["dwell"]
    q = study["law"]["exponent"]
    by_length = {}
    for row in found["rows"]:
        share = row["full"] / (row["follow_up"] / 2) ** q
        assert share <= 1
        by_length.setdefault(row["hours"], {})[row["follow_up"]] = (row["full_relaxed_to"], share)
    head = [
        "Length of the dwell in h",
        "$\\relaxationratio$ for $\\followup=1$",
        "Part of the bound for $\\followup=1$",
        "$\\relaxationratio$ for $\\followup=3$",
        "Part of the bound for $\\followup=3$",
    ]
    rows = [
        [f"{hours:.0f}", *(fixed(v) for pair in (two[1.0], two[3.0]) for v in pair)]
        for hours, two in sorted(by_length.items())
    ]
    return table(head, rows)


def relaxing_load(factor, primary, hours, start=300, exponent=8.2, coefficient=5.28e-26, q=0.85):
    """Growth load of a dwell with Norton creep and follow-up factor 1. `factor` multiplies the
    creep coefficient, `primary` is the stress that does not relax. With
    s = primary + (start - primary) exp(-v) the time and the growth load are integrals over v."""
    modulus = 3 * 160000 / 2.6

    def rate(stress):
        return factor * coefficient * stress**exponent

    time = load = 0.0
    step = 1e-3
    for i in range(20_000):
        excess = (start - primary) * math.exp(-(i + 0.5) * step)
        stress = primary + excess
        part = step * excess / (modulus * (rate(stress) - rate(primary)))
        part = min(part, hours - time)
        time += part
        load += part * (stress * rate(stress)) ** q
        if time >= hours:
            return load
    return load + (hours - time) * (primary * rate(primary)) ** q


def primary(hours=10_000):
    """Growth loads with and without a primary stress, for three creep coefficients."""
    head = [
        "Creep coefficient relative to the mean",
        "$\\growthload$ without a primary stress",
        "$\\growthload$ with the primary stress 200 MPa",
    ]
    rows = [
        [f"{factor}", *(f"{relaxing_load(factor, p, hours):.3g}" for p in (0, 200))]
        for factor in (1, 10, 100)
    ]
    return table(head, rows)


def worst(study):
    """Greatest growth load of a dwell with Norton creep."""
    limit = study["dwell"]["any_law"]
    head = ["$n$", "$\\worstratio$", "Part of the bound for every creep law"]
    rows = [
        [f"{r['n']:g}", fixed(r["ratio"]), fixed(r["value"] / limit, 2, math.ceil)]
        for r in study["dwell"]["worst"]
    ]
    return table(head, rows)


def driving(study):
    """Driving length of a shallow crack over its depth, by finite elements."""
    head = ["$n$", "$\\drivinglength/\\cracklength$"]
    rows = [[f"{r['n']:g}", fixed(r["factor"], 1)] for r in study["cracks"]["single"]]
    return table(head, rows)


def main():
    (path,) = PAPERS.glob("part-6-*/paper/results.json")
    study = json.loads(path.read_text())
    tables = {
        "dwells": dwells(study),
        "worst": worst(study),
        "driving": driving(study),
        "primary": primary(),
    }
    text = json.dumps({"tables": tables}, ensure_ascii=False, separators=(",", ":"))
    (DATA / "load-history.json").write_text(text + "\n")


if __name__ == "__main__":
    main()
