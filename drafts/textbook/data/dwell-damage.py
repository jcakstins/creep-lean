"""Tables and measured values for the chapter on the damage of a relaxation dwell, from the stored
results of series/papers/part-1-elastic-follow-up.

From drafts/textbook: python3 data/dwell-damage.py

It writes data/dwell-damage.json (tables) and data/dwell-damage-tests.json (points of a graph) and
calculates nothing new. A bound is rounded up, and every other number to the nearest digit.
"""

import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPERS = HERE.parents[2] / "series" / "papers"


def fixed(value, digits, way=round):
    """`value` with `digits` decimals. `way` is round or math.ceil."""
    return f"{way(value * 10**digits) / 10**digits:.{digits}f}"


def table(head, rows, text=False):
    return {"head": head, "rows": rows} | ({"text": True} if text else {})


def bounds(study):
    """Norton creep, a dwell of 1500 h and a follow-up factor of 3."""
    rows = [
        r
        for r in study["master_curve"]["bound"]["rows"]
        if (r["model"], r["hours"], r["follow_up"]) == ("Norton creep", 1500.0, 3.0)
    ]
    head = [
        "Stress at the start in MPa",
        "Damage, mean creep coefficient",
        "Greatest damage of 21 creep coefficients",
        "Bound",
        "Lower-shelf estimate",
    ]
    return table(
        head,
        [
            [
                fixed(r["start_stress"], 0),
                fixed(r["mean_law_damage"], 4),
                fixed(r["largest_damage"], 3),
                fixed(r["bound"], 3, math.ceil),
                fixed(r["lower_shelf_estimate"], 3, math.ceil),
            ]
            for r in rows
        ],
    )


def exponents(study):
    names = ("n", "\\ductilityrate", "\\ductilitystress", "\\worstratio", "\\mastermaximum")
    rows = [
        [
            f"{r['creep_exponent']:g}",
            f"{r['rate_exponent']:g}",
            f"{r['stress_exponent']:g}",
            fixed(r["worst_relaxation_ratio"], 3),
            fixed(r["peak"], 3, math.ceil),
        ]
        for r in study["master_curve"]["exponents"]
    ]
    return table([f"${name}$" for name in names], rows)


def relaxation(study):
    tests = []
    for group in ("relaxation_tests", "follow_up_tests"):
        for r in study[group]["rows"]:
            tests.append(
                {
                    "T": r.get("temperature", 550),
                    "Z": r.get("follow_up", 1),
                    "start": r["start_stress"],
                    "hours": r["hours"],
                    "measured": r["measured_end_stress"],
                    "full": round(r["model_end_stress"], 1),
                    "norton": round(r["secondary_creep_only_end_stress"], 1),
                }
            )
    return tests


def difference(study):
    """Effect of the follow-up factor on the stress after 1000 h, measured and calculated."""
    found = study["follow_up_tests"]["effect_at_1000_h"]
    low, high = found["follow_ups"]
    head = [
        "Stress at the start in MPa",
        "Measured difference in MPa",
        "Calculated difference in MPa",
    ]
    rows = [
        [
            fixed(r["start_stress"], 0),
            fixed(r["measured_difference"], 0),
            fixed(r["model_difference"], 0),
        ]
        for r in found["rows"]
    ]
    assert (low, high) == (1.2, 21.0)  # the text of the page names these factors
    return table(head, rows)


def main():
    (path,) = PAPERS.glob("part-1-*/paper/results.json")
    study = json.loads(path.read_text())
    tables = {
        "bound": bounds(study),
        "exponents": exponents(study),
        "difference": difference(study),
    }
    for name, content in (
        ("dwell-damage", {"tables": tables}),
        ("dwell-damage-tests", relaxation(study)),
    ):
        text = json.dumps(content, ensure_ascii=False, separators=(",", ":"))
        (HERE / f"{name}.json").write_text(text + "\n")


if __name__ == "__main__":
    main()
