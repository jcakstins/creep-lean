"""Tables and measured values for the chapter on the damage of a relaxation dwell, from the stored
results of series/papers/part-1-elastic-follow-up.

From drafts/textbook: python3 data/dwell-damage.py

It writes data/dwell-damage.json (tables) and data/dwell-damage-tests.json (points of a graph). Two
tables are calculated here: a follow-up factor that varies, and a dwell with a primary stress. All
other numbers are stored results. A bound is rounded up, every other number to the nearest digit.
"""

import json
import math
from itertools import pairwise
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPERS = HERE.parents[2] / "series" / "papers"


# the example of the chapter: Type 316H steel at 550 °C, in MPa and h
MODULUS, NORTON, EXPONENT, START, HOURS = 184.6e3, 5.28e-26, 8.2, 300.0, 1500.0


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


def dwell(factor, ductility, primary=0.0, scale=1.0, steps=20_000):
    """Stress at the end and damage of a dwell, by the Runge-Kutta method in steps of equal ratio.
    `factor(t)` is the follow-up factor and `ductility(rate)` a function of the creep rate."""

    def creep(stress):
        return scale * NORTON * stress**EXPONENT

    def slopes(t, stress):
        rate = creep(stress)
        return -MODULUS / factor(t) * (rate - creep(primary)), rate / ductility(rate)

    first = 1e-6
    times = [0.0] + [first * (HOURS / first) ** (i / steps) for i in range(steps + 1)]
    stress, damage = START, 0.0
    for t, after in pairwise(times):
        h = after - t
        a = slopes(t, stress)
        b = slopes(t + h / 2, stress + h / 2 * a[0])
        c = slopes(t + h / 2, stress + h / 2 * b[0])
        d = slopes(after, stress + h * c[0])
        stress += h / 6 * (a[0] + 2 * b[0] + 2 * c[0] + d[0])
        damage += h / 6 * (a[1] + 2 * b[1] + 2 * c[1] + d[1])
    return stress, damage


def variable():
    """A damage rate that decreases with the stress between the shelves."""
    factors = (
        ("3", lambda t: 3.0),
        ("20", lambda t: 20.0),
        ("$6+2\\sin(t/100\\,\\mathrm{h})$", lambda t: 6 + 2 * math.sin(t / 100)),
    )
    rows = []
    for name, factor in factors:
        stress, damage = dwell(
            factor, lambda rate: min(0.40, max(0.023, 0.023 * (rate / 1e-6) ** 2))
        )
        rows.append([name, fixed(stress, 0), fixed(damage, 4)])
    return table(["Follow-up factor", "Stress at the end in MPa", "Damage"], rows)


def primary():
    """The dwell of the example, with and without a primary stress of 150 MPa."""
    rows = []
    for scale in (1, 6, 100):
        found = [
            dwell(lambda t: 3.0, lambda rate: 0.023 * (rate / 1.08e-5) ** 0.28, held, scale)[1]
            for held in (0.0, 150.0)
        ]
        rows.append([f"{scale}"] + [fixed(damage, 3) for damage in found])
    head = [
        "Creep coefficient relative to the mean",
        "Damage without a primary stress",
        "Damage with a primary stress of 150 MPa",
    ]
    return table(head, rows)


def main():
    (path,) = PAPERS.glob("part-1-*/paper/results.json")
    study = json.loads(path.read_text())
    tables = {
        "bound": bounds(study),
        "exponents": exponents(study),
        "difference": difference(study),
        "variable": variable(),
        "primary": primary(),
    }
    for name, content in (
        ("dwell-damage", {"tables": tables}),
        ("dwell-damage-tests", relaxation(study)),
    ):
        text = json.dumps(content, ensure_ascii=False, separators=(",", ":"))
        (HERE / f"{name}.json").write_text(text + "\n")


if __name__ == "__main__":
    main()
