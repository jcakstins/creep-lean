"""Extracts data/creep-band.json from the stored results of part-7-bounding-creep-data.

Run from any folder: python3 creep-band.py
"""

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[2] / "series" / "papers" / "part-7-bounding-creep-data" / "paper"
PIPE = {
    "hoop": "hoop strain at the corner",
    "creep": "accumulated creep strain at the corner",
    "remote": "hoop strain far from the branch",
}
SECTION = {
    "strain of the most stressed face": "strain, high side",
    "strain of the least stressed face": "strain, low side",
    "damage of the least stressed fibre": "damage, low side",
}
SHOWN = (1.1, 1.5, 2)
"""The scatter factors of the table for the section."""


def excess(bound: float, found: float) -> str:
    """How far the bound lies above the most adverse material found."""
    percent = 100 * (bound / found - 1)
    if percent < 0.1:
        return "<\u00a00.1\u00a0%"
    return f"{percent:.1f}\u00a0%" if percent < 10 else f"{percent:.0f}\u00a0%"


def optimised(stored: dict) -> dict[tuple[float, str], float]:
    """The bounds for the pipe after the numerical optimisation of the trial solution."""
    return {(r["factor"], r["quantity"]): r["bound"] for r in stored["search"]["rows"]}


def pipe_table() -> dict:
    stored = json.loads((PAPER / "pipe.json").read_text(encoding="utf-8"))
    bound, rows = optimised(stored), stored["bounds"]["rows"]
    lines = [
        [
            quantity.removeprefix("accumulated "),
            f"{r['factor']:g}",
            *(
                excess(b, r["worst material found"])
                for b in (
                    r["bound from one run of CalculiX"],
                    r["bound without a search"],
                    bound[r["factor"], r["quantity"]],
                )
            ),
        ]
        for quantity in PIPE.values()
        for r in rows
        if r["quantity"] == quantity
    ]
    head = [
        "Strain",
        "$\\bandfactor$",
        "One solution",
        "Three steps",
        "Optimised",
    ]
    return {"head": head, "rows": lines}


def pipe() -> dict[str, list[dict[str, float]]]:
    stored = json.loads((PAPER / "pipe.json").read_text(encoding="utf-8"))
    bound = optimised(stored)
    return {
        name: [
            {
                "F": r["factor"],
                "fast": round(r["fast run"] / r["middle run"], 4),
                "found": round(r["worst material found"] / r["middle run"], 4),
                "steps": round(r["bound without a search"] / r["middle run"], 4),
                "bound": round(bound[r["factor"], quantity] / r["middle run"], 4),
            }
            for r in stored["bounds"]["rows"]
            if r["quantity"] == quantity
        ]
        for name, quantity in PIPE.items()
    }


def section(rows: list[dict]) -> dict:
    head = [
        "Quantity",
        "$\\bandfactor$",
        "Highest creep rate",
        "Most adverse",
        "Bound, step 3",
        "Bound, step 4",
    ]
    lines = [
        [
            SECTION[r["quantity"]],
            f"{r['factor']:g}",
            *(f"{r[k] / r['middle run']:.2f}" for k in ("fast run", "worst material found")),
            *(
                f"{r[k] / r['middle run']:.2f} ({excess(r[k], r['worst material found'])})"
                for k in ("bound without a search", "bound")
            ),
        ]
        for r in sorted(rows, key=lambda r: (list(SECTION).index(r["quantity"]), r["factor"]))
        if r["factor"] in SHOWN
    ]
    return {"head": head, "rows": lines}


def yielding(rows: list[dict]) -> dict:
    head = [
        "$\\bandfactor$",
        "Highest yield stress over lowest",
        "Most adverse material found",
        "Bound",
        "Bound above material found",
    ]
    lines = [
        [
            f"{r['factor']:g}",
            f"{r['yield stress, highest over least']:g}",
            f"{r['worst material found'] / r['middle run']:.2f}",
            f"{r['bound'] / r['middle run']:.2f}",
            excess(r["bound"], r["worst material found"]),
        ]
        for r in rows
    ]
    return {"head": head, "rows": lines}


def main():
    results = json.loads((PAPER / "results.json").read_text(encoding="utf-8"))
    tables = {
        "pipe": pipe_table(),
        "section": section(results["one run"]["section of six fibres"]),
        "yielding": yielding(results["real loads"]["heated plate that yields"]),
    }
    text = json.dumps({"pipe": pipe(), "tables": tables}, ensure_ascii=False, separators=(",", ":"))
    (HERE / "creep-band.json").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
