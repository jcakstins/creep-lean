"""Puts the numbers into theory.html. They come from compare.py, data and README.md.

Run `compare.py --write`, `changes.py --write` and `two_speeds.py --write` first.

    python theory.py --write
"""

from __future__ import annotations

import csv
import html
import json
import math
import re
import sys
from pathlib import Path

import changes
import compare
import numpy as np

HERE = Path(__file__).parent


def digits(v: float) -> float:
    return float(f"{v:.3g}")


def scores(t, s, y) -> list[int]:
    """AICc of the descriptions (i) to (v) of Grade 91 above the lowest of them."""
    found = compare.describe(t, s, y, "ferrite")
    values = [*found["scores"], compare.softened(t, s, y)[0] - found["single"]]
    return [round(v - min(values)) for v in values]


def data() -> dict:
    products = {}
    for product, (t, s, y) in compare.grade91().items():
        found = compare.describe(t, s, y, "ferrite", (3,))
        products[product] = {
            "tests": [
                [round(a - compare.KELVIN), round(b), digits(math.exp(c))]
                for a, b, c in zip(t, s, y, strict=True)
            ],
            "range": [float(v) for v in found["range"]],
            "modulus": digits(found["modulus"]),
            "scores": scores(t, s, y),
        }
    speeds: dict[str, list] = {}
    with (HERE / "data/two_speeds.csv").open(encoding="utf-8") as file:
        for row in csv.DictReader(file):
            if row["slower"] == "100" and float(row["step"]) == 1:
                speeds.setdefault(row["cell"], []).append([float(row["ratio"]), float(row["rate"])])
    pairs = [
        [
            f"{r['key'][3]}, {r['a'] - compare.KELVIN:.0f}/{r['b'] - compare.KELVIN:.0f} °C",
            round(float(r["n"]), 2),
            round(float(r["q"]), 1),
            digits(r["modulus"]),
        ]
        for r in compare.pairs()[0]
    ]
    ranges = [
        [
            r["material"],
            digits(r["theta"]),
            None if math.isnan(r["modulus"]) else digits(r["modulus"]),
        ]
        for r in compare.ranges()
    ]
    return {"products": products, "speeds": speeds, "pairs": pairs, "ranges": ranges} | history()


def history() -> dict:
    """Tests with increments of stress, and ratios after a previous exposure of heat 30394."""
    steps: dict[str, list] = {}
    for (t, s), r in changes.specimens().items():
        if t > 650:
            steps.setdefault(f"{t:.0f}", []).append([round(s), digits(r["rate"]), digits(r["n"])])
    fits = {p: changes.Softening(*v) for p, v in compare.grade91().items()}
    tube = fits["tube"]
    groups: dict[tuple, list] = {}
    for heat, aged, hours, celsius, stress, ratio, *_, bound in changes.exposures(fits)[1]:
        if heat == "30394" and aged == celsius:
            groups.setdefault((aged, hours), []).append([round(stress), digits(ratio), int(bound)])
    aged = []
    for (t, h), points in groups.items():
        k, stresses = t + compare.KELVIN, [s for s, *_ in points]
        curve = [
            [round(s, 1), digits(tube.factor(k, s, (k, h), changes.HOURS[1]))]
            for s in np.geomspace(min(stresses), max(stresses), 9)
        ]
        aged.append({"name": f"{h:,} h at {t} °C", "points": points, "curve": curve})
    return {"steps": steps, "aged": aged, "error": digits(math.sqrt(2) * tube.scatter)}


def verdicts() -> str:
    """Tables 10 and 14 of README.md in HTML, without the label of each criterion."""
    page = (HERE / "README.md").read_text(encoding="utf-8").replace("[9]", "Hayakawa et al.")
    first, second = (
        re.search(rf"<!-- {key} -->\n(.*?)\n<!--", page, re.DOTALL)[1].splitlines()
        for key in ("verdict", "criteria")
    )
    lines = first + second[2:]
    rows = [
        [
            html.escape(c.strip().replace("**", "")).replace("θ_μ", "θ<sub>μ</sub>")
            for c in x.strip("|").split("|")
        ]
        for x in lines
    ]
    head = "".join(f"<th>{c}</th>" for c in rows[0][1:])
    body = "\n".join("<tr>" + "".join(f"<td>{c}</td>" for c in r[1:]) + "</tr>" for r in rows[2:])
    return f"<table class=stack><thead><tr>{head}</tr></thead><tbody>\n{body}\n</tbody></table>"


def main() -> None:
    page = (HERE / "theory.html").read_text(encoding="utf-8")
    parts = {
        ("/* data */", "/* end of data */"): json.dumps(data(), ensure_ascii=False),
        ("<!-- verdict -->", "<!-- end of verdict -->"): verdicts(),
    }
    for (first, last), text in parts.items():
        pattern = re.escape(first) + r"\n.*?" + re.escape(last)
        page, count = re.subn(
            pattern, lambda _, a=first, b=last, t=text: f"{a}\n{t}\n{b}", page, flags=re.DOTALL
        )
        if count != 1:
            raise SystemExit(f"theory.html has no place for {first}")
    if "--write" in sys.argv:
        (HERE / "theory.html").write_text(page, encoding="utf-8")


if __name__ == "__main__":
    main()
