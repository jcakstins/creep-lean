"""Puts the numbers into theory.html. They come from compare.py, data and README.md.

Run `compare.py --write` and `two_speeds.py --write` first.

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

import compare
import numpy as np

HERE = Path(__file__).parent


def digits(v: float) -> float:
    return float(f"{v:.3g}")


def data() -> dict:
    kelvin = 593 + compare.KELVIN
    natural = {s: compare.natural(s, kelvin) for s in np.geomspace(65, 260, 21).tolist()}
    iron = [[digits(s), digits(compare.iron(s, kelvin) / r)] for s, r in natural.items()]
    casts = {
        cast: [[s, digits(math.exp(r) / 3.6e5 / compare.natural(s, kelvin))] for s, r in points]
        for cast, points in compare.low_points().items()
    }
    speeds: dict[str, list] = {}
    with (HERE / "data/two_speeds.csv").open(encoding="utf-8") as file:
        for row in csv.DictReader(file):
            speeds.setdefault(row["slower"], []).append([float(row["ratio"]), float(row["rate"])])
    ranges = [
        [
            r["material"],
            round(r["theta"]),
            None if math.isnan(r["modulus"]) else digits(r["modulus"]),
        ]
        for r in compare.ranges()
    ]
    return {"iron": iron, "casts": casts, "speeds": speeds, "ranges": ranges}


def verdicts() -> str:
    """Table 1 of README.md in HTML."""
    page = (HERE / "README.md").read_text(encoding="utf-8")
    lines = re.search(r"<!-- verdict -->\n(.*?)\n<!--", page, re.DOTALL)[1].splitlines()
    rows = [
        [html.escape(c.strip().replace("**", "")) for c in x.strip("|").split("|")] for x in lines
    ]
    for row in rows:
        row[2] = row[2].replace(" The strength&#x27;s θ: Table 10", "")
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
