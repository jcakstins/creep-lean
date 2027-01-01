"""Extracts data/heats.json from the page and the results of drafts/exponent-statistics.

Run from any folder: python3 heats-extract.py
"""

import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRAFT = HERE.parents[1] / "exponent-statistics"
GROUPS = ("2.25Cr, life", "9Cr, life", "12Cr, life", "304 at 593 °C, rate")


def main():
    page = (DRAFT / "theory.html").read_text(encoding="utf-8")
    found = re.search(r'<script type="application/json" id="data">(.*?)</script>', page, re.S)
    groups = json.loads(found[1])["groups"]
    results = json.loads((DRAFT / "results.json").read_text(encoding="utf-8"))
    for name in GROUPS:
        test = results[name]["as planned"]["no d at equal life"]
        groups[name]["test"] = [round(test["ratio"], 1), round(test["limit"], 2)]
    text = json.dumps(groups, ensure_ascii=False, separators=(",", ":"))
    (HERE / "heats.json").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
