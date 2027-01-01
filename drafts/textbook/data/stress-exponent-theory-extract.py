"""Extracts the data of graphs/stress-exponent-theory.js from the drafts: python3 data/stress-exponent-theory-extract.py"""
import csv
import json
import re
from pathlib import Path
OUT = Path(__file__).resolve().parent
D = OUT.parents[1]
sets = {}
for r in csv.DictReader((D / "stress-exponent/data/two_speeds.csv").open()):
    if float(r["step"]) == 1:
        sets.setdefault((int(r["slower"]), int(r["cell"])), []).append([float(r["ratio"]), float(r["rate"]), float(r["error"])])
page = (D / "creep-exponent/README.md").read_text()
def table(name):
    t = re.search(rf"<!-- {name} -->\n(.*?)\n<!-- end", page, re.S)[1].splitlines()
    return [[c.strip().strip("*") for c in l.strip("|").split("|")] for l in t]
pair = lambda c: [float(v) for v in c.split(" ± ")]
free = [[float(r[0]), *pair(r[1])] for r in table("free")[2:]]
(OUT / "stress-exponent-theory-simulation.json").write_text(json.dumps({
    "source": "stress-exponent/data/two_speeds.csv (time step 1) and Table 3 of creep-exponent/README.md",
    "sets": [{"S": s, "L": l, "points": p} for (s, l), p in sets.items()], "free": free}, separators=(",", ":")) + "\n")
t = table("sum")
(OUT / "stress-exponent-theory-sums.json").write_text(json.dumps({
    "source": "Table 1 of creep-exponent/README.md",
    "columns": t[0][1:], "rows": {r[0]: [pair(c.strip("*")) for c in r[1:]] for r in t[2:]}}, separators=(",", ":"), ensure_ascii=False) + "\n")
