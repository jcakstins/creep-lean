"""Selects the tests and the measured parameters of each group, as plan.md states.

A heat of the steels with lives is one composition with one heat treatment. A heat of the steels
with creep rates is one melt. For Type 304 it contains tests as received and after reannealing.
"""

import csv
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np
from common.constants import KELVIN
from model import Group

HERE = Path(__file__).parent
DATA = HERE.parent / "creep-data"
ROUND = {100.0, 300.0, 500.0, 1e3, 3e3, 1e4, 3e4, 1e5, 2e5}
OTHER = {  # tests with a value that could not be decided (creep-data/README.md): the other value
    "ornl-5285-047": ("stress_MPa", "207"),
    "ornl-5285-040": ("heat_id", "304-283"),
    "sikka-1975-110": ("duplicate_of", "ornl-5285-153"),
}
NOT_CONTENTS = ("normalising temperature", "tempering parameter", "grain size", "tensile strength")
# ranges of ASTM A387 Grade 91 for product analysis, mass %, from Table 1 of [14] in record.md
GRADE_91 = {
    "C": (0.06, 0.15),
    "Mn": (0.25, 0.66),
    "Si": (0.18, 0.56),
    "Cr": (7.90, 9.60),
    "Mo": (0.80, 1.10),
    "Ni": (0.0, 0.43),
    "V": (0.16, 0.27),
    "Nb": (0.05, 0.11),
    "N": (0.025, 0.080),
}
ELEMENTS = ("C", "Si", "Mn", "P", "S", "Cr", "Mo", "W", "Ni", "Cu", "V", "Nb", "N", "Al", "B", "Co")


def table(path):
    """Rows of a table as dictionaries."""
    with open(path, encoding="utf-8") as file:
        return list(csv.DictReader(line for line in file if not line.startswith("#")))


def parameters(row):
    """Measured and derived parameters of a ferritic heat."""
    out = {e: row[e] for e in ELEMENTS}
    out["normalising temperature"] = row["normalising_K"] - KELVIN
    kelvin, hours = row["tempering_K"], row["tempering_h"]
    out["tempering parameter"] = kelvin * (20 + np.log10(hours)) / 1e3 if hours > 0 else np.nan
    out["Mo + W/2"] = row["Mo"] + row["W"] / 2
    out["N bound by V and Nb"] = min(row["V"] / 50.9 + row["Nb"] / 92.9, row["N"] / 14.0) * 1e3
    out["C + N"] = row["C"] + row["N"]
    out["Ni + Co + Cu + Mn/2"] = row["Ni"] + row["Co"] + row["Cu"] + row["Mn"] / 2
    return out


def grade(row):
    """Coarse grade of a ferritic heat: with or without vanadium, content of molybdenum and W."""
    tungsten = 0 if row["W"] < 0.5 else 1 if row["W"] < 1.4 else 2
    vanadium = "V" if row["V"] >= 0.1 else "-"
    return f"{vanadium} Mo{row['Mo']:.0f} W{tungsten}"


def repeats(rows, others):
    """Whether at least 80 % of the tests of a heat are those of a heat that is included already."""
    tests = {(r["stress_MPa"], r["kelvin"], r["rupture_h"]) for r in rows}
    return any(
        len(tests & {(r["stress_MPa"], r["kelvin"], r["rupture_h"]) for r in old})
        >= 0.8 * len(tests)
        for _, old in others
    )


def usable(params, names):
    """Parameters with at least five different values and no gap."""
    keep = {}
    for key in next(iter(params.values())):
        column = np.array([params[n][key] for n in names], float)
        if np.isfinite(column).all() and len(set(column.round(9))) >= 5:
            keep[key] = column
    return keep


def ferritic(shortest=0.0, fewest=8):
    """Life of 2.25Cr, 9Cr and 12Cr steels: group, parameters, number of the composition."""
    path = DATA / "map-creep-rupture.csv"
    if not path.exists():
        sys.exit(f"run {DATA / 'fetch_map.py'} first")
    heats = defaultdict(list)
    for row in table(path):
        row = {k: float(v) for k, v in row.items()}
        heats[
            tuple(v for k, v in row.items() if k not in ("rupture_h", "stress_MPa", "kelvin"))
        ].append(row)
    found = defaultdict(list)
    for key, rows in heats.items():
        rounded = sum(r["rupture_h"] in ROUND for r in rows) / len(rows)
        rows = [r for r in rows if r["rupture_h"] >= shortest]
        if rounded >= 1 / 3 or len(rows) < fewest or len({r["stress_MPa"] for r in rows}) < 5:
            continue
        cr = rows[0]["Cr"]
        name = "2.25Cr" if cr < 4 else "9Cr" if 8 <= cr <= 10.5 else "12Cr" if cr > 10.5 else None
        if name and not repeats(rows, found[name]):
            found[name].append((key, rows))
    out = {}
    for name in ("2.25Cr", "9Cr", "12Cr"):
        tests = [(i, r) for i, (_, rows) in enumerate(found[name]) for r in rows]
        group = Group(
            [i for i, _ in tests],
            [r["stress_MPa"] for _, r in tests],
            [r["kelvin"] for _, r in tests],
            np.log([r["rupture_h"] for _, r in tests]),
        )
        group.grade = np.array([grade(rows[0]) for _, rows in found[name]])
        group.tempering = np.array([rows[0]["tempering_K"] - KELVIN for _, rows in found[name]])
        params = {i: parameters(rows[0]) for i, (_, rows) in enumerate(found[name])}
        kinds = [tuple(rows[0][e] for e in ELEMENTS) for _, rows in found[name]]
        number = {k: i for i, k in enumerate(dict.fromkeys(kinds))}
        cluster = np.array([number[k] for k in kinds])
        out[name + ", life"] = (group, usable(params, group.names), cluster)
    return out


def single_grade(kept, kind):
    """The heats of one grade of a group, with their parameters and compositions.

    kind: a class of composition by its name, or a specification with a range for each element.
    """
    group, params, cluster = kept
    if isinstance(kind, str):
        belongs = group.grade == kind
    else:
        inside = [(params[e] >= low) & (params[e] <= high) for e, (low, high) in kind.items()]
        belongs = np.all(inside, axis=0)
    heats = np.flatnonzero(belongs)
    tests = np.isin(group.heat, heats)
    part = Group(*(v[tests] for v in (group.heat, group.stress, group.kelvin, group.y)))
    part.tempering = group.tempering[heats]
    return (
        part,
        usable({i: {k: v[i] for k, v in params.items()} for i in heats}, heats),
        cluster[heats],
    )


def rates(fewest=4, other=False):
    """Creep rate of 304 at 593 °C, 2.25Cr-1Mo and modified 9Cr-1Mo. other: see OTHER."""
    known = {h["heat_id"]: h for h in table(DATA / "heats.csv")}
    heats = defaultdict(list)
    for r in table(DATA / "creep-tests.csv"):
        if other and r["id"] in OTHER:
            key, value = OTHER[r["id"]]
            r[key] = value
        if r["duplicate_of"] or r["exclude"] == "rate" or not r["rate_percent_per_h"]:
            continue
        if r["aged_h"] or "aged" in r["condition"] or not r["heat_id"]:
            continue
        if r["steel"] == "304" and r["condition"] == "M":  # mill-annealed
            continue
        heats[r["steel"], r["heat_id"]].append(r)
    out = {}
    wanted = {"304": "304 at 593 °C, rate", "2.25Cr-1Mo": "2.25Cr-1Mo, rate"}
    wanted |= {"mod. 9Cr-1Mo": "modified 9Cr-1Mo, rate"}
    for steel, name in wanted.items():
        tests, params = [], {}
        for (kind, heat), rows in heats.items():
            if kind != steel:
                continue
            if steel == "304":
                rows = [r for r in rows if r["celsius"] == "593"]
            if len(rows) < fewest or len({r["stress_MPa"] for r in rows}) < 2:
                continue
            tests += [(heat, r) for r in rows]
            params[heat] = composition(known[heat], rows)
        group = Group(
            [h for h, _ in tests],
            [float(r["stress_MPa"]) for _, r in tests],
            [float(r["celsius"]) + KELVIN for _, r in tests],
            -np.log([float(r["rate_percent_per_h"]) for _, r in tests]),
        )
        out[name] = (group, usable(params, group.names), np.arange(len(group.names)))
    return out


def composition(heat, rows):
    """Parameters of a heat of creep-data: composition, grain size and tensile strength."""

    def number(text):
        try:
            return float(text.strip("<"))
        except ValueError:  # empty, or a range such as 17-20
            return float(np.mean([float(x) for x in text.split("-")])) if text else np.nan

    names = ("C", "Si", "Mn", "P", "S", "Ni", "Cr", "Mo", "N", "V", "Nb", "Ti", "B", "Cu")
    out = {e: number(heat[e]) for e in names}
    if np.isnan(out["B"]):
        out["B"] = 0.0
    out["C + N"] = out["C"] + out["N"]
    sizes = [number(heat[k]) for k in ("grain_um", "grain_reannealed_um") if heat[k]]
    out["grain size"] = float(np.mean(sizes)) if sizes else np.nan
    tensile = [float(r["tensile_MPa"]) for r in rows if r["tensile_MPa"]]
    out["tensile strength"] = float(np.mean(tensile)) if tensile else np.nan
    return out
