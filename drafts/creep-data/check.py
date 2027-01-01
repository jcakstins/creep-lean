"""Checks creep-tests.csv: it follows from the tables, every source and heat is known, and the
values of one test do not contradict each other. Exit code 1 if a check fails."""

import csv
import re
import sys

import build

LIMITS = {"celsius": (380, 1400), "stress_MPa": (5, 600), "rate_percent_per_h": (1e-7, 2e4)}
LIMITS |= {"area_percent": (0, 100), "tensile_MPa": (50, 700), "hours": (0.05, 2e5)}


def value(row, name):
    """Number in a cell, or None."""
    return float(row[name]) if row[name] else None


def contradictions(row):
    """Relations that hold for every constant-load test, whatever the steel."""
    rate, life = value(row, "rate_percent_per_h"), value(row, "rupture_h")
    strain = value(row, "rupture_strain_percent")
    one, two = value(row, "t1_h"), value(row, "t2_h")
    if rate and row["exclude"] != "rate":
        if life and strain and row["exclude"] != "strain" and rate * life > 1.35 * strain:
            yield f"rate times life {rate * life:.3g} % exceeds the rupture strain {strain} %"
        if life and strain and rate * life < 0.005 * strain:
            yield f"rate times life {rate * life:.3g} % is below 1/200 of the strain"
        if one and two and rate * (two - one) > 1.6:
            yield f"minimum rate times the time from 1 to 2 % gives {rate * (two - one):.3g} %"
    for name, (low, high) in LIMITS.items():
        number = value(row, name)
        if number is not None and not low <= number <= high and not row["exclude"]:
            yield f"{name} = {number} is outside {low} to {high}"


def twice(rows):
    """Tests of two sources that agree in life and creep rate and are not marked as one test."""
    seen = {}
    for row in rows:
        life, rate = value(row, "hours"), value(row, "rate_percent_per_h")
        if row["duplicate_of"] or not life or not rate:
            continue
        others = seen.setdefault((row["steel"], row["celsius"], row["aged_h"]), [])
        for other, hours, speed in others:
            near = abs(life / hours - 1) < 0.01 and abs(rate / speed - 1) < 0.02
            if near and other["source"] != row["source"]:
                yield f"{row['id']} and {other['id']} seem to be the same test"
        others.append((row, life, rate))


def main():
    """Runs all checks and prints what they found."""
    rows, faults = build.build(), []
    with open(build.HERE / "creep-tests.csv", encoding="utf-8") as file:
        if list(csv.DictReader(file)) != rows:
            faults.append("creep-tests.csv does not follow from the tables: run build.py")
    bib = set(re.findall(r"^@\w+\{([^,]+),", (build.HERE / "references.bib").read_text(), re.M))
    faults += [f"no reference {s}" for s in {r["source"] for r in rows} - bib]
    faults += twice(rows)
    for row in rows:
        faults += [f"{row['id']} ({row['heat']}, {row['test']}): {x}" for x in contradictions(row)]
    print(*faults, sep="\n")
    print(len(rows), "rows checked,", len(faults), "faults")
    sys.exit(bool(faults))


if __name__ == "__main__":
    main()
