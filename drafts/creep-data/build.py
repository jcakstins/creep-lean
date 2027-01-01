"""Builds creep-tests.csv, creep-data.xlsx and references.csv from the transcribed tables.

Nothing is typed in here. The tables stand in transcribed/ as they are printed; this program brings
them to one set of columns and units and marks duplicates and doubtful values.
"""

import csv
import re
import sys
from pathlib import Path

HERE = Path(__file__).parent
COLUMNS = """
    id source table page test steel heat_id heat product condition environment aged_C aged_h celsius
    stress_MPa tensile_MPa status hours rupture_h rate_percent_per_h rate_per_s
    loading_strain_percent rupture_strain_percent area_percent primary_end_h secondary_end_h
    tertiary_h t1_h t2_h t5_h duplicate_of exclude note
""".split()  # noqa: SIM905
SIGMA = re.compile(r"[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?")
AGEING = {  # ORNL/TM-12429, Table 14: temperature, hours, environment
    "1": (593, 10000, "helium"),
    "2": (593, 20000, "helium"),
    "3": (649, 27500, "helium"),
    "4": (593, 26300, "helium"),
    "5": (593, 34000, "helium"),
    "6": (671, 522, "sodium"),
    "7": (671, 522, "argon"),
    "8": (671, 4000, "sodium"),
    "9": (671, 4000, "argon"),
    "10": (649, 13000, "helium"),
}
END = {"R": "ruptured", "D": "discontinued", "P": "in progress", "I": "in progress"}


def read(name):
    """Rows of a transcribed table as dictionaries."""
    with open(HERE / name, encoding="utf-8") as file:
        return list(csv.DictReader(line for line in file if not line.startswith("#")))


def number(text):
    """First number in a cell, or an empty text. Signs such as > or brackets are dropped."""
    found = SIGMA.search((text or "").replace(",", ""))
    return f"{float(found.group()):.10g}" if found else ""


def total(text):
    """Sum of parts joined with + (tests moved from one laboratory to another)."""
    return f"{sum(float(x) for x in SIGMA.findall(text)):.10g}" if text else ""


def test(source, page, steel, heat, celsius, stress, **more):
    """One test with the columns that every table has."""
    row = dict.fromkeys(COLUMNS, "")
    row.update(source=source, page=page, steel=steel, heat=heat, celsius=celsius)
    row.update(stress_MPa=number(stress), **{k: str(v) for k, v in more.items()})
    return row


def finish(row, hours, status):
    """Time at the end of the test, and the rupture life if the specimen ruptured."""
    row["hours"], row["status"] = hours, status
    if status == "ruptured":
        row["rupture_h"] = hours
    return row


def blocks(name, source, table, steel):
    """ORNL-5285 Table A.5 and ORNL/TM-7110 Table C1: heat and temperature, then the tests."""
    page = ""
    for line in (HERE / name).read_text(encoding="utf-8").splitlines():
        if line.startswith("page"):
            page = line.split()[1]
        elif line and not line.startswith("#"):
            head, tests = line.split(":")
            heat, celsius = head.split()
            for cells in tests.split(";"):
                stress, tensile, life, rate = cells.split()
                row = test(source, page, steel, heat, celsius, stress, table=table)
                row["tensile_MPa"] = number(tensile) if float(tensile) else ""
                row["rate_percent_per_h"] = number(rate) if float(rate) else ""
                ruptured = float(life) > 0
                yield finish(
                    row, number(life) if ruptured else "", "ruptured" if ruptured else "no rupture"
                )


def ornl_7110():
    """Tests at ORNL on type 316, Tables 9, 10 and 12."""
    for r in read("transcribed/ornl-tm-7110-tables-9-10-12.csv"):
        row = test(
            "ornl-tm-7110",
            r["page"],
            "316",
            r["heat"],
            r["celsius"],
            r["stress_MPa"],
            table=r["table"],
            test=r["test"],
            product=r["product"],
            condition=r["condition"],
            aged_C=r["aged_C"],
            aged_h=r["aged_h"],
            loading_strain_percent=number(r["loading_strain_%"]),
            area_percent=number(r["area_%"]),
            rate_percent_per_h=number(r["rate_%/h"]),
        )
        if not r["rupture_strain_%"].startswith(">"):
            row["rupture_strain_percent"] = number(r["rupture_strain_%"])
        yield finish(row, number(r["hours"]), END[r["status"]])


def ornl_9896():
    """Long tests, Tables 8 to 11."""
    steel = {"8": "304", "9": "316", "10": "CF8M", "11": "2.25Cr-1Mo"}
    for r in read("transcribed/ornl-tm-9896-tables-8-11.csv"):
        row = test(
            "ornl-tm-9896",
            r["page"],
            steel[r["table"]],
            r["heat"],
            r["celsius"],
            r["stress_MPa"],
            table=r["table"],
            test=r["test"],
            condition=r["condition"],
            loading_strain_percent=number(r["loading_strain_%"]),
            area_percent=number(r["area_%"]),
            rate_percent_per_h=number(r["rate_%/h"]) if "?" not in r["rate_%/h"] else "",
            primary_end_h=number(r["t1_h"]),
            secondary_end_h=number(r["t2_h"]),
            tertiary_h=number(r["tss_h"]),
        )
        if r["status"] == "R":
            row["rupture_strain_percent"] = number(r["total_%"])
        yield finish(row, number(r["hours"]), END[r["status"]])


def conf():
    """2.25Cr-1Mo steel with four carbon contents."""
    for r in read("transcribed/conf-740606-9-tables-2-5.csv"):
        row = test(
            "conf-740606-9",
            r["page"],
            "2.25Cr-1Mo",
            r["carbon_wt%"] + " % C",
            r["celsius"],
            r["stress_MPa"],
            table=r["table"],
            rate_percent_per_h=number(r["rate_%/h"]),
            rupture_strain_percent=number(r["er_%"]),
            primary_end_h=number(r["t1_h"]),
            secondary_end_h=number(r["t2_h"]),
        )
        yield finish(row, number(r["tr_h"]), "ruptured")


def ornl_12429():
    """2.25Cr-1Mo steel, four heats, some aged before the test."""
    for r in read("transcribed/ornl-tm-12429-tables-3-6-13.csv"):
        aged = AGEING.get(r["ageing"], ("", "", ""))
        row = test(
            "ornl-tm-12429",
            r["page"],
            "2.25Cr-1Mo",
            r["heat"],
            r["celsius"],
            r["stress_MPa"],
            table=r["table"],
            test=r["test"],
            environment={"1": "air", "2": "helium"}[r["environment"]],
            condition=f"aged in {aged[2]}" if aged[2] else "annealed",
            aged_C=aged[0],
            aged_h=aged[1],
            rate_percent_per_h=number(r["rate_%/h"]),
            loading_strain_percent=number(r["loading_strain_%"]),
            area_percent=number(r["area_%"]),
            tertiary_h=number(r["tertiary_h"]),
            t1_h=number(r["t1%_h"]),
            t2_h=number(r["t2%_h"]),
            t5_h=number(r["t5%_h"]),
        )
        end = "discontinued" if r["hours"].endswith("D") else "ruptured"
        if end == "ruptured":
            row["rupture_strain_percent"] = number(r["creep_strain_%"])
        yield finish(row, number(r["hours"]), end)


def ornl_5565():
    """Reference heat of type 304. The source gives kiloseconds and true strains."""
    for r in read("transcribed/ornl-5565-table-a1.csv"):
        hours = number(r["time_ks"])
        tertiary = number(r["tertiary_ks"])
        row = test(
            "ornl-5565",
            r["page"],
            "304",
            "9T2796",
            r["celsius"],
            r["stress_MPa"],
            table="A1",
            test=r["specimen"],
            product="plate",
            tertiary_h=f"{float(tertiary) / 3.6:.5g}" if tertiary else "",
        )
        yield finish(row, f"{float(hours) / 3.6:.5g}" if hours else "", END[r["status"]])


def ornl_10504():
    """Modified 9Cr-1Mo steel, state of the tests in 1987."""
    for r in read("transcribed/ornl-tm-10504-table-5.csv"):
        aged = r["condition"] == "aged"
        rate = number(r["rate_1e-4%/h"])
        row = test(
            "ornl-tm-10504",
            "9",
            "mod. 9Cr-1Mo",
            r["heat"],
            r["celsius"],
            r["stress_MPa"],
            table="5",
            test=r["test"],
            condition=r["condition"] or "normalised and tempered",
            aged_C=r["celsius"] if aged else "",
            aged_h="25000" if aged else "",
            rate_percent_per_h=f"{float(rate) * 1e-4:.6g}" if rate else "",
            area_percent=number(r["area_%"]),
            tertiary_h=number(r["tertiary_h"]),
        )
        ruptured = bool(r["rupture_h"])
        if ruptured:
            row["rupture_strain_percent"] = total(r["total_strain_%"])
        hours = number(r["rupture_h"]) if ruptured else total(r["hours"])
        yield finish(row, hours, "ruptured" if ruptured else "in progress")


def jaea():
    """Modified 9Cr-1Mo steel, collection of JAEA."""
    for r in read("transcribed/doe-id14712-5-table-a1.csv"):
        row = test(
            "doe-id14712-5",
            r["page"],
            "mod. 9Cr-1Mo",
            r["heat"] or r["laboratory"],
            r["celsius"],
            r["stress_MPa"],
            table="A-1",
            test=r["test"],
            product=r["product"],
            environment=r["environment"].lower(),
            rate_percent_per_h=number(r["rate_%/h"]),
            rupture_strain_percent=number(r["elongation_%"]),
            area_percent=number(r["area_%"]),
        )
        yield finish(row, number(r["rupture_h"]), "ruptured")


def ornl_972():
    """Optimised Grade 92."""
    for r in read("transcribed/ornl-tm-2018-972-table-3.csv"):
        row = test(
            "ornl-tm-2018-972",
            "5",
            "optimised Grade 92",
            r["heat"],
            r["celsius"],
            r["stress_MPa"],
            table="3",
            test=r["specimen"],
            rate_percent_per_h=number(r["rate_%/h"]),
            rupture_strain_percent=number(r["elongation_%"]),
            area_percent=number(r["area_%"]),
        )
        running = r["hours"].startswith(">")
        yield finish(row, number(r["hours"]), "in progress" if running else "ruptured")


def sikka():
    """Heat-to-heat study of 1975, from the compilation."""
    for r in read("transcribed/sikka-1975-from-compilation.csv"):
        row = test(
            "sikka-1975",
            "",
            r["steel"],
            r["heat"],
            r["celsius"],
            r["stress_MPa"],
            test=r["sample"],
            condition=r["condition"],
            rate_percent_per_h=number(r["rate_%/h"]),
            rupture_strain_percent=number(r["rupture_strain_%"]),
            area_percent=number(r["area_%"]),
        )
        life = number(r["rupture_h"])
        yield finish(row, life, "ruptured" if life else "no rupture")


SIX = {"327686": "686", "500613": "613", "2P3212": "212", "2P3213": "212", "30160": "160"}
SIX |= {"91694": "694", "91695": "695", "915509": "509", "8092297": "297"}


# type 304 with two names. The tests of ORNL-5285 on 070 and 111 are those of 1975 on 737 and 390
NAMES = {"9T2796": "796", "070": "737", "111": "390"}


def heat_id(row, known):
    """Key of the heat in heats.csv, or an empty text if its composition is not known here."""
    heat, steel = row["heat"], row["steel"]
    if steel == "304":
        name = NAMES.get(heat) or re.sub(r"^(HEDL-|[KR])|[AP]$", "", heat)
        key = "304-" + name.lstrip("0")
    elif steel == "316":
        key = "316-" + SIX.get(heat, heat)
    elif steel == "CF8M":
        key = {"069": "CF8M-069", "603": "CF8M-330"}[heat]
    elif steel == "2.25Cr-1Mo":
        key = "2.25Cr-" + ("C" + heat.split()[0] if "%" in heat else heat)
    elif steel == "mod. 9Cr-1Mo":
        start = {"394": "30394", "383": "30383", "176": "30176", "F5349": "F5349"}
        found = [v for k, v in start.items() if heat.startswith(k)]
        key = "91-" + (found[0] if found else heat)
    else:
        key = "92-" + ("48A" if heat.startswith("48A") else heat.replace("49 NT", "49X2"))
    return key if key in known else ""


def duplicates(rows):
    """Marks a test that another source gives as well. Each test is used once.

    Two rows of different sources with the same steel, temperature and ageing are the same test if

    - heat and stress agree, and both the life and the rate agree within 1.2 % where both are given,
      at least one of them in both rows;
    - heat and stress agree, and the life agrees within 0.3 %: the sources evaluated or rounded the
      rate differently;
    - the heat agrees, the life within 0.3 % and the rate within 1.2 %: the stresses differ, and one
      of them is wrong;
    - the stress agrees, the life exactly and the rate within 1.2 %: the sources name two heats;
    - heat and stress agree, the rate within 1.2 %, and the lives differ in one digit.

    Equal stress: within 1.5 %. Life: the time at the end of the test. A difference is noted. The
    earlier source is used, unless doubtful.csv excludes its stress.
    """

    def same(a, b, key, limit):
        x, y = a[key], b[key]
        return None if not x or not y else abs(float(x) / float(y) - 1) <= limit

    def one(a, b):
        """Whether two rows are the same test, and the columns in which they differ."""
        heat = bool(a["heat_id"]) and a["heat_id"] == b["heat_id"]
        stress = same(a, b, "stress_MPa", 0.015)
        life, rate = (same(a, b, k, 0.012) for k in ("hours", "rate_percent_per_h"))
        close = same(a, b, "hours", 0.003)
        x, y = a["hours"], b["hours"]
        digit = len(x) == len(y) and sum(p != q for p, q in zip(x, y, strict=True)) == 1
        found = (
            (heat and stress and False not in (life, rate) and (life or rate))
            or (heat and close and (stress or rate))
            or (stress and rate and x == y != "")
            or (heat and stress and rate and digit)
        )
        other = {"heat": not heat, "stress_MPa": not stress, "hours": life is False}
        other["rate_percent_per_h"] = rate is False
        return found, [k for k, differs in other.items() if differs]

    used = set()
    for i, row in enumerate(rows):
        for other in rows[:i]:
            if other["source"] == row["source"] or other["duplicate_of"]:
                continue
            if any(row[k] != other[k] for k in ("steel", "celsius", "aged_h")):
                continue
            found, differ = one(row, other)
            if not found or (other["id"], row["source"]) in used:
                continue
            left, kept = (other, row) if other["exclude"] == "stress" else (row, other)
            words = {"stress_MPa": "stress", "hours": "life", "rate_percent_per_h": "rate"}
            text = [f"{words.get(k, k)} in {kept['id']}: {kept[k]}" for k in differ]
            left["note"] = "; ".join(x for x in (left["note"], *text) if x)
            left["duplicate_of"] = kept["id"]
            used.add((other["id"], row["source"]))
            break


def doubts(rows):
    """Copies the remarks of doubtful.csv to the tests they concern."""
    for d in read("doubtful.csv"):
        hit = [
            r
            for r in rows
            if r["source"] == d["source"]
            and d["test_or_heat"] in (r["test"], r["heat"])
            and (not d["celsius"] or r["celsius"] == d["celsius"])
            and (r["test"] == d["test_or_heat"] or r["stress_MPa"] == d["stress_MPa"])
        ]
        if d["field"] == "rupture":
            hit = [r for r in hit if r["rupture_h"] == d["printed"]]
        if d["test_or_heat"] == "302-6":
            hit = [
                r
                for r in rows
                if r["source"] == d["source"]
                and r["heat"] == "302-6"
                and r["rate_percent_per_h"] == "500"
            ]
        if len(hit) != 1:
            sys.exit(f"doubtful.csv: {d['test_or_heat']} {d['field']} concerns {len(hit)} tests")
        row = hit[0]
        row["note"] = "; ".join(x for x in (row["note"], f"{d['field']}: {d['reason']}") if x)
        if d["exclude"] != "no":
            row["exclude"] = d["field"].split()[-1]


def build():
    """All tests, in the order of the sources."""
    rows = [
        *blocks("transcribed/ornl-5285-table-a5.txt", "ornl-5285", "A.5", "304"),
        *blocks("transcribed/ornl-tm-7110-table-c1.txt", "ornl-tm-7110", "C1", "316"),
        *ornl_7110(),
        *ornl_9896(),
        *conf(),
        *ornl_12429(),
        *ornl_10504(),
        *jaea(),
        *ornl_972(),
        *ornl_5565(),
        *sikka(),
    ]
    known = {h["heat_id"] for h in read("heats.csv")}
    count = {}
    for row in rows:
        count[row["source"]] = count.get(row["source"], 0) + 1
        row["id"] = f"{row['source']}-{count[row['source']]:03d}"
        row["heat_id"] = heat_id(row, known)
        if row["rate_percent_per_h"]:
            row["rate_per_s"] = f"{float(row['rate_percent_per_h']) / 100 / 3600:.5g}"
    doubts(rows)
    duplicates(rows)
    return rows


def write(rows):
    """Writes the combined table."""
    with open(HERE / "creep-tests.csv", "w", encoding="utf-8", newline="") as file:
        out = csv.DictWriter(file, COLUMNS, lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def counts(rows):
    """Writes the number of tests of each source into README.md."""

    def number(rows, key):
        return sum(bool(r[key]) for r in rows)

    lines = []
    for name in dict.fromkeys(r["source"] for r in rows):
        of = [r for r in rows if r["source"] == name]
        steels = ", ".join(dict.fromkeys(r["steel"] for r in of))
        hot = [float(r["celsius"]) for r in of]
        keys = ("rate_percent_per_h", "rupture_h", "duplicate_of")
        cells = [f"`{name}`", steels, len(of), *(number(of, k) for k in keys)]
        cells += [f"{min(hot):.0f} to {max(hot):.0f}"]
        cells += [f"{max(float(r['hours']) for r in of if r['hours']):,.0f}"]
        lines.append(f"| {' | '.join(map(str, cells))} |")
    once = [r for r in rows if not r["duplicate_of"]]
    total = (len(once), number(once, "rate_percent_per_h"), number(once, "rupture_h"))
    lines.append("| **Different tests** | | " + " | ".join(f"**{n}**" for n in total) + " | | | |")
    path = HERE / "README.md"
    before, rest = path.read_text(encoding="utf-8").split("<!-- counts -->\n")
    table, after = rest.split("<!-- /counts -->")
    text = "\n".join([*table.splitlines()[:2], *lines, "<!-- /counts -->"])
    path.write_text(f"{before}<!-- counts -->\n{text}{after}", encoding="utf-8")


if __name__ == "__main__":
    tests = build()
    write(tests)
    counts(tests)
    for name in dict.fromkeys(r["source"] for r in tests):
        of = [r for r in tests if r["source"] == name]
        twice = sum(bool(r["duplicate_of"]) for r in of)
        rated = sum(bool(r["rate_percent_per_h"]) for r in of)
        print(
            f"{name:18} {len(of):4} tests, {rated:4} with a rate, {twice:3} given by another source"
        )
    print(len(tests), "rows,", sum(not r["duplicate_of"] for r in tests), "different tests")
