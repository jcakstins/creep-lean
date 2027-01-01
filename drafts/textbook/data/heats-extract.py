"""Extracts the results of drafts/exponent-statistics for the chapter on heats:
uv run data/heats-extract.py

data/heats.json holds the values of graphs/heats.js, data/heats-tables.json the tables of the pages.
"""

import json
import re
from math import expm1
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRAFT = HERE.parents[1] / "exponent-statistics"
STEELS = {
    "2.25Cr, life": "<b>2.25Cr</b>",
    "9Cr, life": "<b>9Cr</b>",
    "12Cr, life": "<b>12Cr</b>",
    "304 at 593 °C, rate": "<b>Type 304</b>",
}
# groups of minimum creep rates with fewer heats: their likelihood ratios only
SMALL = {
    "2.25Cr-1Mo, rate": "<b>2.25Cr-1Mo</b>",
    "modified 9Cr-1Mo, rate": "<b>modified 9Cr-1Mo</b>",
}
QUANTITIES = {
    "strength": "strength",
    "exponent at equal stress": "exponent, equal stress",
    "exponent at equal life": "exponent, equal life",
}
# description without an exponent of the heat: likelihood ratio and exact test
DESCRIPTIONS = {
    "one factor on strength": ("equal exponents at equal life", "factor on strength"),
    "one factor on time": ("equal exponents at equal stress", "factor on time"),
    "both factors": ("P20", "both factors"),
}
# exact test: curve and distribution of the scatter of each column
FORMS = {
    "As planned": ("planned", "normal"),
    "Fewer terms": ("fewer terms", "normal"),
    "More terms": ("more terms", "normal"),
    "t distribution": ("planned", "t"),
    "More scatter at low stress": ("planned", "larger at low stress"),
}
LEVEL = 0.01
SPREAD = "0.30"  # standard deviation of the exponents for which the power stands in the table


def minus(value, digits=0):
    """A number with the sign of the text."""
    return f"{round(value, digits) + 0.0:.{digits}f}".replace("-", "−")


def percent(value):
    return f"{minus(100 * value)} %"


def chance(p):
    return f"{p:.3f}" if p >= 0.0095 else f"{p:.4f}".rstrip("0")


def verdict(p, power):
    """The outcome of a test. The power stands beside a description that is not rejected."""
    if p <= LEVEL:
        return f"rejected, ${{\\pvalue={chance(p)}}}$"
    return f"not rejected, ${{\\pvalue={chance(p)}}}$, power {percent(power[SPREAD])}"


def tests(results, sets):
    """Each description of the heats: likelihood ratio, and exact test with two kinds of factors.

    The likelihood ratio is given with one degree more too, if it was simulated.
    """
    rows = []
    for name, steel in STEELS.items():
        r = results[name]
        kinds = {
            k: r["one strength"].get(k, {}).get("planned") for k in ("heat", "heat and temperature")
        }
        for text, (ratio, factor) in DESCRIPTIONS.items():
            x = r[ratio]
            cells = [verdict(x["p"], x.get("power"))]
            if more := sets[name]["one degree more"].get(ratio):
                cells[0] += f". With one degree more {verdict(more['p'], more.get('power'))}"
            for found in kinds.values():
                cells.append(
                    verdict(found[factor]["normal"][1], found[factor]["power"]) if found else ""
                )
            if not kinds["heat"]:  # one temperature: the two kinds are the same
                cells[1:] = [cells[2], "one temperature"]
            rows.append([steel, text, *cells])
    return rows


def forms(results):
    """The p values of the exact test with other curves and other distributions of the scatter."""
    rows = []
    for name, steel in STEELS.items():
        kinds = results[name]["one strength"]
        for unit in ("heat", "heat and temperature"):
            for text, (_, factor) in DESCRIPTIONS.items():
                if unit in kinds:
                    words = f"{text}, for each temperature" if "heat" in kinds else text
                    found = (kinds[unit][curve][factor][e][1] for curve, e in FORMS.values())
                    rows.append([steel, text if unit == "heat" else words, *map(chance, found)])
    return rows


def extent(results):
    """What each evaluation uses: tests, heats and parameters."""
    rows = []
    for name, steel in STEELS.items():
        r = results[name]
        kinds = r["one strength"]
        used = kinds.get("heat", kinds["heat and temperature"])["planned"]["both factors"]
        rows.append(
            [
                steel,
                r["heats"],
                r["tests"],
                r["exponents"]["not positive"],
                used["units"],
                used["pairs"],
                len(r["parameters"]),
                len(r["effects"]["strength"]["within"]["parameters"]),
            ]
        )
    return rows


def draws(settings):
    """The number of simulated or drawn sets, and the smallest p value that they permit."""
    tests = {
        "Likelihood ratio": "simulated ratios",
        "Exact test": "simulated scatter",
        "Permutation test": "permutations",
    }
    return [[text, f"{settings[k]:,}", f"{1 / (settings[k] + 1):.1g}"] for text, k in tests.items()]


def smaller(sets):
    """The likelihood ratio of each description in the groups with few heats."""
    rows = []
    for name, steel in SMALL.items():
        r = sets[name]["as planned"]
        found = (r[ratio] for ratio, _ in DESCRIPTIONS.values())
        rows.append(
            [steel, r["heats"], r["tests"], *(verdict(x["p"], x.get("power")) for x in found)]
        )
    return rows


def one_degree_more(row):
    """Likelihood ratio for both factors with one degree more, and its limit if it was simulated."""
    if "P20" in row:
        return [round(row["P20"][x], 4) for x in ("ratio", "limit")]
    both = "kmq" if "kmq" in row["aicc"] else "km"
    d = row["minus2ll"]
    return [round(d[f"{both}, correlated"] - d[f"{both}d, correlated"], 4)]


def difference(row, end):
    """AICc with a factor on strength minus AICc with a factor on time. end: what both models have
    besides."""
    a = row["aicc"]
    return a[f"m{end}"] - a[f"k{end}"]


def constants(results):
    """The comparisons with independent and with correlated constants of a heat."""
    rows = []
    for name, steel in STEELS.items():
        r, q = results[name], "q" if "kmq" in results[name]["aicc"] else ""
        joint = q and q + ", correlated"
        rows.append(
            [steel]
            + [minus(difference(r, end)) for end in ("", q, joint)]
            + [minus(abs(r["P20"]["independent"]), 1), minus(r["P20"]["ratio"], 1)]
        )
    return rows


def predicted(results, sets):
    """Predicted fractions, for compositions and for grades left out."""
    rows = []
    for name, steel in STEELS.items():
        every = [x["effects"] for x in sets[name].values() if "effects" in x and x["heats"] > 4]
        for label, text in QUANTITIES.items():
            e = results[name]["effects"][label]
            found = [x[label]["predicted"]["linear"] for x in every]
            kinds = e["grades"] or {}
            rows.append(
                [steel, text, minus(e["predicted"]["linear"], 2)]
                + [" to ".join(dict.fromkeys(minus(x(found), 2) for x in (min, max)))]
                + [
                    minus(kinds[k], 2) if kinds else ""
                    for k in ("other heats of the grade", "grade left out")
                ]
            )
    return rows


def associated(groups, results, sets):
    """The associations that are established."""
    rows = []
    for name, steel in STEELS.items():
        for key, marks in groups[name]["within"].items():
            for label, (_, _, mark) in marks.items():
                if mark < 2:
                    continue
                every = [
                    x["effects"] for x in sets[name].values() if "effects" in x and x["heats"] > 4
                ]
                worst = max(x[label]["within"]["parameters"][key]["p"] for x in every)
                x = results[name]["effects"][label]["within"]["parameters"][key]
                change = expm1(x["slope"]) if label == "strength" else x["slope"]
                rows.append([steel, key, QUANTITIES[label], f"+{percent(change)}", chance(worst)])
    return rows


def once(rows):
    """Rows in which the name of a group stands in its first row only."""
    out, last = [], None
    for name, *cells in rows:
        out.append(["" if name == last else name, *cells])
        last = name
    return out


def tables(groups, sets):
    first = {n: sets[n]["as planned"] for n in STEELS}
    exponents = {n: first[n]["exponents"] for n in STEELS}
    effects = {n: first[n]["effects"] for n in STEELS}
    out = {
        "exponents": (
            [
                "Group",
                "Exponent, 5 % to 95 % of the tests",
                "Variance of $\\ln n$ from stress and temperature",
                "Variance of $\\ln n$ from life or rate and temperature",
            ],
            [
                [STEELS[n], f"{e['lowest']:.1f} to {e['highest']:.1f}"]
                + [percent(e[f"from {k} and temperature"]) for k in ("stress", "life")]
                for n, e in exponents.items()
            ],
        ),
        "differences": (
            [
                "Group",
                "Heats",
                "Tests",
                "Strength",
                "Exponent, equal stress",
                "Exponent, equal life or rate",
            ],
            [
                [
                    STEELS[n],
                    r["heats"],
                    r["tests"],
                    *(percent(r["effects"][k]["spread"]) for k in QUANTITIES),
                ]
                for n, r in first.items()
            ],
        ),
        "tests": (
            [
                "Group",
                "Description",
                "Likelihood ratio",
                "Exact test, one value for all temperatures",
                "Exact test, a value for each temperature",
            ],
            once(tests(first, sets)),
        ),
        "forms": (["Group", "Description", *FORMS], once(forms(first))),
        "extent": (
            [
                "Group",
                "Heats",
                "Tests",
                "Tests at which the fitted life does not decrease with stress",
                "Heats in the exact test",
                "Pairs of heats",
                "Parameters",
                "Parameters examined",
            ],
            extent(first),
        ),
        "draws": (["Test", "Number of sets $B$", "Smallest p value"], draws(sets["settings"])),
        "smaller": (
            ["Group", "Heats", "Tests", *(text.capitalize() for text in DESCRIPTIONS)],
            smaller(sets),
        ),
        "constants": (
            [
                "Group",
                "As planned",
                "With $\\energyconstant$",
                "With $\\energyconstant$ and correlations",
                "Both factors, independent (as planned)",
                "Both factors, correlated",
            ],
            constants(first),
        ),
        "predicted": (
            [
                "Group",
                "Quantity",
                "From composition and treatment",
                "All variants",
                "From the mean of the grade",
                "Whole grade left out",
            ],
            once(predicted(first, sets)),
        ),
        "associated": (
            [
                "Group",
                "Parameter",
                "Quantity",
                "Change for one standard deviation",
                "Largest p value",
            ],
            associated(groups, first, sets),
        ),
        "detectable": (
            [
                "Group",
                "Compositions",
                "Parameters",
                "Strength",
                "Exponent, equal stress",
                "Exponent, equal life or rate",
            ],
            [
                [STEELS[n], first[n]["compositions"], len(first[n]["parameters"])]
                + [percent(e[k]["within"]["detectable"]) for k in QUANTITIES]
                for n, e in effects.items()
            ],
        ),
        "false": (
            [
                "Group",
                "Variance between the grades",
                "Permutation between all compositions",
                "Permutation within the grades",
            ],
            once(
                [STEELS[n], percent(float(part)), *(percent(x) for x in found)]
                for n in ("9Cr, life", "12Cr, life")
                for part, found in first[n]["false declarations"].items()
            ),
        ),
    }
    return {
        k: {"head": head, "rows": [[str(c) for c in r] for r in rows]}
        for k, (head, rows) in out.items()
    }


def main():
    page = (DRAFT / "theory.html").read_text(encoding="utf-8")
    found = re.search(r'<script type="application/json" id="data">(.*?)</script>', page, re.S)
    groups = json.loads(found[1])["groups"]
    sets = json.loads((DRAFT / "results.json").read_text(encoding="utf-8"))
    for name, group in groups.items():
        kinds = sets[name]["as planned"]["one strength"]
        group["power"] = {
            unit: {
                f: [[round(100 * float(s)), round(100 * v, 1)] for s, v in x["power"].items()]
                for f, x in kinds[unit]["planned"].items()
            }
            for unit in ("heat", "heat and temperature")
            if unit in kinds
        }
        group["more"] = one_degree_more(sets[name]["one degree more"])
    groups["settings"] = {"groups": sets["settings"]["simulated groups"]}
    for name, value in (("heats", groups), ("heats-tables", {"tables": tables(groups, sets)})):
        text = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
        (HERE / f"{name}.json").write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
