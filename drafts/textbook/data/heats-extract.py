"""Extracts the results of drafts/exponent-statistics for the chapter on heats:
uv run data/heats-extract.py

data/heats.json holds the values of graphs/heats.js, data/heats-tables.json the tables of the pages.
"""

import json
import sys
from math import expm1
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRAFT = HERE.parents[1] / "exponent-statistics"
sys.path.insert(0, str(DRAFT))
from results import above, count, established, evaluable, gap  # noqa: E402

STEELS = {
    "2.25Cr, life": "<b>2.25Cr</b>",
    "9Cr, life": "<b>9Cr</b>",
    "12Cr, life": "<b>12Cr</b>",
    "304 at 593 °C, rate": "<b>Type 304</b>",
}
# grades of the 9Cr and 12Cr groups that are tested by themselves
SINGLE = {
    "9Cr-1Mo-V, life": "<b>9Cr-1Mo-V</b>",
    "9Cr-1Mo, life": "<b>9Cr-1Mo</b>",
    "12Cr without Mo, W and V, life": "<b>12Cr without Mo, W and V</b>",
    "Grade 91, life": "<b>Grade 91</b>",
}
# groups of minimum creep rates with fewer heats
SMALL = {
    "2.25Cr-1Mo, rate": "<b>2.25Cr-1Mo</b>",
    "modified 9Cr-1Mo, rate": "<b>modified 9Cr-1Mo</b>",
}
QUANTITIES = {
    "strength": "strength",
    "exponent at equal stress": "exponent, equal stress",
    "exponent at equal life": "exponent, equal life",
}
# descriptions without an exponent of the heat, and their names in the results
DESCRIPTIONS = {
    "one factor on strength": "factor on strength",
    "one factor on time": "factor on time",
    "both factors": "both factors",
}
# exact test: curve and distribution of the scatter of each column
FORMS = {
    "As planned": ("planned", "normal"),
    "Fewer terms": ("fewer terms", "normal"),
    "More terms": ("more terms", "normal"),
    "t distribution": ("planned", "t"),
    "More scatter at low stress": ("planned", "larger at low stress"),
    "Strength ratio up to 5": ("ratio up to 5", "normal"),
}
# tests with free constants: variant and distribution of the scatter of each column
VARIANTS = {
    "As planned": ("as planned", "normal"),
    "t distribution": ("as planned", "t"),
    "One degree more": ("one degree more", "normal"),
    "Lives from 100 h": ("lives from 100 h", "normal"),
    "Heats with 12 or more tests": ("from 12 tests", "normal"),
}
DEGREES = [x for x in VARIANTS.values() if x[1] == "normal"]  # those with other tests or degrees
OUTCOMES = (
    "Description",
    "Free constants for each heat",
    "Exact test, one value for all temperatures",
    "Exact test, a value for each temperature",
)
MISSED = (
    "Description",
    "$\\exponenttest$ of the data",
    "Limit without this condition",
    "Largest simulated value, lives below the longest one of the heat",
    "The same, longest one of the heat at the temperature",
)
SHOWN = ("strength", "exponent at equal life")  # quantities of these two columns
MISSING = ("heat", "series")  # assumptions on the time at which tests were stopped
LEVEL = 0.01
SPREADS = ("0.15", "0.30")  # deviations of the exponents for which the power stands in the table
SMALL_SPREADS = ("0.05", "0.10", *SPREADS)  # the same for the test with free constants in a grade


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
    sizes = " and ".join(percent(power[x]) for x in SPREADS)
    return f"not rejected, ${{\\pvalue={chance(p)}}}$, power {sizes}"


def own(row, factor):
    """Outcome of the test with free constants of each heat."""
    x = row["free constants"][factor]
    return verdict(x["normal"]["p"], x.get("power"))


def tests(results, groups=STEELS):
    """Each description: test with free constants, and exact test with two kinds of factors."""
    rows = []
    for name, steel in groups.items():
        r = results[name]
        kinds = {
            k: r["one strength"].get(k, {}).get("planned") for k in ("heat", "heat and temperature")
        }
        for text, factor in DESCRIPTIONS.items():
            cells = [
                verdict(found[factor]["normal"][1], found[factor]["power"]) if found else ""
                for found in kinds.values()
            ]
            if not kinds["heat"]:  # one temperature: the two kinds are the same
                cells = [cells[1], "one temperature"]
            rows.append([steel, text, own(r, factor), *cells])
    return rows


def free(sets, groups=STEELS, variants=VARIANTS):
    """The p values of the tests with free constants in the variants of the evaluation."""
    rows = []
    for name, steel in groups.items():
        for text, factor in DESCRIPTIONS.items():
            found = (
                sets[name].get(variant, {}).get("free constants", {}).get(factor, {}).get(scatter)
                for variant, scatter in (VARIANTS[v] for v in variants)
            )
            rows.append([steel, text, *(chance(x["p"]) if x else "–" for x in found)])
    return rows


def missing(results, groups):
    """Tests of lives of which the long ones are missing, if the exponents do not differ."""
    rows, exact = [], []
    for name, steel in groups.items():
        r = results[name]
        for text, factor in DESCRIPTIONS.items():
            x, y = r["free constants"][factor], r["one strength"]["heat"]["planned"][factor]
            found = {k: r["selection"][k][factor] for k in MISSING}
            rows.append([steel, text, minus(x["ratio"]), minus(x["normal"]["limit"])])
            rows[-1] += [minus(v["drawn"][-1]) for v in found.values()]
            exact.append([steel, text, minus(y["ratio"], 2), minus(y["normal"][0], 2)])
            for k, v in found.items():
                exact[-1] += [
                    minus(v["exact"]["largest"][k], 2),
                    percent(v["exact"]["power"][k]),
                ]
    return once(rows), once(exact)


def forms(results, groups=STEELS):
    """The p values of the exact test with other curves and other distributions of the scatter."""
    rows = []
    for name, steel in groups.items():
        kinds = results[name]["one strength"]
        for unit in ("heat", "heat and temperature"):
            for text, factor in DESCRIPTIONS.items():
                if unit in kinds:
                    words = f"{text}, for each temperature" if "heat" in kinds else text
                    found = [
                        chance(kinds[unit][curve][factor][e][1])
                        if "normal" in kinds[unit][curve].get(factor, {})
                        # no factor on strength: the limit of the ratio has no meaning. Or no heats
                        # with enough tests
                        else "–"
                        for curve, e in FORMS.values()
                    ]
                    rows.append([steel, text if unit == "heat" else words, *found])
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
        "Tests with an exponent for each heat": "simulated ratios",
        "Exact test": "simulated scatter",
        "Permutation test": "permutations",
    }
    return [[text, f"{settings[k]:,}", f"{1 / (settings[k] + 1):.1g}"] for text, k in tests.items()]


def enough(results, groups=STEELS):
    """The heats with enough tests for each curve of the exact test."""
    rows = []
    for name, steel in groups.items():
        kinds = results[name]["one strength"]
        kind = kinds.get("heat", kinds["heat and temperature"])
        found = [kind[x]["both factors"]["units"] for x in ("planned", "fewer terms", "more terms")]
        rows.append([steel, results[name]["heats"], *found])
    return rows


def small_power(sets):
    """Power of the tests with free constants that do not reject, also for small differences."""
    rows = []
    for name, steel in SINGLE.items():
        for variant, words in (("as planned", ""), ("one degree more", ", one degree more")):
            for text, factor in DESCRIPTIONS.items():
                x = sets[name][variant]["free constants"][factor]
                if "power" in x:
                    values = (percent(x["power"][s]) for s in SMALL_SPREADS)
                    rows.append([steel, text + words, *values])
    return rows


def alone(results):
    """Predicted fractions within single grades."""
    rows = []
    for name, steel in SINGLE.items():
        for label, text in QUANTITIES.items():
            e = results[name]["effects"][label]
            found = (e["composition alone"], *(e["predicted"][k] for k in ("linear", "nonlinear")))
            cells = (minus(x, 2) for x in found)
            rows.append([f"{steel}, {results[name]['compositions']} compositions", text, *cells])
    return rows


def neighbours(sets):
    """The fraction of the strength that the parameters and the mean of the grade predict."""
    rows = []
    for name, steel in STEELS.items():
        found = [sets[name].get(v, {}).get("effects", {}).get("strength") for v, _ in DEGREES]
        if all(found) and all(e["grades"] for e in found):
            rows.append([steel, "all parameters", *(e["predicted"]["linear"] for e in found)])
            means = (e["grades"]["other heats of the grade"] for e in found)
            rows.append([steel, "mean of the grade", *means])
    return [[steel, text, *(minus(x, 2) for x in found)] for steel, text, *found in rows]


def constants(results):
    """The comparisons with independent and with correlated constants of a heat."""
    rows = []
    for name, steel in STEELS.items():
        r = results[name]
        planned = r["aicc"]["m"] - r["aicc"]["k"]
        rows.append([steel, *(minus(x) for x in (planned, gap(r, False), gap(r)))])
        for kind in ("independent", "correlated"):
            x = r["P20"][kind]
            rows[-1].append(f"{minus(x['ratio'])} ({minus(x['limit'])})")
    return rows


def predicted(results, sets):
    """Predicted fractions, for compositions and for grades left out."""
    rows = []
    for name, steel in STEELS.items():
        for label, text in QUANTITIES.items():
            e = results[name]["effects"][label]
            found = [x[label]["predicted"]["linear"] for x in evaluable(sets[name])]
            kinds = e["grades"] or {}
            rows.append(
                [steel, text, minus(e["composition alone"], 2), minus(e["predicted"]["linear"], 2)]
                + [" to ".join(dict.fromkeys(minus(x(found), 2) for x in (min, max)))]
                + [
                    minus(kinds[k], 2) if kinds else "–"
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
                every = [x[label]["within"]["parameters"] for x in evaluable(sets[name])]
                worst = max(x[key]["p"] for x in every)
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
    lives, pairs = missing(first, {n: STEELS[n] for n in STEELS if "life" in n})
    single = {n: sets[n]["as planned"] for n in SINGLE}
    stopped = missing(single, SINGLE)[0]
    every = list(VARIANTS)[:3]  # the variants in which a single grade is tested
    small = {n: sets[n]["as planned"] for n in SMALL}
    size = {n: f"{SMALL[n]}, {r['heats']} heats, {r['tests']} tests" for n, r in small.items()}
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
                "Grades",
                "Strength",
                "Exponent, equal stress",
                "Exponent, equal life or rate",
                "Strength, within the grades",
                "Exponent, equal life, within the grades",
            ],
            [
                [
                    STEELS[n],
                    r["heats"],
                    r["tests"],
                    r["effects"]["strength"]["within"]["grades"],
                    *(percent(r["effects"][k]["spread"]) for k in QUANTITIES),
                    *(
                        percent(r["effects"][k]["within"]["spread"])
                        if r["effects"][k]["grades"]
                        else "–"
                        for k in SHOWN
                    ),
                ]
                for n, r in first.items()
            ],
        ),
        "tests": (["Group", *OUTCOMES], once(tests(first))),
        "grades": (
            [
                "Grade",
                "Heats",
                "Tests",
                "Temperature, °C",
                "Stress, MPa",
                "Degree of the polynomial",
                "Strength",
                "Exponent, equal stress",
                "Exponent, equal life",
            ],
            [
                [SINGLE[n], r["heats"], r["tests"]]
                + [" to ".join(f"{x:.0f}" for x in r[k]) for k in ("celsius", "stress")]
                + [r["degree"], *(percent(r["effects"][k]["spread"]) for k in QUANTITIES)]
                for n, r in single.items()
            ],
        ),
        "grades-tests": (["Grade", *OUTCOMES], once(tests(single, SINGLE))),
        "grades-free": (["Grade", "Description", *every], once(free(sets, SINGLE, every))),
        "grades-missing": (["Grade", *MISSED], stopped),
        "grades-forms": (["Grade", "Description", *FORMS], once(forms(single, SINGLE))),
        "grades-enough": (
            ["Grade", "Heats", "As planned", "Fewer terms", "More terms"],
            enough(single, SINGLE),
        ),
        "grades-power": (
            ["Grade", "Description", *(percent(float(s)) for s in SMALL_SPREADS)],
            once(small_power(sets)),
        ),
        "grades-predicted": (
            [
                "Grade",
                "Quantity",
                "From composition alone",
                "From all parameters",
                "From all parameters, nonlinear",
            ],
            once(alone(single)),
        ),
        "free": (["Group", "Description", *VARIANTS], once(free(sets, STEELS | SMALL))),
        "forms": (["Group", "Description", *FORMS], once(forms(first))),
        "missing": (["Group", *MISSED], lives),
        "missing-pairs": (
            [
                "Group",
                "Description",
                "Ratio of the data",
                "Limit",
                "Largest simulated ratio, lives below the longest one of the heat",
                "Rejected",
                "The same, longest one of the heat at the temperature",
                "Rejected",
            ],
            pairs,
        ),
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
        "smaller": (["Group", *OUTCOMES], once(tests(small, size))),
        "enough": (["Group", "Heats", "As planned", "Fewer terms", "More terms"], enough(first)),
        "neighbours": (
            ["Group", "From", *(k for k, v in VARIANTS.items() if v in DEGREES)],
            once(neighbours(sets)),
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
                "From composition alone",
                "From all parameters",
                "The same, all variants",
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
                "Parameters examined",
                "Strength",
                "Exponent, equal stress",
                "Exponent, equal life or rate",
            ],
            [
                [STEELS[n], first[n]["compositions"], len(e["strength"]["within"]["parameters"])]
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


def marks(sets, label, key):
    """2: association established. 1: criteria met in some variant. 0: in none."""
    return 2 if established(sets, label, key) else int(count(sets, label, key) > 0)


def everywhere(sets, label, key):
    """1: t above the limit of the permutation over all compositions in every variant."""
    return int(above(sets, label, key) == len(evaluable(sets)))


def slopes(row, sets, mark, part):
    """Slope, t value and mark of each parameter that has a mark for any quantity."""
    found = {}
    for key in row["parameters"]:
        level = [mark(sets, label, key) for label in QUANTITIES]
        if any(level):
            found[key] = {
                label: [round(part(row["effects"][label])[key][v], 4) for v in ("slope", "t")] + [m]
                for label, m in zip(QUANTITIES, level, strict=True)
            }
    return found


def group(sets):
    """Values of the graphs for one group."""
    row, more = sets["as planned"], sets["one degree more"]["free constants"]
    effects, kinds = row["effects"], row["one strength"]
    grades = ("other heats of the grade", "grade left out")
    several = effects["strength"]["grades"]
    return {
        "curves": row["curves"],
        "values": {
            x: [[round(v, 4) for v in line] for line in e["values"]] for x, e in effects.items()
        },
        "grades": {
            x: [round(e["grades"][k], 2) for k in grades] if e["grades"] else None
            for x, e in effects.items()
        },
        "predicted": {x: round(e["predicted"]["linear"], 2) for x, e in effects.items()},
        "within": slopes(row, sets, marks, lambda e: e["within"]["parameters"]),
        "all": slopes(row, sets, everywhere, lambda e: e["parameters"]) if several else None,
        "tests": {
            f: [[round(v, 1) for v in (x["ratio"], x["normal"]["limit"])] for x in (y, more[f])]
            for f, y in row["free constants"].items()
        },
        "power": {
            unit: {
                f: [[round(100 * float(s)), round(100 * v, 1)] for s, v in x["power"].items()]
                for f, x in kinds[unit]["planned"].items()
            }
            for unit in ("heat", "heat and temperature")
            if unit in kinds
        },
    }


def main():
    """Writes both files."""
    sets = json.loads((DRAFT / "results.json").read_text(encoding="utf-8"))
    groups = {name: group(sets[name]) for name in STEELS}
    groups["settings"] = {"groups": sets["settings"]["simulated groups"]}
    for name, value in (("heats", groups), ("heats-tables", {"tables": tables(groups, sets)})):
        text = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
        (HERE / f"{name}.json").write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
