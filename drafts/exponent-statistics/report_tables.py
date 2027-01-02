"""Tables of record.md."""

import numpy as np
from descriptions import FACTORS, SMALL, SPREADS
from evaluate import LABELS, WITHIN
from results import (
    FIRST,
    GRADE91,
    LEVEL,
    MORE,
    REGRESSION,
    STEELS,
    above,
    better,
    count,
    established,
    evaluable,
    gap,
    listed,
    percent,
    rejected,
    signed,
    small,
    span,
    table,
    units,
)

from study import GRADES, NAMES, PLANNED

OTHERS = (PLANNED[1], PLANNED[3])  # variants with other tests


def groups(data):
    """Tests, heats, and the range of the exponent."""
    rows = []
    for n in NAMES:
        r = data[n][FIRST]
        e, (_, same) = r["exponents"], r["repeated"]
        last = ("kmqd" if "kmq" in r["aicc"] else "kmd") + ", correlated"
        low, high = (round(x) for x in r["celsius"])
        rows.append(
            [
                n,
                r["heats"],
                r["compositions"],
                r["tests"],
                low if low == high else f"{low} to {high}",
                f"{r['stress'][0]:.0f} to {r['stress'][1]:.0f}",
                f"{e['lowest']:.1f} to {e['highest']:.1f} ({e['median']:.1f})",
                f"{100 * e['from stress and temperature']:.0f} %",
                f"{100 * e['from life and temperature']:.0f} %",
                f"{r['scatter'][last]:.2f} ({same:.2f})"
                if same
                else f"{r['scatter'][last]:.2f} (−)",
            ]
        )
    return table(
        [
            "Group",
            "Heats",
            "Compositions",
            "Tests",
            "Temperature, °C",
            "Stress, MPa",
            "Exponent, 5 % to 95 % (median)",
            "Variance from stress and temperature",
            "Variance from life (or rate) and temperature",
            "Scatter of ln life or ln rate (repeated tests)",
        ],
        rows,
    )


def single(data):
    """P19: comparison of the two single factors."""
    rows = []
    for n in NAMES:
        r, sets = data[n][FIRST], [x for x in data[n].values() if x["heats"] > 4]
        numbers = [r["aicc"]["m"] - r["aicc"]["k"], gap(r, False), gap(r)]
        cells = [signed(x, "{:.0f}") for x in numbers]
        rows.append([n, *cells, span([gap(x) for x in sets], "{:.0f}"), better(r)])
    return table(
        [
            "Group",
            "As planned",
            "With an activation energy for each heat",
            "The same with correlated constants",
            "The same, all variants",
            "Better single factor with correlated constants",
        ],
        rows,
    )


def likelihood(x):
    """Ratio of a test, its limit and the p value."""
    return f"{x['ratio']:.1f} ({x['limit']:.1f}), p = {small(x['p'])}"


def own(x):
    """Test with free constants: ratio, limit and p value for normally distributed scatter."""
    return likelihood({"ratio": x["ratio"], **x["normal"]})


def plain(factor):
    """Name of a description in a row."""
    return f"one {factor}".replace("one both", "both")


def descriptions(data):
    """Tests of the three descriptions with free constants of each heat, and P20."""
    rows = []
    for n in NAMES:
        r = data[n][FIRST]
        found = [r["free constants"][f] for f in FACTORS]
        rows.append(
            [n, listed(x["degrees of freedom"] for x in found)]
            + [own(x) for x in found]
            + [likelihood(r["P20"][k]) for k in ("independent", "correlated")]
        )
    return table(
        [
            "Group",
            "Degrees of freedom of the three descriptions",
            *names(),
            "Both factors, normally distributed constants, independent (P20 as planned)",
            "The same with correlated constants",
        ],
        rows,
    )


def names():
    """Headings of the three descriptions."""
    return [f"One {f}".replace("One both", "Both") for f in FACTORS]


def freeforms(data):
    """p values of the tests with free constants, for other scatter and in the variants."""
    rows = []
    for n in NAMES:
        for f in FACTORS:
            x, more = data[n][FIRST]["free constants"][f], data[n][MORE]["free constants"][f]
            other = [data[n].get(v, {}).get("free constants", {}).get(f) for v in OTHERS]
            rows.append(
                [n, f"one {f}".replace("one both", "both")]
                + [strong(x["normal"]["p"]), strong(x["t"]["p"]), strong(more["normal"]["p"])]
                + [strong(y["normal"]["p"]) if y else "" for y in other]
            )
    return table(
        [
            "Group",
            "Description",
            "As planned",
            "Scatter with a t distribution",
            "One degree more",
            "Lives from 100 h",
            "From 12 tests",
        ],
        rows,
    )


def freepower(data):
    """Power of the tests with free constants that do not reject."""
    rows = [
        [
            n,
            f"one {f}".replace("one both", "both") + f", {v}" * (v != FIRST),
            own(x),
            rejected(x["power"]),
        ]
        for n in NAMES
        for v, r in data[n].items()
        for f, x in r["free constants"].items()
        if "power" in x
    ]
    return table(["Group", "Description", "Ratio (limit), p value", "Rejected, %"], rows)


def selected(data, groups=STEELS[:3]):
    """Tests of lives of which the long ones are missing, if the exponents do not differ."""
    words = {"heat": "longest life of the heat", "series": "of the heat at the temperature"}
    rows = []
    for n in groups:
        for scenario, found in data[n][FIRST]["selection"].items():
            for f, x in found.items():
                rows.append(
                    [
                        n,
                        words[scenario],
                        f"one {f}".replace("one both", "both"),
                        f"{x['ratio']:.0f}",
                        f"{x['drawn'][-1]:.0f}",
                        strong(x["p"]),
                        f"{x['exact']['ratio']:.2f}",
                        f"{x['exact']['largest'][scenario]:.2f}",
                        f"{100 * x['exact']['power'][scenario]:.0f} %",
                    ]
                )
    return table(
        [
            "Group",
            "Lives are below the",
            "Description",
            "Free constants: observed ratio",
            "Largest simulated ratio",
            "p value",
            "Exact test: observed ratio",
            "Largest simulated ratio",
            "Simulated groups rejected",
        ],
        rows,
    )


def onegrade(data):
    """The grades that are tested by themselves, and the spread of their heats."""
    rows = []
    for n in GRADES:
        r = data[n][FIRST]
        low, high = (round(x) for x in r["celsius"])
        rows.append(
            [n, r["heats"], r["tests"], f"{low} to {high}"]
            + [f"{r['stress'][0]:.0f} to {r['stress'][1]:.0f}", r["degree"]]
            + [f"{100 * r['effects'][label]['spread']:.0f} %" for label in LABELS]
        )
    head = ["Grade", "Heats", "Tests", "Temperature, °C", "Stress, MPa", "Degree of the curve"]
    return table(head + [f"Standard deviation, {label}" for label in LABELS], rows)


def onegradefree(data):
    """Tests with free constants within one grade."""
    rows = []
    for n in GRADES:
        for f in FACTORS:
            x, more = (data[n][v]["free constants"][f] for v in (FIRST, MORE))
            power_ = rejected(x["power"], SMALL + SPREADS[1:]) if "power" in x else ""
            rows.append([n, plain(f), own(x), strong(x["t"]["p"]), own(more), power_])
    return table(
        [
            "Grade",
            "Description",
            "As planned",
            "p value with a t distribution",
            "One degree more",
            "Rejected, %",
        ],
        rows,
    )


def onegradepredicted(data):
    """Predicted fractions within one grade."""
    rows = []
    for n in GRADES:
        for label in LABELS:
            cells = []
            for v in (FIRST, MORE):
                e = data[n][v]["effects"][label]
                found = (e["composition alone"], *e["predicted"].values())
                cells += [signed(x) for x in found]
            rows.append([n, label, *cells])
    words = ("composition alone", "all parameters", "all parameters, nonlinear")
    return table(
        ["Grade", "Quantity", *words, *(f"{w}, one degree more" for w in words)],
        rows,
    )


def onegradeexact(data):
    """Exact tests within one grade."""
    rows = []
    for n in GRADES:
        for unit, kinds in units(data, n).items():
            for f in FACTORS:
                forms = {k: kinds[k] for k in ("planned", "fewer terms", "more terms")}
                cells = [
                    strong(x[f]["normal"][1]) if "normal" in x.get(f, {}) else ""
                    for x in forms.values()
                ]
                x = kinds["planned"][f]
                rows.append([n, unit, plain(f), x["units"], *cells, rejected(x["power"])])
    return table(
        [
            "Grade",
            "Unit",
            "Description",
            "Units",
            "As planned",
            "Fewer terms",
            "More terms",
            "Rejected, %",
        ],
        rows,
    )


def onegradeselected(data):
    """Tests within one grade for lives of which the long ones are missing."""
    return selected(data, GRADES)


def outcome(found):
    """Ratio of the exact test, its limit and the p value."""
    return f"{found['ratio']:.2f} ({found['normal'][0]:.2f}), p = {small(found['normal'][1])}"


def strict(data):
    """Exact tests with the planned curve and data."""
    rows = []
    for n in NAMES:
        for unit, kinds in units(data, n).items():
            x = kinds["planned"]["both factors"]
            rows.append(
                [n, unit if "heat" in data[n][FIRST]["one strength"] else "heat", x["units"]]
                + [x["pairs"], x["free"], f"{x['scatter']:.2f}"]
                + [outcome(kinds["planned"][f]) for f in FACTORS]
            )
    return table(
        [
            "Group",
            "Unit",
            "Units",
            "Pairs",
            "Degrees of freedom",
            "Scatter of ln life or ln rate",
            *names(),
        ],
        rows,
    )


def temperatures(data):
    """Exact tests at single temperatures."""
    rows = []
    for n in STEELS[:3]:
        for place, found in data[n][FIRST]["one strength"]["heat and temperature"].items():
            if "°C" not in place:
                continue
            x = found["both factors"]
            rows.append([n, place, x["units"], x["free"], *(outcome(found[f]) for f in FACTORS)])
    return table(
        [
            "Group",
            "Temperature",
            "Heats",
            "Degrees of freedom",
            *names(),
        ],
        rows,
    )


def power(data):
    """Power of the exact test: p value, and how often simulated groups are rejected."""
    rows = []
    for n in NAMES:
        q = "" if "kmq" not in data[n][FIRST]["aicc"] else "q"
        sd = data[n][FIRST]["sd"]["m" + q + "d, correlated"]["d"]
        for unit, kinds in units(data, n).items():
            name = unit if "heat" in data[n][FIRST]["one strength"] else "heat"
            wide = data[n][FIRST]["scatter"]["km" + q + "d, correlated"]
            first, second = [n, f"{100 * sd:.0f} %", name], ["", "", ""]
            first.append(f"{kinds['planned']['both factors']['scatter']:.2f}")
            second.append(f"{wide:.2f}")
            for f in FACTORS:
                x = kinds["planned"][f]
                p = "rejected" if x["normal"][1] <= LEVEL else f"p = {small(x['normal'][1])}"
                first.append(f"{rejected(x['power'])} ({p})")
                second.append(rejected(x[REGRESSION]))
            rows += [first, second]
    return table(
        [
            "Group",
            "Standard deviation of d, estimated",
            "Unit",
            "Scatter",
            *names(),
        ],
        rows,
    )


def strong(p):
    """p value, in bold where the description is rejected."""
    return f"**{small(p)}**" if p <= LEVEL else small(p)


def conditions(data):
    """p values of the exact test with other conditions."""
    rows = []
    for n in STEELS:
        for unit, kinds in units(data, n).items():
            for factor in FACTORS:
                one = {
                    v: data[n].get(v, {}).get("one strength", {}).get(unit, {}).get("planned", {})
                    for v in OTHERS
                }
                rows.append(
                    [n, unit if "heat" in data[n][FIRST]["one strength"] else "heat"]
                    + [f"one {factor}".replace("one both", "both")]
                    + [
                        strong(kinds["planned"][factor][x][1])
                        for x in ("normal", "t", "larger at low stress")
                    ]
                    + [
                        strong(kinds[x][factor]["normal"][1])
                        if "normal" in kinds[x][factor]
                        else ""
                        for x in ("fewer terms", "more terms")
                    ]
                    + [
                        strong(kinds["ratio up to 5"][factor]["normal"][1])
                        if factor in kinds["ratio up to 5"]
                        else ""
                    ]
                    + [
                        strong(x[factor]["normal"][1]) if "normal" in x.get(factor, {}) else ""
                        for x in one.values()
                    ]
                )
    return table(
        [
            "Group",
            "Unit",
            "Description",
            "As planned",
            "Scatter with a t distribution",
            "Scatter larger at low stress",
            "Curve with fewer terms",
            "Curve with more terms",
            "Strength ratio up to 5",
            "Lives from 100 h",
            "From 12 tests",
        ],
        rows,
    )


def spreads(data):
    """Differences between heats and how much of them the parameters predict."""
    rows = []
    for n in STEELS:
        sets = data[n]
        for label in LABELS:
            e = sets[FIRST]["effects"][label]
            other = [x[label]["predicted"] for x in evaluable(sets)]
            rows.append(
                [
                    n,
                    label,
                    f"{100 * e['spread']:.0f} %",
                    f"{100 * e['within']['spread']:.0f} %" if e["grades"] else "",
                    f"{100 * e['within']['detectable']:.0f} %",
                    f"{e['composition alone']:.2f}".replace("-", "−"),
                    f"{e['predicted']['linear']:.2f}".replace("-", "−"),
                    f"{e['predicted']['nonlinear']:.2f}".replace("-", "−"),
                    span([p["linear"] for p in other]),
                    f"{e['most']:.2f}",
                    *(
                        (
                            f"{e['grades'][k]:.2f}".replace("-", "−")
                            for k in ("other heats of the grade", "grade left out")
                        )
                        if e["grades"]
                        else ("", "")
                    ),
                ]
            )
    return table(
        [
            "Group",
            "Quantity",
            "Standard deviation between heats",
            "The same within the grades",
            "Detectable slope within the grades",
            "Predicted from composition alone, linear",
            "Predicted from all parameters, linear",
            "The same, nonlinear",
            "Linear, all variants",
            "Largest possible",
            "Mean of the other heats of the grade",
            "Grade left out, linear",
        ],
        rows,
    )


def grades(data):
    """Grades, and the parameters that vary within them."""
    rows = []
    for n in (*STEELS, GRADE91):
        r = data[n][FIRST]
        w = r["effects"]["strength"]["within"]
        left = [k for k, x in w["part"].items() if x < WITHIN]
        rows.append(
            [
                n,
                w["grades"],
                f"{w['compositions']} of {r['compositions']}",
                len(w["parameters"]),
                ", ".join(left) or "none",
            ]
        )
    return table(
        [
            "Group",
            "Grades",
            "Compositions with another one of their grade",
            "Parameters examined",
            "Parameters that cannot be examined",
        ],
        rows,
    )


def parameters(data):
    """Effects within the grades that meet the criteria in at least one variant."""
    rows = []
    for n in (*STEELS, GRADE91):
        sets, total = data[n], len(evaluable(data[n]))
        first = sets[FIRST]
        for key in first["parameters"]:
            number = [count(sets, label, key) for label in LABELS]
            if not any(number):
                continue
            cells = []
            for label, k in zip(LABELS, number, strict=True):
                x = first["effects"][label]["within"]["parameters"][key]
                text = f"{percent(x['slope'], label)} %, p = {small(x['p'])}"
                text += f", {k} of {total}" if k else ""
                cells.append(
                    f"**{text}**" if established(sets, label, key) else text if k else f"({text})"
                )
            sd = first["parameters"][key][3] * first["effects"]["strength"]["within"]["part"][key]
            rows.append([n, key, f"{sd:.2g}", *cells])
    return table(["Group", "Parameter", "Standard deviation within the grades", *LABELS], rows)


def associations(data):
    """Slopes over all compositions, as a description."""
    rows = []
    for n in STEELS[1:3]:
        sets, total = data[n], len(evaluable(data[n]))
        first = sets[FIRST]
        for key in first["parameters"]:
            number = [above(sets, label, key) for label in LABELS]
            if not any(k == total for k in number):
                continue
            cells = [
                percent(first["effects"][label]["parameters"][key]["slope"], label)
                + " %"
                + (" *" if k == total else "")
                for label, k in zip(LABELS, number, strict=True)
            ]
            low, _, high, sd = first["parameters"][key]
            part = first["effects"]["strength"]["within"]["part"][key]
            rows.append(
                [n, key, f"{low:.4g} to {high:.4g}", f"{sd:.2g}", f"{100 * part:.0f} %", *cells]
            )
    return table(
        ["Group", "Parameter", "Range", "Standard deviation", "Part within the grades", *LABELS],
        rows,
    )


def onestep(data):
    """Effects within the grades when the parameter enters the regression of the tests itself."""
    rows = []
    for n in STEELS:
        for label in LABELS:
            found = data[n][FIRST]["effects"][label]["within"]["parameters"]
            for key, x in found.items():
                if "one step" not in x:
                    continue
                y = x["one step"]
                factor = 100 if "exponent" in label else 100 * np.exp(y["slope"])
                rows.append(
                    [
                        n,
                        label,
                        key,
                        percent(x["slope"], label) + " %",
                        f"{percent(y['slope'], label)} ± {factor * y['error']:.0f} %",
                    ]
                )
    return table(
        [
            "Group",
            "Quantity",
            "Parameter",
            "Slope from the values of the compositions",
            "Slope in the regression of the tests",
        ],
        rows,
    )


def false(data):
    """How often the two tests declare an effect that does not exist."""
    rows = []
    for n in STEELS[1:3]:
        for part, (every, inside) in data[n][FIRST]["false declarations"].items():
            rows.append(
                [n, f"{100 * float(part):.0f} %", f"{100 * every:.0f} %", f"{100 * inside:.0f} %"]
            )
    return table(
        [
            "Group",
            "Part of the variance between the grades",
            "Permutation between all compositions",
            "Permutation within the grades",
        ],
        rows,
    )


def durations(data):
    """Spread of strength between heats at two lives, in series that contain both."""
    rows = []
    for n in STEELS:
        x = data[n][FIRST]["series"]
        rows.append([n, x["series"], *(f"{v:.2f}" for v in x["spread"])])
    return table(["Group", "Series", "Short life", "Long life"], rows)


def outcomes(data):
    """Logistic regression."""
    rows = []
    for n in STEELS:
        b = data[n][FIRST]["breakdown"]
        key, _, p = b["largest"]
        rows.append([n, f"{b['yes']} of {b['compositions']}", key, f"{p:.2f}", f"{b['area']:.2f}"])
    return table(
        [
            "Group",
            "Compositions with early loss of strength",
            "Parameter with the largest score",
            "Adjusted p value",
            "Area under the curve, left out",
        ],
        rows,
    )
