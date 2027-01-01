"""Writes the numbers of results.json into record.md, assumptions.md and theory.html.

Tables stand between <!-- name --> and <!-- /name -->, single numbers between <!-- =name --> and
<!-- = -->. In the page the results stand in the element with the id "data".
"""

import csv
import json
import re
from pathlib import Path

import numpy as np
from evaluate import FACTORS, LABELS, NAMES, PLANNED, TESTS, WITHIN

HERE = Path(__file__).parent
STEELS = ("2.25Cr, life", "9Cr, life", "12Cr, life", "304 at 593 °C, rate")
GRADE91 = "modified 9Cr-1Mo, rate"
FIRST = PLANNED[0]
P20, LIFE, STRESS = TESTS  # names of the tests of a free exponent
REGRESSION = "power, scatter of the regression"
SHORT = ("2", "9", "12", "304", "r2", "m9")  # of the groups, in the names of single numbers


def evaluable(sets):
    """Variants with effects, for a group with enough heats."""
    return [x["effects"] for x in sets.values() if "effects" in x and x["heats"] > 4]


def count(sets, label, key, what="met"):
    """Number of variants in which the effect meets the criteria, or is established."""
    return sum(
        e[label]["within"]["parameters"].get(key, {}).get(what, False) for e in evaluable(sets)
    )


def established(sets, label, key):
    """Whether the effect meets the criteria at the level for all groups in every variant."""
    return count(sets, label, key, "established") == len(evaluable(sets))


def above(sets, label, key):
    """Number of variants in which t exceeds the limit of the permutation over all compositions."""
    return sum(e[label]["parameters"].get(key, {}).get("p", 1) <= 0.05 for e in evaluable(sets))


def signed(value, form="{:.2f}"):
    """Number with a minus sign."""
    return form.format(value).replace("-", "−")


def small(p):
    """p value, at least the smallest one that the number of draws permits."""
    return f"{p:.3f}" if p >= 0.0095 else f"{p:.4f}".rstrip("0")


def percent(slope, label="strength"):
    """Effect in %. Strength: from the logarithm. Exponent: the effect is a relative change."""
    value = 100 * (slope if "exponent" in label else np.expm1(slope))
    return f"{value:+.0f}".replace("-", "−").replace("−0", "0").replace("+0", "0")


def table(head, rows):
    """Table in Markdown."""
    lines = [head, ["---"] * len(head), *rows]
    return "\n".join("| " + " | ".join(map(str, line)) + " |" for line in lines)


def most(value, digits=0):
    """A number after "at most", rounded up."""
    step = 10**digits
    return f"{np.ceil(round(value * step, 6)) / step:.{digits}f}"


def power_of_ten(value):
    """The smallest power of ten that is not below a number."""
    raised = str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹")
    return "10" + str(int(np.ceil(np.log10(value)))).translate(raised)


def span(values, form="{:.2f}"):
    """Smallest and largest of some numbers."""
    low, high = form.format(min(values)), form.format(max(values))
    return (low if low == high else f"{low} to {high}").replace("-", "−")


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


def gap(row, joint=True):
    """AICc with a factor on strength minus AICc with a factor on time, each with q."""
    if "kmq" not in row["aicc"]:
        return row["aicc"]["m"] - row["aicc"]["k"]
    end = ", correlated" if joint else ""
    return row["aicc"]["mq" + end] - row["aicc"]["kq" + end]


def better(row):
    """Which single factor has the lower AICc by more than 10, if the constants are correlated."""
    return "strength" if gap(row) < -10 else "time" if gap(row) > 10 else "not distinguished"


def free(row, test):
    """Likelihood ratio of a free exponent in a variant, with correlated constants."""
    base = TESTS[test] + ("q" if "kmq" in row["aicc"] else "")
    null = base + ", correlated" if len(base) > 1 else base
    return row["minus2ll"][null] - row["minus2ll"][base + "d, correlated"]


def likelihood(x):
    """Likelihood ratio, its limit and the p value."""
    return f"{x['ratio']:.1f} ({x['limit']:.1f}), p = {small(x['p'])}"


def factors(data):
    """P19, P20 and the two tests of equal exponents."""
    rows = []
    for n in NAMES:
        r = data[n][FIRST]
        rows.append(
            [
                n,
                signed(r["aicc"]["m"] - r["aicc"]["k"], "{:.0f}"),
                signed(gap(r), "{:.0f}"),
                better(r),
                *(likelihood(r[k]) for k in (P20, LIFE, STRESS)),
            ]
        )
    return table(
        [
            "Group",
            "AICc, strength minus time, as planned (P19)",
            "The same with an activation energy for each heat",
            "Better single factor in the second comparison",
            "Free exponent beside both factors (P20)",
            "Free exponent beside a factor on strength (equal exponents at equal life)",
            "Free exponent beside a factor on time (equal exponents at equal stress)",
        ],
        rows,
    )


def covariance(data):
    """The same comparisons with independent and with correlated constants, and in all variants."""
    rows = []
    for n in NAMES:
        r, sets = data[n][FIRST], [x for x in data[n].values() if x["heats"] > 4]
        cells = [signed(gap(r, False), "{:.0f}"), signed(gap(r), "{:.0f}")]
        cells += [span([gap(x) for x in sets], "{:.0f}")]
        for k in (P20, LIFE):
            cells += [f"{abs(r[k]['independent']):.1f}", f"{r[k]['ratio']:.1f}"]
            cells += [span([free(x, k) for x in sets], "{:.1f}")]
        rows.append([n, *cells])
    kinds = ("independent", "correlated", "correlated, all variants")
    names = ("AICc, strength minus time", "P20", "Equal exponents at equal life")
    return table(["Group", *(f"{x}: {k}" for x in names for k in kinds)], rows)


def outcome(found):
    """Ratio of the exact test, its limit and the p value."""
    return f"{found['ratio']:.2f} ({found['normal'][0]:.2f}), p = {small(found['normal'][1])}"


def units(data, n):
    """The two kinds of unit that were evaluated. With one temperature they are the same."""
    kinds = data[n][FIRST]["one strength"]
    return {k: kinds[k] for k in ("heat", "heat and temperature") if k in kinds}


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
            *(f"One {f}".replace("One both", "Both") for f in FACTORS),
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
            *(f"One {f}".replace("One both", "Both") for f in FACTORS),
        ],
        rows,
    )


def rejected(power):
    """Fraction of the simulated groups that a test rejects, in %, without that for equal
    exponents."""
    return " / ".join(f"{100 * v:.0f}" for v in list(power.values())[1:])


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
                p = "rejected" if x["normal"][1] <= 0.01 else f"p = {small(x['normal'][1])}"
                first.append(f"{rejected(x['power'])} ({p})")
                second.append(rejected(x[REGRESSION]))
            rows += [first, second]
    return table(
        [
            "Group",
            "Standard deviation of d, estimated",
            "Unit",
            "Scatter",
            *(f"One {f}".replace("One both", "Both") for f in FACTORS),
        ],
        rows,
    )


def likelihoodpower(data):
    """Power of the likelihood ratios that are not rejected."""
    words = {P20: "both factors (P20)", LIFE: LIFE, STRESS: STRESS}
    rows = [
        [n, words[k] + f", {v}" * (v != FIRST), small(x[k]["p"]), rejected(x[k]["power"])]
        for n in NAMES
        for v, x in data[n].items()
        for k in TESTS
        if "power" in x.get(k, {})
    ]
    return table(["Group", "Description", "p value", "Rejected, %"], rows)


def strong(p):
    """p value, in bold where the description is rejected."""
    return f"**{small(p)}**" if p <= 0.01 else small(p)


def conditions(data):
    """p values of the exact test with other conditions."""
    rows = []
    for n in STEELS:
        for unit, kinds in units(data, n).items():
            for factor in ("factor on strength", "both factors"):
                one = {
                    v: data[n].get(v, {}).get("one strength", {}).get(unit, {}).get("planned", {})
                    for v in (PLANNED[1], PLANNED[3])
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
                    + [strong(kinds["ratio up to 5"][factor]["normal"][1])]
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
    """Differences between heats and how much of them composition and treatment predict."""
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
            "Predicted, linear",
            "Predicted, nonlinear",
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


def listed(values):
    """Some values in a sentence."""
    *most, last = map(str, values)
    return f"{', '.join(most)} and {last}" if most else last


def numbers(data):
    """Single numbers of the text."""
    first = {n: data[n][FIRST] for n in NAMES}
    large = [first[n] for n in STEELS]
    ferrite = large[:3]
    key = "largest ratio of strengths"
    widest = [r[key] for n in NAMES for r in data[n].values() if key in r]
    out = {
        "heats": sum(r["heats"] for r in first.values()),
        "tests": f"{sum(r['tests'] for r in first.values()):,}",
        "ratio": span(
            [r["exponents"]["highest"] / r["exponents"]["lowest"] for r in large], "{:.0f}"
        ),
        "share": span(
            [100 * r["exponents"]["from stress and temperature"] for r in large], "{:.0f}"
        ),
        "lifeshare": span(
            [100 * r["exponents"]["from life and temperature"] for r in large], "{:.0f}"
        ),
        "median": span([r["exponents"]["median"] for r in large], "{:.1f}"),
        "range": f"{min(r['exponents']['lowest'] for r in large):.1f} and "
        f"{max(r['exponents']['highest'] for r in large):.1f}",
        "corV": span(list(data["correlations"]["9Cr, life"].values())),
        "corNb": signed(next(iter(data["correlations"]["304 at 593 °C, rate"].values()))),
        "amplified": span([r["at other stresses"][2] for r in ferrite], "{:.1f}"),
        "amplifiedmost": f"{max(r['at other stresses'][2] for r in ferrite):.0f}",
        "reduced": span([r["at other stresses"][0] for r in large], "{:.1f}"),
        "opposite": most(100 * max(r["at other stresses"][3] for r in large)),
        "few": span([r["heats"] for r in large], "{}"),
        "many": span([len(r["parameters"]) for r in large], "{}"),
        "detectable": span(
            [100 * r["effects"][x]["within"]["detectable"] for r in large for x in LABELS], "{:.0f}"
        ),
        "widest": f"{max(widest):.1f}",
        "n2": first[STEELS[0]]["compositions"],
        "nm9": first[GRADE91]["heats"],
        "few304": data[STEELS[3]][PLANNED[3]]["heats"],
        "other": len(data["other data"]),
    }
    out |= settings(data) | singles(data, first) | exact(data) | elsewhere()
    for n, short in zip(STEELS, ("2", "9", "12", "304"), strict=True):
        r = first[n]
        out[f"r{short}"] = f"{r['mean stress']:.0f}"
        out[f"c{short}"] = signed(r["strength and exponent at equal stress"])
        out[f"low{short}"] = r["exponents"]["not positive"]
        out[f"down{short}"], out[f"downheats{short}"] = r["exponents"]["decreasing"]
        for label, name in zip(LABELS, ("s", "a", "b"), strict=True):
            e = r["effects"][label]
            out[f"{name}{short}"] = f"{100 * max(e['predicted']['linear'], 0):.0f}"
            out[f"{name}{short}all"] = span(
                [100 * max(x[label]["predicted"]["linear"], 0) for x in evaluable(data[n])],
                "{:.0f}",
            )
            out[f"d{name}{short}"] = f"{100 * e['spread']:.0f}"
            if e["grades"]:
                kinds = e["grades"]
                extra = "" if name == "s" else name
                out[f"g{extra}{short}"] = f"{100 * max(kinds['other heats of the grade'], 0):.0f}"
                out[f"o{extra}{short}"] = f"{100 * max(kinds['grade left out'], 0):.0f}"
    return out


def elsewhere():
    """Results of the draft stress-exponent, from the tables of its record.md."""
    text = (HERE / "../stress-exponent/record.md").read_text(encoding="utf-8")
    rows = [[c.strip() for c in r.split("|")[1:-1]] for r in text.splitlines() if r[:1] == "|"]
    out = {}
    for row in rows:
        if row[0] in ("665", "700") and len(row) == 8 and row[5] != "-":
            out["ni" + row[0]], out["nm" + row[0]] = (row[i].split()[0] for i in (5, 6))
        if row[0] == "30394" and row[1].startswith("5,000 h") and row[2] == "593 °C, 159 MPa":
            out["aged" + row[1].split()[3]] = row[3]
    return out


def settings(data):
    """Constants of the evaluation and of the illustrations."""
    s, x = data["settings"], data["example"]
    return {
        "draws": f"{s['permutations']:,}",
        "samples": s["simulated ratios"],
        "samplesone": s["simulated ratios"] + 1,
        "rank": s["rank of the limit"],
        "scatter": s["simulated scatter"],
        "repeats": s["simulated groups"],
        "within": f"{100 * s['part within the grades']:.0f}",
        "wider": f"{100 * s['wider part']:.0f}",
        "level": s["level"],
        "families": s["families"],
        "strict": f"{s['level'] / s['families']:.4f}",
        "gain": f"{100 * s['gain']:.0f}",
        "strongest": f"{s['largest ratio of strengths']:.0f}",
        "step": s["step of the grid"],
        "fine": s["finer step of the grid"],
        "refits": s["simulated groups, likelihood"],
        "powererror": most(50 / np.sqrt(s["simulated groups, likelihood"]), 1),
        "fewer": len(s["terms"]["fewer terms"]),
        "terms": len(s["terms"]["planned"]),
        "more": len(s["terms"]["more terms"]),
        "xn": listed(x["constant exponents"]),
        "xfall": listed(f"{100 * v:.0f}" for v in x["decrease for each decade"]),
        "xs": listed(f"{v:.0f}" for v in x["strengths"]),
        "xr1": f"{x['stress ratio'][0]:.2f}",
        "xr2": f"{x['stress ratio'][1]:.2f}",
        "xe2": listed(f"{v:.1f}" for v in x["exponents"][1]),
    }


def singles(data, first):
    """Comparison of the single factors, tests of a free exponent, and associations in Type 304."""
    choice = [better(r) for r in first.values()]
    nine = data[STEELS[1]].values()
    off = {
        n: max(abs(v[0] - r["minus2ll"][k]) for k, v in r["exact"].items())
        for n, r in first.items()
    }
    other, more = first[STEELS[3]]["other values"], data[STEELS[3]][PLANNED[2]][P20]
    three = [free(x, P20) for n in STEELS[:3] for x in data[n].values()]
    grids = [
        (kinds["planned"][f], kinds["finer grid"][f])
        for n in NAMES
        for kinds in units(data, n).values()
        for f in kinds["finer grid"]
    ]
    if any(a["normal"][1] != b["normal"][1] for a, b in grids):
        raise SystemExit("record.md says that the finer grid leaves the p values unchanged")
    out = {
        "ngroups": len(NAMES),
        "nstrength": choice.count("strength"),
        "ntime": choice.count("time"),
        "nninetime": [better(r) for r in nine].count("time"),
        "ninegap": span([gap(r) for r in nine], "{:.0f}"),
        "ninebefore": signed(gap(first[STEELS[1]], False), "{:.0f}"),
        "nineplan": f"{first[STEELS[1]]['aicc']['k'] - first[STEELS[1]]['aicc']['m']:.0f}",
        "sampling": most(max(off[n] for n in STEELS), 1),
        "samplingm9": f"{off[GRADE91]:.0f}",
        "power304": first[STEELS[3]]["one strength"]["highest power"],
        "nr2": first["2.25Cr-1Mo, rate"]["heats"],
        "search": most(
            max(abs(r[k]["ratio"] - free(r, k)) for r in first.values() for k in TESTS), 1
        ),
        "gridmost": power_of_ten(max(abs(a["ratio"] - b["ratio"]) for a, b in grids)),
        "falsemost": most(100 * max(levels(data, "0.00")), 1),
        "bothmost": most(100 * max(levels(data, "0.50", ("both factors",), True))),
        "nineindependent": f"{abs(first[STEELS[1]][P20]['independent']):.1f}",
        "ninejoint": f"{first[STEELS[1]][P20]['ratio']:.0f}",
        "three": span(three, "{:.0f}"),
        "threelimit": most(max(first[n][P20]["limit"] for n in STEELS[:3]), 1),
        "more304": f"{more['ratio']:.1f}",
        "morelimit304": f"{more['limit']:.1f}",
        "pmore304": small(more["p"]),
        "wmore304": rejected(more["power"]),
        "degree304": first[STEELS[3]]["degree"],
        "m9independent": f"{abs(first[GRADE91][P20]['independent']):.1f}",
        "more2": f"{free(data['2.25Cr-1Mo, rate'][PLANNED[2]], P20):.1f}",
        "m9variants": span([free(x, P20) for x in data[GRADE91].values()], "{:.1f}"),
        "n304": first[STEELS[3]]["tests"],
        "othertests": other["tests"],
        "otherratio": span([other[k] for k in TESTS], "{:.0f}"),
        "otherUTS": small(other["p"]["strength"]["tensile strength"]),
        "otherNb": small(other["p"]["strength"]["Nb"]),
    }
    for k, name in ((P20, "pp"), (LIFE, "pe"), (STRESS, "ps")):
        out |= {name + s: small(first[n][k]["p"]) for n, s in zip(NAMES, SHORT, strict=True)}
        out[name + "max"] = small(max(first[n][k]["p"] for n in STEELS))
    for key, name in (("tensile strength", "UTS"), ("Nb", "Nb")):
        found = [e["strength"]["within"]["parameters"][key] for e in evaluable(data[STEELS[3]])]
        out[name] = percent(found[0]["slope"])
        out["p" + name] = small(max(x["p"] for x in found))
    return out


def levels(data, spread, factors=FACTORS, free=False):
    """Fraction of the simulated groups that an exact test rejects, for one spread of the exponents.
    free: only tests in which each temperature has its own factors."""
    for n in NAMES:
        kinds = units(data, n)
        for unit, x in kinds.items():
            if not free or unit != "heat" or len(kinds) == 1:
                yield from (x["planned"][f]["power"][spread] for f in factors)


def exact(data):
    """p values of the exact test: p, group, kind of unit (h, t), factor (t, s, b), condition."""
    out, free = {}, []
    for n, short in zip(NAMES, SHORT, strict=True):
        for unit, kinds in units(data, n).items():
            for factor, letter in zip(FACTORS, "tsb", strict=True):
                name = f"p{short}{unit[0] if unit == 'heat' else 't'}{letter}"
                x = kinds["planned"][factor]
                forms = {"fewer": kinds["fewer terms"][factor], "more": kinds["more terms"][factor]}
                every = {k: v["normal"][1] for k, v in forms.items() if "normal" in v}
                every |= {"heavy": x["t"][1], "low": x["larger at low stress"][1]}
                out[name] = small(x["normal"][1])
                out |= {name + k: small(v) for k, v in every.items()}
                out[name + "max"] = small(max(x["normal"][1], *every.values()))
                out[name.replace("p", "x", 1)] = f"{x['ratio']:.1f}"
                out[name.replace("p", "l", 1)] = f"{x['normal'][0]:.1f}"
                out[name.replace("p", "w", 1)] = rejected(x["power"])
                out[name.replace("p", "v", 1)] = rejected(x[REGRESSION])
                out[name.replace("p", "w", 1) + "30"] = f"{100 * x['power']['0.30']:.0f}"
                if factor == "both factors" and unit != "heat":
                    free += [x["normal"][1], *every.values()]
    same = [data[n][FIRST]["one strength"]["heat"]["planned"] for n in STEELS[:3]]
    out["pairheats"] = sum(
        next(iter(units(data, n).values()))["planned"]["both factors"]["units"] for n in NAMES
    )
    out["phsmax"] = small(max(x["factor on strength"]["normal"][1] for x in same))
    return out | {"ptbmin": small(min(free))}


def page(data):
    """Results that the figures of the page use."""
    out = {}
    for n in STEELS:
        sets, r, total = data[n], data[n][FIRST], len(evaluable(data[n]))

        def rows(mark, part, r=r):
            """Slope, t value and mark of each parameter that has a mark for any quantity."""
            found = {}
            for k in r["parameters"]:
                marks = [mark(x, k) for x in LABELS]
                if any(marks):
                    found[k] = {
                        x: [round(part(r["effects"][x])[k][v], 4) for v in ("slope", "t")] + [m]
                        for x, m in zip(LABELS, marks, strict=True)
                    }
            return found

        def inside(x, k, sets=sets):
            """2: established. 1: criteria met in some variant. 0: in none."""
            return 2 if established(sets, x, k) else int(count(sets, x, k) > 0)

        def whole(x, k, sets=sets, total=total):
            """1: t above the limit of the permutation over all compositions in every variant."""
            return int(above(sets, x, k) == total)

        kinds = r["effects"][LABELS[0]]["grades"]
        out[n] = {
            "curves": r["curves"],
            "share": round(100 * r["exponents"]["from stress and temperature"]),
            "values": {
                x: [[round(v, 4) for v in row] for row in r["effects"][x]["values"]] for x in LABELS
            },
            "grades": {
                x: [
                    round(r["effects"][x]["grades"][k], 2)
                    for k in ("other heats of the grade", "grade left out")
                ]
                if r["effects"][x]["grades"]
                else None
                for x in LABELS
            },
            "predicted": {x: round(r["effects"][x]["predicted"]["linear"], 2) for x in LABELS},
            "variants": total,
            "within": rows(inside, lambda e: e["within"]["parameters"]),
            "all": rows(whole, lambda e: e["parameters"]) if kinds else None,
            "power": r["one strength"]["highest power"],
            "free": {k: [round(r[k][x], 4) for x in ("ratio", "limit", "p")] for k in TESTS},
            "exact": {
                unit: {
                    f: [round(y["ratio"], 2), *y["normal"], list(y["power"].values())[1:]]
                    for f, y in x["planned"].items()
                }
                for unit, x in units(data, n).items()
            },
        }
    with (HERE / "../stress-exponent/data/two_speeds.csv").open(encoding="utf-8") as file:
        speeds = [
            [float(row["ratio"]), float(row["rate"])]
            for row in csv.DictReader(file)
            if row["slower"] == "100" and float(row["step"]) == 1 and row["cell"] == "30"
        ]
    return {"groups": out, "speeds": speeds}


TABLES = (
    groups,
    factors,
    covariance,
    likelihoodpower,
    strict,
    power,
    temperatures,
    conditions,
    spreads,
    false,
    grades,
    parameters,
    onestep,
    associations,
    durations,
    outcomes,
)


def main():
    """Fills record.md, assumptions.md and theory.html."""
    data = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
    blocks = {f.__name__: f(data) for f in TABLES}
    single = numbers(data)
    packed = json.dumps(page(data), ensure_ascii=False, separators=(",", ":"))
    for name in ("record.md", "assumptions.md", "theory.html"):
        path = HERE / name
        if not path.exists():
            continue
        text = path.read_text(encoding="utf-8")
        for key, block in blocks.items():
            text = re.sub(
                rf"(<!-- {key} -->\n).*?(<!-- /{key} -->)",
                lambda m, b=block: m[1] + b + "\n" + m[2],
                text,
                flags=re.S,
            )
        text = re.sub(
            r"(<!-- =(\w+) -->).*?(<!-- = -->)",
            lambda m: f"{m[1]}{single[m[2]]}{m[3]}",
            text,
            flags=re.S,
        )
        text = re.sub(
            r'(<script type="application/json" id="data">).*?(</script>)',
            lambda m: m[1] + packed + m[2],
            text,
            flags=re.S,
        )
        path.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
