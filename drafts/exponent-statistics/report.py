"""Writes the numbers of results.json into README.md, assumptions.md and theory.html.

Tables stand between <!-- name --> and <!-- /name -->, single numbers between <!-- =name --> and
<!-- = -->. In the page the results stand in the element with the id "data".
"""

import csv
import json
import re
from pathlib import Path

import numpy as np
from evaluate import FACTORS, LABELS, NAMES, PLANNED, WITHIN

HERE = Path(__file__).parent
STEELS = ("2.25Cr, life", "9Cr, life", "12Cr, life", "304 at 593 °C, rate")
GRADE91 = "modified 9Cr-1Mo, rate"
FIRST = PLANNED[0]
NULLS = ("no d at equal life", "no d at equal stress")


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


def better(row, q="q"):
    """Which single factor has the lower AICc by more than 10, and by how much."""
    q = q if "kmq" in row["aicc"] else ""
    gap = row["aicc"]["m" + q] - row["aicc"]["k" + q]
    return "strength" if gap < -10 else "time" if gap > 10 else "not distinguished", gap


def factors(data):
    """P19 and P20."""
    rows = []
    for n in NAMES:
        r = data[n][FIRST]
        single, gap = better(r)
        rows.append(
            [
                n,
                signed(r["aicc"]["m"] - r["aicc"]["k"], "{:.0f}"),
                signed(gap, "{:.0f}"),
                single,
                *(
                    f"{abs(r[k]['ratio']):.1f} ({r[k]['limit']:.1f}), p = {small(r[k]['p'])}"
                    for k in (*NULLS, "P20")
                ),
            ]
        )
    return table(
        [
            "Group",
            "AICc, strength minus time, as planned (P19)",
            "The same with an activation energy for each heat",
            "Better single factor in the second comparison",
            "Free exponent at equal life",
            "Free exponent at equal stress",
            "Free exponent beside both factors (P20)",
        ],
        rows,
    )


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
            "Detectable effect within the grades",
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
            "Effect from the values of the compositions",
            "Effect in the regression of the tests",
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
        "opposite": f"{100 * max(r['at other stresses'][3] for r in large):.0f}",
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
    """Results of the draft stress-exponent, from the tables of its README.md."""
    text = (HERE / "../stress-exponent/README.md").read_text(encoding="utf-8")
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
    """Comparison of the single factors, limits of P20, and effects in Type 304."""
    choice = [better(r)[0] for r in first.values()]
    nine = [better(r) for r in data[STEELS[1]].values()]
    gap = {
        n: max(abs(v[0] - r["minus2ll"][k]) for k, v in r["exact"].items())
        for n, r in first.items()
    }
    out = {
        "ngroups": len(NAMES),
        "nstrength": choice.count("strength"),
        "ntime": choice.count("time"),
        "ninetime": [x[0] for x in nine].count("time"),
        "ninegap": listed(sorted(f"{x[1]:.0f}" for x in nine if x[0] == "time")),
        "sampling": f"{max(gap[n] for n in STEELS):.1f}",
        "samplingm9": f"{gap[GRADE91]:.0f}",
        "pl304": small(first[STEELS[3]][NULLS[0]]["p"]),
        "power304": first[STEELS[3]]["one strength"]["highest power"],
        "nr2": first["2.25Cr-1Mo, rate"]["heats"],
        "plsr2": small(first["2.25Cr-1Mo, rate"][NULLS[1]]["p"]),
        "plmax": small(max(first[n][NULLS[0]]["p"] for n in STEELS)),
    }
    for key, name in (("tensile strength", "UTS"), ("Nb", "Nb")):
        found = [e["strength"]["within"]["parameters"][key] for e in evaluable(data[STEELS[3]])]
        out[name] = percent(found[0]["slope"])
        out["p" + name] = small(max(x["p"] for x in found))
    return out


def exact(data):
    """p values of the exact test: p, group, kind of unit (h, t), factor (t, s, b), condition."""
    out, free = {}, []
    for n, short in zip(NAMES, ("2", "9", "12", "304", "r2", "m9"), strict=True):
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
                if factor == "both factors" and unit != "heat":
                    free += [x["normal"][1], *every.values()]
    same = [data[n][FIRST]["one strength"]["heat"]["planned"] for n in STEELS[:3]]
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
            "exact": {
                unit: {
                    f: [round(x["planned"][f]["ratio"], 2), *x["planned"][f]["normal"]]
                    for f in FACTORS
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
    strict,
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
    """Fills README.md, assumptions.md and theory.html."""
    data = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
    blocks = {f.__name__: f(data) for f in TABLES}
    single = numbers(data)
    packed = json.dumps(page(data), ensure_ascii=False, separators=(",", ":"))
    for name in ("README.md", "assumptions.md", "theory.html"):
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
