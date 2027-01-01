"""Writes the numbers of results.json into README.md and theory.html.

Tables stand between <!-- name --> and <!-- /name -->, single numbers between <!-- =name --> and
<!-- = -->. In the page the results stand in the element with the id "data".
"""

import csv
import json
import re
from pathlib import Path

import numpy as np
from evaluate import LABELS, LATER, NAMES, PLANNED

HERE = Path(__file__).parent
STEELS = ("2.25Cr, life", "9Cr, life", "12Cr, life", "304 at 593 °C, rate")
FIRST = PLANNED[0]
NULLS = ("no d at equal life", "no d at equal stress")


def evaluable(sets):
    """Planned variants with effects, for a group with enough heats."""
    return [sets[v]["effects"] for v in PLANNED if "effects" in sets[v] and sets[v]["heats"] > 4]


def level(sets, label, key):
    """2: established as planned and in all other planned variants, 1: as planned only, 0: not."""
    first = sets[FIRST]["effects"][label]["parameters"].get(key)
    if not first or not first["established"]:
        return 0
    every = [e[label]["parameters"].get(key, {}).get("established", False) for e in evaluable(sets)]
    return 2 if all(every) else 1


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


def factors(data):
    """P19 and P20."""
    rows = []
    for n in NAMES:
        r = data[n][FIRST]
        q = "q" if "kmq" in r["aicc"] else ""
        gap = r["aicc"]["m" + q] - r["aicc"]["k" + q]
        single = "strength" if gap < -10 else "time" if gap > 10 else "not distinguished"
        rest = r["exact"]["km" + q + ", correlated"][0] - r["exact"]["km" + q + "d, correlated"][0]
        rows.append(
            [
                n,
                f"{r['aicc']['m'] - r['aicc']['k']:.0f}".replace("-", "−"),
                f"{gap:.0f}".replace("-", "−"),
                single,
                *(f"{r[k]['ratio']:.0f} ({r[k]['limit']:.0f})" for k in NULLS),
                f"{abs(r['P20']['ratio']):.0f} ({r['P20']['limit']:.0f})",
                f"{rest:.0f} ({13.3 if q else 11.3:.0f})",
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
            "Free exponent beside both factors, independent (P20)",
            "Free exponent beside both factors, correlated",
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
                    f"{100 * e['detectable']:.0f} %",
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
            "Detectable effect",
            "Predicted, linear",
            "Predicted, nonlinear",
            "Linear, all variants",
            "Largest possible",
            "Mean of the other heats of the grade",
            "Grade left out, linear",
        ],
        rows,
    )


def parameters(data):
    """Effects of the parameters that are established for at least one quantity."""
    rows = []
    for n in STEELS:
        sets = data[n]
        first = sets[FIRST]
        for key in first["parameters"]:
            levels = [level(sets, label, key) for label in LABELS]
            if not any(levels):
                continue
            cells = []
            for label, grade in zip(LABELS, levels, strict=True):
                text = percent(first["effects"][label]["parameters"][key]["slope"], label) + " %"
                forms = ("({})", "{} (once)", "**{}**")
                cells.append(forms[grade].format(text))
            low, _, high, sd = first["parameters"][key]
            rows.append([n, key, f"{low:.4g} to {high:.4g}", f"{sd:.2g}", *cells])
    return table(["Group", "Parameter", "Range", "Standard deviation", *LABELS], rows)


def note(row):
    """t value of an effect, and whether it is established."""
    return f"t = {row['t']:.1f}".replace("-", "−") + (", established" if row["established"] else "")


def grades(data):
    """The same parameters among the steels with vanadium only."""
    rows = []
    for n in STEELS[1:3]:
        r = data[n][LATER[0]]
        for key in r["parameters"]:
            now = [r["effects"][label]["parameters"][key] for label in LABELS]
            before = [data[n][FIRST]["effects"][label]["parameters"].get(key) for label in LABELS]
            if not any(x["established"] for x in now) and not any(
                x and x["established"] for x in before
            ):
                continue
            rows.append(
                [
                    n,
                    key,
                    *(
                        f"{percent(x['slope'], label)} % ({note(x)})"
                        for label, x in zip(LABELS, now, strict=True)
                    ),
                ]
            )
    return table(["Group", "Parameter", *LABELS], rows)


def onestep(data):
    """Established effects when the parameter enters the regression of the tests itself."""
    rows = []
    for n in STEELS:
        for v in (FIRST, *LATER):
            for label in LABELS:
                for key, x in (
                    data[n]
                    .get(v, {})
                    .get("effects", {})
                    .get(label, {})
                    .get("parameters", {})
                    .items()
                ):
                    if "one step" not in x:
                        continue
                    y = x["one step"]
                    factor = 100 if "exponent" in label else 100 * np.exp(y["slope"])
                    rows.append(
                        [
                            n + ("" if v == FIRST else ", " + v.removeprefix("with ")),
                            label,
                            key,
                            percent(x["slope"], label) + " %",
                            f"{percent(y['slope'], label)} ± {factor * y['error']:.0f} %",
                            f"{max(y['ratio'], 0):.1f}",
                        ]
                    )
    return table(
        [
            "Group",
            "Quantity",
            "Parameter",
            "Effect from the values of the heats",
            "Effect in the regression of the tests",
            "Twice the gain in ln likelihood (5 % limit 3.8)",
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


def numbers(data):
    """Single numbers of the text."""
    first = {n: data[n][FIRST] for n in NAMES}
    large = [first[n] for n in STEELS]
    out = {
        "heats": sum(r["heats"] for r in first.values()),
        "ratio": span(
            [r["exponents"]["highest"] / r["exponents"]["lowest"] for r in large], "{:.0f}"
        ),
        "share": span(
            [100 * r["exponents"]["from stress and temperature"] for r in large], "{:.0f}"
        ),
        "lifeshare": span(
            [100 * r["exponents"]["from life and temperature"] for r in large], "{:.0f}"
        ),
        "corV": span(list(data["correlations"][FIRST].values())),
        "corW": span(list(data["correlations"][LATER[0]].values())).replace("-", "−"),
        "median": span([r["exponents"]["median"] for r in large], "{:.1f}"),
        "range": f"{min(r['exponents']['lowest'] for r in large):.1f} and "
        f"{max(r['exponents']['highest'] for r in large):.1f}",
        "tests": f"{sum(r['tests'] for r in first.values()):,}",
    }
    for n, short in zip(STEELS, ("2", "9", "12", "304"), strict=True):
        for label, name in zip(LABELS, ("s", "a", "b"), strict=True):
            e = first[n]["effects"][label]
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
        for key, short_key in (
            ("V", "V"),
            ("W", "W"),
            ("Mo + W/2", "MoW"),
            ("Nb", "Nb"),
            ("tensile strength", "UTS"),
            ("grain size", "grain"),
            ("C + N", "CN"),
        ):
            for label, name in zip(LABELS, ("s", "a", "b"), strict=True):
                x = first[n]["effects"][label]["parameters"].get(key)
                if x:
                    out[f"{name}{short}{short_key}"] = percent(x["slope"], label)
                    out[f"t{name}{short}{short_key}"] = f"{x['t']:.1f}".replace("-", "−")
                    out[f"p{name}{short}{short_key}"] = f"{x['p']:.3f}"
    steps = first["9Cr, life"]["effects"]["exponent at equal life"]["parameters"]
    out["v1"] = percent(steps["V"]["one step"]["slope"], "exponent")
    return out


def page(data):
    """Results that the figures of the page use."""
    out = {}
    for n in STEELS:
        r = data[n][FIRST]
        keys = [k for k in r["parameters"] if any(level(data[n], x, k) for x in LABELS)]
        later = data[n].get(LATER[0], {}).get("effects")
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
            "effects": {
                k: {
                    x: [round(r["effects"][x]["parameters"][k][v], 4) for v in ("slope", "t")]
                    + [level(data[n], x, k)]
                    for x in LABELS
                }
                for k in keys
            },
            "later": {
                k: {
                    x: [round(later[x]["parameters"][k][v], 4) for v in ("slope", "t")]
                    + [2 * later[x]["parameters"][k]["established"]]
                    for x in LABELS
                }
                for k in later["strength"]["parameters"]
                if any(later[x]["parameters"][k]["established"] for x in LABELS) or k in keys
            }
            if later
            else None,
        }
    with (HERE / "../stress-exponent/data/two_speeds.csv").open(encoding="utf-8") as file:
        speeds = [
            [float(row["ratio"]), float(row["rate"])]
            for row in csv.DictReader(file)
            if row["slower"] == "100" and float(row["step"]) == 1 and row["cell"] == "30"
        ]
    return {"groups": out, "speeds": speeds}


def main():
    """Fills README.md and theory.html."""
    data = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
    blocks = {
        f.__name__: f(data)
        for f in (groups, factors, spreads, parameters, onestep, grades, durations, outcomes)
    }
    single = numbers(data)
    packed = json.dumps(page(data), ensure_ascii=False, separators=(",", ":"))
    for name in ("README.md", "theory.html"):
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
