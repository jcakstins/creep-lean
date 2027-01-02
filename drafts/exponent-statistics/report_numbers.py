"""Single numbers in the sentences of record.md and assumptions.md."""

from pathlib import Path

import numpy as np
from descriptions import FACTORS, SMALL
from evaluate import LABELS
from model import EFFECTS
from results import (
    FIRST,
    GRADE91,
    MORE,
    REGRESSION,
    STEELS,
    better,
    evaluable,
    gap,
    listed,
    most,
    percent,
    power_of_ten,
    rejected,
    signed,
    small,
    span,
    units,
)

from study import GRADES, NAMES, PLANNED

HERE = Path(__file__).parent
SHORT = ("2", "9", "12", "304", "r2", "m9")  # of the groups, in the names of the numbers
LETTERS = "tsb"  # factor on time, factor on strength, both
CASES = ("planned", "heavy", "degree")  # evaluations of a single grade with free constants
TEMPERED = 730  # °C: the heats of the group Grade 91 are on either side of a gap below it
ONE = ("V", "P", "C", "G")  # the grades tested by themselves, in the names of the numbers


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
        "widestplanned": f"{max(r[key] for r in first.values() if key in r):.1f}",
        "n2": first[STEELS[0]]["compositions"],
        "nm9": first[GRADE91]["heats"],
        "few304": data[STEELS[3]][PLANNED[3]]["heats"],
        "other": len(data["other data"]),
    }
    out |= settings(data) | singles(data, first) | own(data) | exact(data) | elsewhere()
    out |= single_grades(data) | same_steel(data)
    for n, short in zip(STEELS, SHORT, strict=False):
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
            out[f"{name}{short}alone"] = f"{100 * max(e['composition alone'], 0):.0f}"
            out[f"d{name}{short}"] = f"{100 * e['spread']:.0f}"
            if e["grades"]:
                kinds = e["grades"]
                extra = "" if name == "s" else name
                same = [
                    100 * max(x[label]["grades"]["other heats of the grade"], 0)
                    for x in evaluable(data[n])
                ]
                out[f"d{name}{short}within"] = f"{100 * e['within']['spread']:.0f}"
                out[f"g{extra}{short}"], out[f"g{extra}{short}all"] = (
                    f"{same[0]:.0f}",
                    span(same, "{:.0f}"),
                )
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
        "powererror": most(50 / np.sqrt(s["simulated ratios"]), 1),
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
    other = first[STEELS[3]]["other values"]
    grids = [
        (kinds["planned"][f], kinds["finer grid"][f])
        for n in NAMES
        for kinds in units(data, n).values()
        for f in kinds["finer grid"]
    ]
    if any(a["normal"][1] != b["normal"][1] for a, b in grids):
        raise SystemExit("record.md says that the finer grid leaves the p values unchanged")
    weak = [e[x]["predicted"] for e in evaluable(data[STEELS[0]]) for x in LABELS]
    predictions = [first[n]["effects"][x]["predicted"] for n in STEELS for x in LABELS]
    out = {
        "ngroups": len(NAMES),
        "nstrength": choice.count("strength"),
        "ntime": choice.count("time"),
        "nninetime": [better(r) for r in nine].count("time"),
        "ninegap": span([gap(r) for r in nine], "{:.0f}"),
        "ninebefore": signed(gap(first[STEELS[1]], False), "{:.0f}"),
        "nineplan": f"{first[STEELS[1]]['aicc']['k'] - first[STEELS[1]]['aicc']['m']:.0f}",
        "linear": most(max(max(linear(first[n])) for n in STEELS), 1),
        "linearm9": most(max(linear(first[GRADE91])), 1),
        "linearsd": most(100 * max(max(spread(first[n])) for n in STEELS)),
        "power304": first[STEELS[3]]["one strength"]["highest power"],
        "nr2": first["2.25Cr-1Mo, rate"]["heats"],
        "gridmost": power_of_ten(max(abs(a["ratio"] - b["ratio"]) for a, b in grids)),
        "falsemost": most(100 * max(levels(data, "0.00")), 1),
        "bothmost": most(100 * max(levels(data, "0.50", ("both factors",), apart=True))),
        "none2": most(100 * max(v for x in weak for v in (x["linear"], x["nonlinear"]))),
        "nonlinear": f"{max(abs(p['nonlinear'] - p['linear']) for p in predictions):.2f}",
        "degree304": first[STEELS[3]]["degree"],
        "degrees100": listed(data[n][PLANNED[1]]["degree"] for n in STEELS[:3]),
        "grades9": first[STEELS[1]]["effects"]["strength"]["within"]["grades"],
        "grades12": first[STEELS[2]]["effects"]["strength"]["within"]["grades"],
        "n304": first[STEELS[3]]["tests"],
        "othertests": other["tests"],
        "otherratio": listed(f"{other[k]:.0f}" for k in FACTORS),
        "otherUTS": small(other["p"]["strength"]["tensile strength"]),
        "otherNb": small(other["p"]["strength"]["Nb"]),
    }
    for key, name in (("tensile strength", "UTS"), ("Nb", "Nb")):
        found = [e["strength"]["within"]["parameters"][key] for e in evaluable(data[STEELS[3]])]
        out[name] = percent(found[0]["slope"])
        out["p" + name] = small(max(x["p"] for x in found))
    return out


def linear(row):
    """What the linear form changes in twice the logarithm of the likelihood, for each model."""
    found = row["without linearisation"]
    return [abs(x["largest"] - row["minus2ll"][k]) for k, x in found.items()]


def spread(row):
    """Relative change of the standard deviations of m and d by the linear form."""
    for k, x in row["without linearisation"].items():
        near = row["sd"][k]
        yield from (
            abs(near[e] / sd - 1)
            for e, sd in zip(EFFECTS, x["sd"], strict=True)
            if e in "md" and e in near
        )


def own(data):
    """Tests with free constants, P20, and the same for lives of which the long ones are missing.

    The names are made of the quantity, the group, the factor (t, s, b) and the variant:
    q ratio, l limit, p p value, w power, each with f for free constants, and with i or j for P20
    with independent or correlated constants. h and s: largest simulated ratio for lives below the
    longest one of the heat, and of the heat at the temperature.
    """
    out = {}
    for n, short in zip(NAMES, SHORT, strict=True):
        for variant, end in ((FIRST, ""), (MORE, "more")):
            r = data[n][variant]
            for f, letter in zip(FACTORS, LETTERS, strict=True):
                x, name = r["free constants"][f], f"f{short}{letter}{end}"
                out |= {"q" + name: f"{x['ratio']:.0f}", "l" + name: f"{x['normal']['limit']:.0f}"}
                out["p" + name] = small(x["normal"]["p"])
                out["n" + name] = x["constants"]
                if "t" in x:
                    out["p" + name + "heavy"] = small(x["t"]["p"])
                if "power" in x:
                    out["w" + name] = rejected(x["power"])
            for kind, x in r.get("P20", {}).items():
                name = f"{'j' if kind == 'correlated' else 'i'}{short}{end}"
                out |= {"q" + name: f"{x['ratio']:.0f}", "l" + name: f"{x['limit']:.0f}"}
                out["p" + name] = small(x["p"])
        for scenario, found in data[n][FIRST].get("selection", {}).items():
            for f, letter in zip(FACTORS, LETTERS, strict=True):
                x, name = found[f], f"{scenario[0]}{short}{letter}"
                out[name] = f"{x['drawn'][-1]:.0f}"
                out["p" + name] = small(x["p"])
                out["e" + name] = f"{x['exact']['largest'][scenario]:.2f}"
                out["r" + name] = f"{100 * x['exact']['power'][scenario]:.0f}"
    single_ = [data[n][FIRST]["free constants"][f] for n in STEELS for f in list(FACTORS)[:2]]
    both = [data[n][FIRST]["free constants"]["both factors"] for n in STEELS[:3]]
    out["pfsmax"] = small(max(x["normal"]["p"] for x in single_))
    out["pfbmax"] = small(max(x["normal"]["p"] for x in both))
    out["qfb"] = span([x["ratio"] for x in both], "{:.0f}")
    out["lfb"] = span([x["normal"]["limit"] for x in both], "{:.0f}")
    cases = [
        (f, scenario, x)
        for n in STEELS[:3]
        for scenario, found in data[n][FIRST]["selection"].items()
        for f, x in found.items()
    ]
    out["pselbmax"] = small(max(x["p"] for f, _, x in cases if f == "both factors"))
    out["pselsmax"] = small(max(x["p"] for f, _, x in cases if f != "both factors"))
    out["rselmost"] = most(100 * max(x["exact"]["power"][scenario] for _, scenario, x in cases))
    return out


def levels(data, size, factors=FACTORS, apart=False):
    """Fraction of the simulated groups that an exact test rejects, for one spread of the exponents.

    apart: only tests in which each temperature has its own factors."""
    for n in NAMES:
        kinds = units(data, n)
        for unit, x in kinds.items():
            if not apart or unit != "heat" or len(kinds) == 1:
                yield from (x["planned"][f]["power"][size] for f in factors)


def single_grades(data):
    """Tests within one grade.

    u: free constants, the largest p value of the plan, of a t distribution and of one degree more,
    umin the smallest. planned, heavy, degree: each of them.
    x: exact test as planned. y: the largest p value for lives of which the long ones are missing.
    z: power with free constants, zs the same for small differences.
    d: standard deviation between heats, f: predicted fraction, fp the same in %.
    """
    out = {}
    for n, short in zip(GRADES, ONE, strict=True):
        r, more = data[n][FIRST], data[n][MORE]
        out["heats" + short], out["tests" + short] = r["heats"], r["tests"]
        for f, letter in zip(FACTORS, LETTERS, strict=True):
            x, name = r["free constants"][f], short + letter
            found = [x["normal"]["p"], x["t"]["p"], more["free constants"][f]["normal"]["p"]]
            kinds = r["one strength"]["heat"]
            out |= {"u" + name: small(max(found)), "umin" + name: small(min(found))}
            out |= {k + name: small(p) for k, p in zip(CASES, found, strict=True)}
            out["x" + name] = small(kinds["planned"][f]["normal"][1])
            out["xmore" + name] = small(kinds["more terms"][f]["normal"][1])
            out["y" + name] = small(max(v[f]["p"] for v in r["selection"].values()))
            if "power" in x:
                out["z" + name] = rejected(x["power"])
                out["zs" + name] = rejected(x["power"], SMALL)
        for label, name in zip(LABELS, ("s", "a", "b"), strict=True):
            e = r["effects"][label]
            out["d" + name + short] = f"{100 * e['spread']:.0f}"
            out["f" + name + short] = signed(e["predicted"]["linear"])
            out["fp" + name + short] = f"{100 * e['predicted']['linear']:.0f}"
    return out


def same_steel(data):
    """Grade 91 in both kinds of tests.

    The heats and tests for the lives that were tempered below TEMPERED, and the largest p value of
    the single factors for the creep rates in the evaluations with free constants.
    """
    cold = [x for x in data["Grade 91, life"][FIRST]["tempering"] if x[0] < TEMPERED]
    tests = [
        data[GRADE91][v]["free constants"][f]
        for v in (FIRST, MORE)
        for f in ("factor on time", "factor on strength")
    ]
    return {
        "coldheats": sum(heats for _, heats, _ in cold),
        "coldtests": sum(tests for _, _, tests in cold),
        "pfm9most": small(max(x[k]["p"] for x in tests for k in ("normal", "t") if k in x)),
    }


def exact(data):
    """p values of the exact test: p, group, kind of unit (h, t), factor (t, s, b), condition."""
    out, single_ = {}, []
    for n, short in zip(NAMES, SHORT, strict=True):
        for unit, kinds in units(data, n).items():
            for factor, letter in zip(FACTORS, LETTERS, strict=True):
                name = f"p{short}{unit[0] if unit == 'heat' else 't'}{letter}"
                x = kinds["planned"][factor]
                forms = {k: kinds[k + " terms"][factor] for k in ("fewer", "more")}
                every = {k: v["normal"][1] for k, v in forms.items() if "normal" in v}
                every |= {"heavy": x["t"][1], "low": x["larger at low stress"][1]}
                if factor in kinds["ratio up to 5"]:
                    out[name + "five"] = small(kinds["ratio up to 5"][factor]["normal"][1])
                out[name] = small(x["normal"][1])
                out |= {name + k: small(v) for k, v in every.items()}
                out[name + "max"] = small(max(x["normal"][1], *every.values()))
                out[name.replace("p", "x", 1)] = f"{x['ratio']:.1f}"
                out[name.replace("p", "l", 1)] = f"{x['normal'][0]:.1f}"
                out[name.replace("p", "w", 1)] = rejected(x["power"])
                out[name.replace("p", "v", 1)] = rejected(x[REGRESSION])
                out[name.replace("p", "w", 1) + "30"] = f"{100 * x['power']['0.30']:.0f}"
                if factor == "both factors" and unit != "heat":
                    single_ += [x["normal"][1], *every.values()]
    same = [data[n][FIRST]["one strength"]["heat"]["planned"] for n in STEELS[:3]]
    out["pairheats"] = sum(
        next(iter(units(data, n).values()))["planned"]["both factors"]["units"] for n in NAMES
    )
    out["phsmax"] = small(max(x["factor on strength"]["normal"][1] for x in same))
    return out | {"ptbmin": small(min(single_))}
