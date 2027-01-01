"""Tables and measured crack depths for the chapter on carburised layers, from the stored results of
the studies in series/papers. From drafts/textbook: python3 data/layers.py

It writes data/layers.json (tables) and data/layers-cracks.json (points of a graph), calculates
nothing new except ranges, and stops if a number in the text of a page (`said`) is not the stored
one. Strains in the tables are in per cent. An upper limit is rounded up and a lower limit down.
"""

import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPERS = HERE.parents[2] / "series" / "papers"
LAYER_MODULUS, EARLIER = 1.305732484076433, 1.3547795506847475


def results(part):
    (path,) = PAPERS.glob(f"part-{part}-*/paper/results.json")
    return json.loads(path.read_text())


def sig(value, digits=2, way=round):
    """`value` with `digits` significant figures. `way` is round, math.floor or math.ceil."""
    if value == 0:
        return "0"
    places = digits - 1 - math.floor(math.log10(abs(value)))
    number = way(value * 10**places) / 10**places
    return f"{number:.{max(places, 0)}f}".replace("-", "−")


def span(values, digits=2):
    low, high = (sig(v, digits) for v in (min(values), max(values)))
    return low if low == high else f"{low} to {high}"


def table(head, rows, text=False):
    return {"head": head, "rows": rows} | ({"text": True} if text else {})


def bars(two):
    tests = [
        [
            f"{1000 * r['carburised_depth']:.0f}",
            f"{100 * r['layer_share']:.1f}",
            f"{r['stress']:.0f}",
            sig(r["measured_reduction"]),
            sig(r["strength_ratio_needed"]),
            sig(r["layer_stress_needed"]),
        ]
        for r in two["published_tests"]["rows"]
    ]
    # the deeper layer, without the creep strength from another source
    cases = [
        [
            f"{r['load']:.0f}",
            sig(r["strength_ratio"], 4),
            f"{r['start_stresses'][1]:.0f}",
            f"{r['steady_stresses'][1]:.0f}",
            sig(100 * r["allowance"], 2, math.ceil),
            sig(r["time_constant"]),
        ]
        for r in two["cases"]["rows"]
        if r["layer_share"] > 0.05
        and r["tensile_ratio"] > 2.5
        and not math.isclose(r["strength_ratio"], EARLIER)
    ]
    return {
        "implied": table(
            [
                "Depth of the layer in µm",
                "Area fraction in %",
                "Stress in MPa",
                "Measured reduction of the creep rate",
                "Implied ratio $\\strengthratio$",
                "Implied stress of the layer in MPa",
            ],
            tests,
        ),
        "allowances": table(
            [
                "Mean stress in MPa",
                "Ratio $\\strengthratio$",
                "Stress of the layer at the start in MPa",
                "in steady creep in MPa",
                "Allowance $\\allowance$ in %",
                "Time constant in h",
            ],
            cases,
        ),
    }


def graded(two, three):
    depths = {
        r["condition"]: r["carburised_depth"] for r in three["cracking_against_strain"]["rows"]
    }
    pairs = [
        [
            f"{pair['creep_strain']:.2f}",
            " / ".join(f"{s:.0f}" for s in pair["stresses"]),
            " / ".join(f"{h:.0f}" for h in pair["hours"]),
            sig(pair["rate_ratio"]),
            f"{pair['depth_ratio']:.2f}",
        ]
        for row in three["cracking_against_strain"]["rows"]
        for pair in row["same_strain_pairs"]
    ]
    return {
        "surface": table(
            [
                "Cast and treatment",
                "Depth of the layer in µm",
                "Surface stress, graded over uniform layer",
                "Damage rate at the surface, graded over uniform layer",
            ],
            [
                [
                    r["condition"],
                    f"{1000 * depths[r['condition']]:.0f}",
                    span(r["surface_over_mean_strength"], 3),
                    span(r["damage_rate_factor"]),
                ]
                for r in three["uniform_layer_damage"]["rows"]
            ],
        ),
        "pairs": table(
            [
                "Creep strain in %",
                "Stresses in MPa",
                "Durations in h",
                "Ratio of the creep rates",
                "Ratio of the mean crack depths",
            ],
            pairs,
        ),
    }


def walls(eight):
    rows = []
    for wall in eight["walls"]:
        formed = {course["formed"]: course["damage"] for course in wall["courses"]}
        rows.append(
            [
                f"{wall['tension']:.0f}",
                wall["support"],
                sig(wall["plain"]["over the elastic strain"]),
                sig(wall["plain"]["damage with the least ductility"]),
                sig(formed[0.0]),
                sig(formed[20000.0]),
                sig(formed[0.0] / formed[20000.0]),
            ]
        )
    head = [
        "Mean stress in MPa",
        "Wall",
        "Creep strain of the plain wall over its elastic strain",
        "Damage, plain wall with the least ductility",
        "Damage, pre-carburised layer",
        "Damage, layer formed under load",
        "Ratio of the last two",
    ]
    return {"walls": table(head, rows)}


def dwell(five):
    strain = 100 * five["steel"]["yield_strain"]
    head = ["Start stress of the slice over that of the bulk"] + [
        f"Bulk relaxed to {r['bulk_relaxed_to']}" for r in five["one_dwell"]["rows"][0]["ratios"]
    ]
    one = [
        [f"{r['start_over_bulk']:.2f}"] + [sig(x["creep_over_bulk"]) for x in r["ratios"]]
        for r in five["one_dwell"]["rows"]
    ]
    limits = [
        [
            f"{r['ratio']:.2f}",
            f"{math.floor(100 * r['surface_behind_up_to']) / 100:.2f}",
            f"{math.ceil(100 * r['surface_ahead_from']) / 100:.2f}",
            f"{math.floor(100 * strain * r['surface_behind_up_to']) / 100:.2f}",
            f"{math.ceil(100 * strain * r['surface_ahead_from']) / 100:.2f}",
        ]
        for r in five["stiffness"]["rows"]
    ]
    return {
        "onedwell": table(head, one),
        "ranges": table(
            [
                "Ratio of the moduli $\\modulusratio$",
                "First range in yield strains of the bulk",
                "Second range in yield strains of the bulk",
                "First range in %",
                "Second range in %",
            ],
            limits,
        ),
    }


def damage_ratio(five, end):
    """Creep damage of the surface over that of the bulk in the steady cycle at 3 yield strains.

    The bulk relaxes at constant strain from its yield stress to `end` times it. Stresses are
    divided by it. Norton law with one exponent, constant ductilities of 2.6 and 0.75 %.
    """
    n, stiffness, strength = (five[k] for k in ("exponent", "stiffness_ratio", "strength_ratio"))
    start = 3 * stiffness - five["surface_yield"]
    left = start ** (1 - n) + stiffness * strength**-n * (end ** (1 - n) - 1)
    return (start - left ** (1 / (1 - n))) / stiffness / (1 - end) * 2.6 / 0.75


FACTORS = {  # name in the results: name and form in the table
    "ductility depends on rate": ("Spindler, $p=2.38$, $q=1.04$", None),
    "Cocks and Ashby": ("Cocks and Ashby", "$\\sinh(2k/3)/\\sinh(2k\\triaxiality)$"),
    "Manjoine, first form": ("Manjoine, first form", "$1/(3\\triaxiality)$"),
    "Manjoine, second form": ("Manjoine, second form", "$2^{1-3\\triaxiality}$"),
    "ductility does not depend on rate": ("Spindler, $p=0.15$, $q=1.25$", None),
    "Wen and Tu": ("Wen and Tu", "$\\exp(2k/3-2k\\triaxiality)$"),
    "Rice and Tracey": ("Rice and Tracey", "$\\exp(1/2-3\\triaxiality/2)$"),
}
SPINDLER = "$\\exp[p(1-\\sigma_1/\\mises)+q(1/2-3\\triaxiality/2)]$"


# Type 316H steel at 550 °C before and after carburisation, from the thesis cakstins-2020
STEEL = [  # property, bulk, layer, places of the ratio
    ("Young's modulus in GPa", 157, 205, 2),
    ("Yield stress in MPa", 131, 400, 1),
    ("Creep rate at equal stress, relative", 1, 1 / 22, 3),
    ("Creep ductility in %", 2.6, 0.75, 2),
]


def steel():
    rows = [
        [
            name,
            f"{bulk:g}",
            "1/22" if 22 * layer == 1 else f"{layer:g}",
            f"{layer / bulk:.{digits}f}",
        ]
        for name, bulk, layer, digits in STEEL
    ]
    return {"steel": table(["Property", "Bulk", "Layer", "Layer over bulk"], rows)}


STEEL_RATIO, STEEL_EXPONENT = 1.37, 9.8  # of the example on the page


def ring(inner, outer):
    """Weight of a ring in steady creep of a tube, less the factor n/2."""
    return inner ** (-2 / STEEL_EXPONENT) - outer ** (-2 / STEEL_EXPONENT)


def tube(four):
    values, rows = four["steady_state"]["surface_factor"], four["cracking_in_a_tube"]["rows"]
    factors = [
        [name, form or SPINDLER, f"{values[key]:.2f}", span([r["hoop_strain"][key] for r in rows])]
        for key, (name, form) in FACTORS.items()
    ]
    steady = [
        [
            f"{ratio:.2f}",
            span([s["rate_reduction"] for r in chosen for s in r["by_shape"].values()], 3),
            span(
                [s["surface_stress_over_plain"] for r in chosen for s in r["by_shape"].values()], 3
            ),
            span([s["bore_stress_over_plain"] for r in chosen for s in r["by_shape"].values()], 3),
        ]
        for ratio in (1.1, 1.25, 1.5)
        for chosen in [
            [r for r in four["steady_state"]["rows"] if math.isclose(r["radius_ratio"], ratio)]
        ]
    ]
    return {
        "factors": table(
            ["Factor", "Form", "Value at the free surface", "Hoop strain in %"], factors
        ),
        "tubes": table(
            [
                "Outer over inner radius",
                "$(W/W_0)^n$",
                "Stress at the surface, with over without layer",
                "Stress at the bore, with over without layer",
            ],
            steady,
        ),
    }


def main():
    two, three, four, five, eight = (results(part) for part in (2, 3, 4, 5, 8))
    tables = bars(two) | graded(two, three) | walls(eight) | dwell(five) | tube(four) | steel()
    cracks = [
        {
            "name": row["condition"],
            "depth": round(1000 * row["carburised_depth"]),
            "tests": [
                [
                    test["creep_strain"],
                    *(
                        round(1000 * test[k])
                        for k in ("mean_crack", "crack_scatter", "deepest_crack")
                    ),
                    round(test["stress"]),
                    round(test["hours"]),
                ]
                for test in row["tests"]
            ],
        }
        for row in three["cracking_against_strain"]["rows"]
    ]
    ratios = tables["pairs"]["rows"]
    wall = ring(12, 14.75) + STEEL_RATIO * ring(14.75, 15)  # layer of 0.25 mm on a tube
    wall /= ring(12, 15)
    said = {  # what the pages say in words: the stored value
        "slower test deeper in eight of nine": sum(float(r[4]) > 1 for r in ratios) == 8,
        "nine pairs": len(ratios) == 9,
        "eight pairs at two stresses": sum(len(set(r[1].split(" / "))) > 1 for r in ratios) == 8,
        "23 tests": sum(len(row["tests"]) for row in cracks) == 23,
        "mean depths of 12 to 146 µm": (
            min(t[1] for row in cracks for t in row["tests"]),
            max(t[1] for row in cracks for t in row["tests"]),
        )
        == (12, 146),
        "ratio of the moduli 1.31": math.isclose(two["cases"]["modulus_ratio"], LAYER_MODULUS),
        "the same as 1.306 and the strength ratio 1.753": [
            f"{x:.3f}" for x in (two["cases"]["modulus_ratio"], two["history"]["strength_ratio"])
        ]
        == ["1.306", "1.753"],
        "exponent 9.82": f"{two['published_tests']['fitted_exponent']:.2f}" == "9.82",
        "graded surface stress 1.23 to 1.45": span(
            [
                x
                for r in three["uniform_layer_damage"]["rows"]
                for x in r["surface_over_mean_strength"]
            ],
            3,
        )
        == "1.23 to 1.45",
        "damage rate 2.5 to 5.1": span(
            [x for r in three["uniform_layer_damage"]["rows"] for x in r["damage_rate_factor"]]
        )
        == "2.5 to 5.1",
        "walls 3.5 to 11": span([float(r[6]) for r in tables["walls"]["rows"]]) == "3.5 to 11",
        "strength ratio 1.37 for 22": f"{five['strength_ratio']:.2f}" == "1.37",
        "yield strain 0.129 %": f"{100 * five['steel']['yield_strain']:.3f}" == "0.129",
        "surface 2.73 times as hard": f"{five['surface_yield']:.2f}" == "2.73",
        "first dwell 4.5 times, later 0.60 times": [
            sig(r[key])
            for r in five["transient"]["rows"]
            if r["strain_range"] == 3
            for key in ("first_creep_over_bulk", "last_creep_over_bulk")
        ]
        == ["4.5", "0.60"],
        "range of 6 yield strains, 4.5 times": [
            sig(at["creep_over_bulk"]["0.7"])
            for r in five["stiffness"]["rows"]
            if math.isclose(r["ratio"], five["stiffness_ratio"])
            for at in r["at_strain_range"]
            if at["strain_range"] == 6
        ]
        == ["4.5"],
        "22 as a strength ratio, 1.35 to 1.37": span([22 ** (1 / n) for n in (10.18, 9.8)], 3)
        == "1.35 to 1.37",
        "ductility 3.5 times lower": f"{2.6 / 0.75:.1f}" == "3.5",
        "damage 2.1 times at 0.60 times the creep strain": [
            sig(r["last_creep_over_bulk"] * 2.6 / 0.75)
            for r in five["transient"]["rows"]
            if r["strain_range"] == 3
        ]
        == ["2.1"],
        "equal damage at 3 yield strains if the bulk relaxes by 4 to 5 %": damage_ratio(five, 0.96)
        < 1
        < damage_ratio(five, 0.95)
        and sig(damage_ratio(five, 0.7)) == "2.1",
        "unrounded ratios 2.730, 1.306 and 1.370": [
            f"{five[key]:.3f}" for key in ("surface_yield", "stiffness_ratio", "strength_ratio")
        ]
        == ["2.730", "1.306", "1.370"],
        "very long dwell 2.1": sig(five["surface_yield"] / five["stiffness_ratio"]) == "2.1",
        "a layer slows the section 1.3 and 6.2 times": [
            sig((1 - share + share * ratio) ** 10) for share, ratio in ((0.08, 1.35), (0.2, 2))
        ]
        == ["1.3", "6.2"],
        "steady limit 158 MPa at 120 MPa with 1.355": f"{120 * 1.355 / (11 / 12 + 1.355 / 12):.0f}"
        == f"{120 * 22 ** (1 / 10.18) / (11 / 12 + 22 ** (1 / 10.18) / 12):.0f}"
        == "158",
        "tensile strains 1.36 to 1.44 %": span(
            [r["uniaxial_strain"] for r in four["cracking_in_a_tube"]["rows"]], 3
        )
        == "1.36 to 1.44",
        "eighth factor 1.14 in tension and 0.84 at the surface": [
            f"{1.609 * math.exp(-1.5 * x) + 0.162:.2f}" for x in (1 / 3, 1 / math.sqrt(3))
        ]
        == ["1.14", "0.84"],
        "tube of 12 and 15 mm: 1.027, 1.30, 1.33 and 0.37": [
            f"{wall:.3f}",
            f"{wall**STEEL_EXPONENT:.2f}",
            f"{STEEL_RATIO / wall:.2f}",
            f"{wall**STEEL_EXPONENT / 3.5:.2f}",
        ]
        == ["1.027", "1.30", "1.33", "0.37"],
        "hardening 2.6 and 2.8 for dwells to 0.9 and 0.7, instead of 3.1": [
            f"{five['hardening']['surface_overtakes_at'][end][law]:.1f}"
            for end in ("0.9", "0.7")
            for law in ("hardening", "perfectly_plastic")
        ]
        == ["2.6", "3.1", "2.8", "3.1"],
    }
    wrong = [what for what, right in said.items() if not right]
    if wrong:
        raise SystemExit(f"not the stored numbers: {wrong}")
    (HERE / "layers.json").write_text(
        json.dumps({"tables": tables}, ensure_ascii=False, indent=1) + "\n"
    )
    (HERE / "layers-cracks.json").write_text(json.dumps(cracks, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
