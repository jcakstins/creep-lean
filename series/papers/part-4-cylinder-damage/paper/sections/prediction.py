"""Section 4: the prediction for a tube test, and what it rests on."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    bullets,
    count,
    sig,
    text,
)

import figures
from facts import SPINDLER_HIGH, SPINDLER_LOW, facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    low, high = f.stored(SPINDLER_LOW), f.stored(SPINDLER_HIGH)
    highest = f.factors[-1]
    # the sentences below name the two ends of the range
    assert f.factors[0] is low and highest.name == "Kim et al."
    normalised = highest.value / highest.uniaxial
    reading = paper.results["reading_from_loading"]
    loading = reading["rows"]
    return [
        "## A prediction for a tube test {#sec:prediction}",
        text(
            "Part III read the published crack depths in pre-carburised bars",
            "[@eatonmckay2022] as a creep strain at which the mean crack reaches the",
            f"carburised depth: {span(f.uniaxial_strain, 3)} % in the three treatments with",
            "six or more tests [@cakstins2026c]. Suppose that the creep damage of a slice at",
            "depth $x$ of a tube reaches one, by ductility exhaustion, when its equivalent",
            "creep strain reaches that uniaxial strain $d(x)$ times a multiaxial factor $F$.",
            "The model has no crack: a damage of one is where it puts the start of one. Then",
            f"by {n.name('surface-strain')} the hoop creep strain of the outer surface at",
            "which a damage of one reaches the depth $x$ is",
        ),
        tb.equation(
            "epsilon_theta (b) = sqrt(3) / 2 ((b - x) / b)^2 F d(x)",
            label="eq:tube",
        ),
        text(
            f"The factor of geometry is {span(f.geometry, 3)} for the tubes of @sec:damage.",
            f"By {n.name('stress-state')}, each published $F$ is within the layer at or above",
            "its value at the free surface, which is the same for every tube. The surface value",
            "is used. At the carburised depth of these layers the factors are higher than that",
            f"by at most {sig(100 * f.excess_at_depth(), 2)} %. The published factors do not",
            "agree on the value. At the",
            f"2:1 stress state of the surface the {count(len(f.factors))} forms of",
            f"@tbl:factors give {span([factor.value for factor in f.factors])}, from",
            "Spindler's form with $p = 2.38$ and $q = 1.04$ to the form of [@kim2012]. The",
            "prediction is therefore a range:",
        ),
        text(
            "> **Prediction.** A carburised tube of Type 316H under internal pressure reaches",
            "a creep damage of one through its carburised layer at a hoop creep strain of the",
            "outer surface of",
            f"{span(f.hoop_strains())} %, against {span(f.uniaxial_strain, 3)} % creep strain",
            "for the same in a uniaxial test.",
        ),
        tb.figure(
            figures.prediction(f),
            caption=(
                "The prediction by published multiaxial ductility factor: the range over the "
                "tubes and treatments, with the value of the factor at the free surface. The "
                "pair of constants advised for a carburised layer [@chevalier2018] is in the "
                "accent colour. The band is the creep strain for the same in the uniaxial "
                "tests."
            ),
            label="fig:prediction",
        ),
        text(
            "An interrupted creep test on a pressurised carburised tube, sectioned as the",
            "uniaxial tests were, would check it, and would tell the factors apart:",
            f"Spindler's two pairs of constants alone give {span(low.hoop_strain)} % and",
            f"{span(high.hoop_strain)} %. The prediction rests on the following.",
        ),
        bullets(
            "*The uniaxial strain.* It is read from mean crack depths, and Part III does not "
            "offer it as a firm number. On the deepest crack of each section the carburised "
            f"depth was already passed in tests interrupted at {span(f.deepest_strain)} % "
            "creep strain, and the prediction falls in proportion. The bounding creep "
            "ductility advised for the layer at 550 °C is 0.75 % [@chevalier2018].",
            "*The factor in the layer.* A factor fitted to uncarburised steel is taken to "
            "hold in carburised material, and the strain of a bar read from its cracks, which "
            "includes "
            "whatever a growing crack does to the stress ahead of it, to transfer to a tube.",
            "*Which factor.* [@wen2016] attribute $p = 0.15$, $q = 1.25$ to Type 316 and "
            "$p = 2.38$, $q = 1.04$ to Type 304; [@meng2019] give the second pair as the one "
            "used for Type 316. The original [@spindler2004] was not read. An internal "
            "report advises the second pair with the ductility of a carburised layer, as "
            "the pair for failures of lower ductility and the more onerous of the two, "
            "and says that there is no direct evidence for the choice [@chevalier2018]. "
            "On that advice the prediction is the bottom of the range, "
            f"{span(low.hoop_strain)} %. Both pairs are kept in the range. The form of "
            "[@kim2012] was "
            "fitted to a fracture toughness test and is "
            f"{sig(highest.uniaxial, 3)} in uniaxial tension; relative to that it gives "
            f"{sig(normalised, 2)}, and the top of the range would be "
            f"{sig(max(highest.hoop_strain) / highest.uniaxial, 2)} %.",
            "*The steady state.* The prediction takes the tube to be in it from the start. In "
            "the solver runs the layer crept more slowly before it than @eq:record says: at a "
            f"reference stress of {f.reference_stress:.0f} MPa, the von Mises stress at the "
            "surface of the same tube without a layer in the steady state, its creep strain ended "
            f"{span(f.lags())} % strain behind what the diameter records, whether the layer was "
            "there at loading or hardened under load. The prediction omits this lag, which "
            "would raise the reading. "
            f"With a uniform layer {sig(reading['strength_ratio'], 3)} times as strong as the bulk "
            "that is there at loading, the same reference stress, the factor at the bottom of the "
            "range and damage added up from loading, the damage at the carburised depth reaches "
            "one "
            f"at a hoop creep strain of {span([r['hoop_creep_strain'] for r in loading])} % and "
            f"a gain in diameter of {span([r['diameter'] for r in loading])} %, against "
            f"{span([r['steady_from_the_start'] for r in loading])} % here.",
        ),
    ]
