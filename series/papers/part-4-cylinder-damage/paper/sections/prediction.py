"""Section 4: the predicted hoop creep strain for a tube test, and its assumptions."""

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

ADVISED = 0.75  # %, the bounding creep ductility of the layer in the report of 2018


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
    same_factor = max(
        r["hoop_creep_strain_with_the_surface_factor"] / r["steady_from_the_start"] - 1.0
        for r in loading
    )
    elastic = span([100 * share for share in f.elastic_shares_of_the_lags()])
    modulus_ratio = paper.results["modulus_ratio"]
    advised = [
        strain * ADVISED / uniaxial
        for strain, uniaxial in zip(low.hoop_strain, f.uniaxial_strain, strict=True)
    ]
    deepest = [strain for value in f.deepest_strain for strain in f.hoop_strains_for(value)]
    extrapolated, tested = f.extrapolated
    return [
        "## Predicted hoop creep strain for a tube test {#sec:prediction}",
        "### Hoop creep strain at a given depth of damage",
        text(
            "A straight line fitted to the published crack depths in pre-carburised bars",
            "[@eatonmckay2022] gives the creep strain at which the mean crack depth reaches the",
            f"carburised depth: {span(f.uniaxial_strain, 3)} % in the three treatments with six",
            f"or more tests [@cakstins2026c]. In one of them ({extrapolated}) this is an",
            f"extrapolation, since the tests extend to {tested:.2f} %. It is assumed that the",
            "creep damage at the depth $x$ of a tube reaches one, by ductility exhaustion, when",
            "the equivalent creep strain at that depth reaches this uniaxial strain $d(x)$",
            "multiplied by a multiaxial factor $F$. The model contains no crack, and a damage of",
            f"one represents crack initiation. By {n.name('surface-strain')} the hoop creep",
            "strain of the outer surface at which a damage of one reaches the depth $x$, in a",
            "tube that is in its steady state from the start, is",
        ),
        tb.equation(
            "epsilon_theta (b) = sqrt(3) / 2 ((b - x) / b)^2 F d(x)",
            label="eq:tube",
        ),
        text(
            f"The geometric factor is {span(f.geometry, 3)} for the tubes of @sec:damage and",
            f"these three treatments. By {n.name('stress-state')}, each published $F$ within the",
            "layer is not lower than its value at the free surface, which is the same for every",
            "tube. The surface value is used. At the carburised depth of these layers the",
            f"factors exceed this value by up to about {sig(100 * f.excess_at_depth(), 2)} %.",
        ),
        "### Predicted range",
        text(
            "The published factors differ from each other. At the",
            f"2:1 stress state of the surface the {count(len(f.factors))} forms of",
            f"@tbl:factors give {span([factor.value for factor in f.factors])}, from",
            "Spindler's form with $p = 2.38$ and $q = 1.04$ to the form of [@kim2012]. The",
            "prediction is therefore given as a range (@fig:prediction):",
        ),
        text(
            "> **Prediction.** If a published factor and the strain read from the uniaxial tests",
            "hold in the layer, a tube of Type 316H of the sizes of @sec:damage, carburised as",
            "in these tests and tested at 550 °C, with closed ends under internal pressure and",
            "in its steady state from the start, reaches a creep damage of one through its",
            "carburised layer at a hoop creep strain of the outer surface of",
            f"{span(f.hoop_strains())} %, compared with {span(f.uniaxial_strain, 3)} % creep",
            "strain for the same damage in a uniaxial test.",
        ),
        tb.figure(
            figures.prediction(f),
            caption=(
                "Predicted hoop creep strain of the outer surface at a creep damage of one "
                "through the carburised layer, for each published multiaxial ductility factor "
                "and a tube in its steady state from the start. Bars: range over the tubes and "
                "treatments, with the value of the factor at the free surface. Blue: constants "
                "advised for a carburised layer [@chevalier2018]. Grey band: creep strain at the "
                "same damage in the uniaxial tests."
            ),
            label="fig:prediction",
        ),
        text(
            "An interrupted creep test on a pressurised carburised tube, sectioned in the same",
            "way as the specimens of the uniaxial tests, would test the prediction. It could also",
            "discriminate between the factors that differ most, if the scatter of the crack depth",
            "is small enough: the two pairs of constants of Spindler's form give",
            f"{span(low.hoop_strain)} % and {span(high.hoop_strain)} %.",
        ),
        "### Assumptions and uncertainty",
        bullets(
            "*Uniaxial strain.* The value is read from mean crack depths. It was concluded in "
            "[@cakstins2026c] that these depths do not support a ductility profile of the layer "
            "and that such a reading is not conservative. Its use as $d(x)$ is therefore an "
            "assumption. In each of the three treatments the deepest crack of at least one section "
            f"had passed the carburised depth at a creep strain of {span(f.deepest_strain)} %. "
            f"With these strains the range is {span(deepest)} %. The bounding creep ductility "
            f"advised for the layer at 550 °C is {ADVISED} % [@chevalier2018]. With this value as "
            f"$d(x)$ the range is {span(f.hoop_strains_for(ADVISED))} %.",
            "*Transferability to the layer.* A factor fitted to uncarburised steel is assumed to "
            "hold in carburised material. The strain read from the cracks in a bar, which includes "
            "any effect of a growing crack on the stress ahead of it, is assumed to apply to a "
            "tube.",
            "*Choice of the factor.* [@wen2016] attribute $p = 0.15$, $q = 1.25$ to Type 316 and "
            "$p = 2.38$, $q = 1.04$ to Type 304, whereas [@meng2019] give the second pair as the "
            "one used for Type 316. The original [@spindler2004] was not read. An internal "
            "report advises the second pair with the ductility of a carburised layer, as "
            "the pair for failures of lower ductility and the more onerous of the two, "
            "and states that there is no direct evidence for the choice [@chevalier2018]. "
            "With that pair the prediction is the lower end of the range, "
            f"{span(low.hoop_strain)} %, and with the bounding ductility of the same report as "
            f"well it is {span(advised)} %. Both pairs are retained in the range. The form of "
            "[@kim2012] was fitted to a fracture toughness test and gives "
            f"{sig(highest.uniaxial, 3)} in uniaxial tension. Relative to that value it gives "
            f"{sig(normalised, 2)} at the surface, and the upper end of the range would be "
            f"{sig(max(highest.hoop_strain) / highest.uniaxial, 2)} %.",
            "*Steady state from the start.* Solutions were computed for the tubes of @sec:damage "
            f"and a uniform layer {sig(f.solver_depth, 3)} mm deep with "
            f"{span(f.solver_strengths, 3)} times the creep strength of the bulk. In these "
            "solutions the creep rate of the layer "
            "before the steady state was lower than that given by @eq:record for the total hoop "
            "strain rate of the outer surface. At a reference "
            f"stress of {f.reference_stress:.0f} MPa, which is the von Mises stress at the "
            "surface of the same tube without a layer in the steady state, the creep strain at the "
            "surface of "
            f"the layer at the end of the analysis was lower by {span(f.lags(modulus_ratio))} % "
            "strain than "
            "that inferred from the diameter, for a pre-carburised layer and for a layer "
            f"formed under load with {sig(modulus_ratio, 3)} times the modulus of the bulk "
            f"[@cakstins2020], and by {span(f.lags(1.0))} % with the modulus of the bulk. "
            f"{elastic} % of this difference is elastic strain, which the "
            "surface gains as its stress increases. The difference is proportional to the "
            "reference stress, and the elastic part has to be subtracted from a measured increase "
            "in diameter. The hoop creep strain at damage changes little. For the same tubes and a "
            "uniform pre-carburised layer of the carburised depth of each of the three "
            "treatments, with "
            f"{sig(reading['strength_ratio'], 3)} times the strength and "
            f"{sig(modulus_ratio, 3)} times the modulus of the bulk, the same "
            "reference stress, the factor at the lower end of the range and the damage "
            "accumulated from loading, the damage at the carburised depth reaches one at a hoop "
            f"creep strain of {span([r['hoop_creep_strain'] for r in loading])} % and an increase "
            f"in diameter of {span([r['diameter'] for r in loading])} %, compared with "
            f"{span([r['steady_from_the_start'] for r in loading])} % according to @eq:tube. The "
            "difference in the hoop creep strain is mainly due to the factor at the carburised "
            "depth, which exceeds $F_0$. With $F_0$ in both calculations it is up to about "
            f"{sig(100 * same_factor, 2)} % of the value.",
        ),
    ]
