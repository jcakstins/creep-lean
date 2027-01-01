"""Section 4: application of the theorems to published creep tests, and the creep strength of the
layer inferred from the published creep rates, with its limitations."""

from __future__ import annotations

import math

import tabard as tb
from paperkit import (
    Context,
    bullets,
    count,
    hours,
    sig,
    text,
)

import figures
from tables import upper


def _percent(strain: float, digits: int = 2) -> str:
    return sig(100.0 * strain, digits)


def outward(strain: float, digits: int = 2) -> str:
    """A limit of the strain as a percentage with its sign, rounded away from zero."""
    return ("+" if strain > 0 else "\u2212") + upper(100.0 * abs(strain), digits)


def _quoted(results: dict) -> list[dict]:
    """The cases with the creep strength ratios inferred here, without those of the lower ratio."""
    earlier = results["published_tests"]["earlier_value"]["strength_ratio"]
    return [row for row in results["cases"]["rows"] if row["strength_ratio"] > earlier + 1e-9]


def quoted_allowances(results: dict) -> list[float]:
    """The signed redistribution allowance of the layer in each of these cases."""
    return [row["layer_over_strain"] for row in _quoted(results)]


def section(paper: Context) -> list:
    results = paper.results
    n = paper.numbered
    study = results["published_tests"]
    thick = [row for row in study["rows"] if row["layer_share"] > 0.05]
    (thin,) = (row for row in study["rows"] if row["layer_share"] <= 0.05)
    implied = [row["strength_ratio_needed"] for row in thick]
    # the same inference with the area fraction of [@chevalier2018]: rho - 1 goes as 1 / fraction
    internal = study["earlier_value"]["solid_specimen_layer_share"]
    deeper = [1 + (ratio - 1) * thick[0]["layer_share"] / internal for ratio in implied]
    reductions = [row["measured_reduction"] for row in thick]
    earlier = study["earlier_value"]["strength_ratio"]
    cases = results["cases"]["rows"]
    over = quoted_allowances(results)
    constants = [row["time_constant"] for row in _quoted(results)]
    low_tensile, high_tensile = results["cases"]["tensile_ratios"]
    single = results["cases"]["single_specimens"]
    cracking = results["cases"]["cracking_strain"]
    history = results["history"]
    rise = history["steady_stresses"][0] - history["stress"][0][0]  # of the bulk, MPa
    hardening = math.floor(rise / history["allowance"] / 1000) * 1000  # rounded down: a limit
    loading = results["graded_loading"]
    _, graded = loading["rows"]
    assert min(over) < 0 < max(over), "the text says the transient can have either sign"
    proof = study["proof_stress_as_received"]
    lowest = min(row["load"] for row in cases)
    below = [row for row in cases if row["start_stresses"][0] < proof]
    assert proof < lowest, "the text says that all test stresses exceed the proof stress"
    assert all(row["load"] == lowest and row["layer_share"] > 0.05 for row in below), (
        "the text names one stress and one layer for which the bulk is below its proof stress"
    )
    unyielded = [row["start_stresses"][0] for row in below]
    ratio = results["cases"]["modulus_ratio"]
    others = results["cases"]["other_moduli"]
    assert others[0]["modulus_ratio"] == 1.0, "the text begins with one modulus"
    widest = [f([o["over_strain"][i] for o in others]) for i, f in ((0, min), (1, max))]
    return [
        "## Application to published creep tests {#sec:tests}",
        "### Test data and numerical solution",
        text(
            "Eaton-Mckay et al. measured minimum creep rates at 550 °C on 7 mm specimens of Type",
            "316H steel, in the as-received condition and after pre-carburisation in simulated",
            "reactor gas [@eatonmckay2022]. The reported carburised depth, defined at a hardness",
            f"of 120 % of that of the bulk, was {1000 * thick[0]['carburised_depth']:.0f} µm",
            f"({100 * thick[0]['layer_share']:.1f} % of the section) for {count(len(thick))}",
            f"tests and {1000 * thin['carburised_depth']:.0f} µm",
            f"({100 * thin['layer_share']:.1f} %) for one. The bulk is assumed to creep",
            f"according to Norton's law, fitted to the {study['as_received_tests']} as-received",
            f"rates of the same cast ($n = {sig(study['fitted_exponent'])}$). The layer is",
            "assumed to follow Norton's law with the same exponent, because its creep law is not",
            "among the values published with the tests. Its modulus is not among them either and",
            f"is taken as {sig(ratio, 3)} times that of the bulk, the ratio of the values given",
            "for carburised and uncarburised Type 316H steel at 550 °C in [@cakstins2020].",
            "The *creep strength ratio* $rho$ is the stress of the layer divided by that",
            "of the bulk at equal creep rate. Appendix C lists the values and the cases. The",
            "model of @eq:model was integrated for the two creep strains with the LSODA method",
            "[@petzold1983] of SciPy [@virtanen2020], without use of the reduction of",
            f"{n.name('reduction')}. The inequalities of {n.name('one-way')} and",
            f"{n.name('strain-bound')}, and those of {n.name('upper-bound')} for stress and",
            f"creep strain, were verified at every stored instant of all {len(cases)} cases.",
        ),
        "### Redistribution strain of the layer",
        text(
            "All test stresses exceed the proof stress of the as-received material,",
            f"{proof:.0f} MPa, and the initial state of the dwell is assumed to be determined by",
            "plasticity. It is further assumed that neither material yields again during the",
            f"dwell. At {lowest:.0f} MPa the bulk below the deeper layer then carries",
            f"{min(unyielded):.0f} to {max(unyielded):.0f} MPa, which is less than this proof",
            "stress. One parameter of the tensile curve of the",
            "layer enters the model, the *tensile ratio* $tau$, defined as the stress of the",
            "layer divided by that of the bulk at the end of loading. The initial and the",
            "steady-state stresses then have the same form,",
        ),
        tb.equation(
            "sigma_1 (0) = P / (phi_1 + phi_2 tau), quad sigma_1^* = P / (phi_1 + phi_2 rho), "
            "quad a_2 approx P / E_2 (tau - rho)",
            label="eq:thin",
        ),
        text(
            "with the stresses of the layer at $tau$ and $rho$ times these values",
            f"({n.name('layer')}, Appendix A). Here $a_2 = Z (sigma_2 (0) - sigma_2^*) \\/ E_2$",
            f"is the redistribution allowance of {n.name('strain-bound')} with a sign, positive",
            "if the layer is the bar that sheds stress, and the last expression is its value for",
            "a thin layer. Under a tensile load the layer therefore sheds stress if $tau > rho$,",
            "that is, if its strength relative to the bulk is higher in tension than in creep,",
            "and gains stress if $tau < rho$. The published proof stresses give $tau =",
            f"{sig(study['specimen_proof_stress']['tensile_ratio'], 2)}$ from the mean of the",
            f"specimens and $tau = {sig(high_tensile, 2)}$ from the layer itself. The cases use",
            f"{sig(high_tensile, 2)} and, as a rounded lower value, {sig(low_tensile, 2)}. The",
            f"creep strength ratio inferred below is between {sig(min(implied), 2)} and",
            f"{sig(max(implied), 2)}, so that either sign is possible. In the cases with these",
            "ratios of tensile and creep strength and of the moduli",
            f"the creep strain of the layer remains within {outward(min(over), 1)} to",
            f"{outward(max(over))} % strain of the steady-state line",
            f"({n.name('strain-bound')}; evaluated, and confirmed by the numerical solution).",
            f"For a modulus of the layer between {others[0]['modulus_ratio']:g} and",
            f"{sig(others[-1]['modulus_ratio'], 3)} times that of the bulk, which includes the",
            "range of the values given in [@cakstins2020], the bound is widest with equal",
            f"moduli, {outward(widest[0])} to {outward(widest[1])} %.",
            f"Single specimens give $tau$ from {sig(single['tensile_ratios'][0], 2)} to",
            f"{sig(single['tensile_ratios'][1], 2)}. Over this range, for the same stresses and",
            f"creep strength ratios and a modulus of {sig(ratio, 3)} times that of the bulk, the",
            "bound for the deeper layer is",
            f"{outward(single['over_strain'][0])} to {outward(single['over_strain'][1])} %.",
            "For given ratios and stress the allowance of a thin layer is inversely proportional",
            "to its modulus (@eq:thin). For comparison, cracks as deep as the layer were",
            "reported in the tests once the creep strain of the specimen had reached",
            f"{100 * cracking:.1f} %. The time constant of the redistribution,",
            f"{hours(float(sig(min(constants), 2)))} to {hours(float(sig(max(constants), 2)))}",
            "hours for the same stresses, creep strength ratios and modulus and both layers, does",
            "not enter the bound.",
        ),
        tb.figure(
            figures.redistribution(results),
            caption=(
                "Stress redistribution between bulk and layer after plastic loading to "
                f"{history['load']:.0f} MPa, for a layer of {100 * history['layer_share']:.1f} % "
                f"of the section with {sig(ratio, 3)} times the modulus of the bulk, a tensile "
                f"ratio of "
                f"{sig(history['tensile_ratio'])} and a creep strength ratio of "
                f"{sig(history['strength_ratio'])} (numerical solution). (a) "
                "Stress of each bar normalised by the mean stress, with the single-point bound of "
                "@eq:single on the stress of the layer and the steady-state stresses, "
                "against the time divided by the time constant $tau$ of "
                f"{n.name('norton')}, {sig(history['time_constant'], 2)} hours, on a logarithmic "
                "scale. (b) Deviation of the creep strain of each "
                "bar from the steady-state line, with the redistribution allowance (shaded)."
            ),
            label="fig:redistribution",
            place="top",
        ),
        text(
            f"@fig:redistribution shows, for the layer of {100 * history['layer_share']:.1f} %",
            f"at {history['load']:.0f} MPa after plastic loading, the case with the largest",
            "transient among those with",
            "the creep strength ratios inferred below. The creep strains of the two bars deviate",
            "from the steady-state line in opposite directions and remain within the allowance",
            f"of {upper(100 * history['allowance'], 3)} %. The solution of @eq:single lies above",
            "the stress of the layer in the two-bar solution, as required by",
            f"{n.name('upper-bound')}, by at most",
            f"{sig(history['largest_gap_to_single_point'], 2)} MPa. With the steady-state stress",
            "of the layer in the two-bar structure as its primary stress, the single-point",
            "equation is nearly exact in this computed case.",
        ),
        text(
            f"The stress of the bulk increases by {sig(rise, 2)} MPa during this redistribution.",
            "A material that has been loaded plastically can yield again when its stress",
            "increases. With a hardening modulus, the increase of stress per unit of plastic",
            f"strain, below {hours(hardening)} MPa the additional plastic strain of the bulk alone",
            "would exceed the allowance. The computed ranges do not apply in that case.",
        ),
        text(
            f"For {n.name('many-bars')} the deeper layer was divided into {loading['slices']}",
            f"rings on a core and loaded to {loading['load']:.0f} MPa. The creep strength is",
            "proportional to hardness (an assumption made",
            "here only to construct a test case), the hardness decreases from the published peak",
            "at the surface along an assumed profile through the published depth, and the",
            "tensile ratio and the modulus increase with the hardness, to",
            f"{sig(graded['surface_tensile_ratio'])} and {sig(ratio, 3)} times the modulus of the",
            "bulk at the surface. The spread of the",
            f"over-strains is {_percent(graded['spread'], 2)} % strain, and the largest",
            "deviation of a creep strain from the steady-state line in the numerical solution is",
            f"{_percent(graded['largest_departure_from_line'], 2)} %. The stress of",
            f"{count(graded['slices_whose_stress_turns'])} slices within the layer decreases",
            "below its steady-state value and subsequently increases, by up to",
            f"{sig(graded['largest_stress_beyond_its_ends'], 1)} MPa. The effect is small, but",
            "it shows that monotonic redistribution, which is proved for two bars, does not",
            "extend to more bars in general.",
        ),
        "### Inferred creep strength of the layer",
        text(
            "In practice the creep rate of the layer is inferred from the secondary creep rate",
            "of carburised specimens, with the layer taken as uniform [@hughes2019]. The steady",
            f"state ({n.name('layer')}, part (i), Appendix A) provides the formula for this",
            "inference: a uniform layer with $rho > 1$ lowers the steady creep rate of the",
            f"specimen by the factor $R = (phi_1 + phi_2 rho)^n$. The {count(len(thick))} tests",
            "on the deeper layer, with creep rates lower than in the as-received condition by",
            f"factors of {sig(min(reductions), 2)} to {sig(max(reductions), 2)}, then imply",
            f"$rho$ between {sig(min(implied), 2)} and {sig(max(implied), 2)} (@tbl:published).",
            "The one test on the shallow layer would require $rho =",
            f"{sig(thin['strength_ratio_needed'], 2)}$ and a layer stress of approximately",
            f"{float(sig(thin['layer_stress_needed'], 2)):.0f} MPa, which is not credible, and",
            "this test is therefore outside the scope of the model. These values are an",
            "interpretation of the data and not a finding, and they are subject to four",
            "limitations.",
        ),
        bullets(
            "*Definition of the layer.* The implied excess strength is inversely proportional to "
            "the area fraction assigned to the layer: $rho - 1 = (R^(1\\/n) - 1) \\/ phi_2$. The "
            "depth used is the published one, at 120 % of the bulk hardness. For plant components "
            "a depth of 0.25 to 1 mm is quoted at 10 % above the bulk hardness [@hughes2019], and "
            "an internal analysis of 7 mm pre-carburised specimens uses 250 µm on that "
            f"definition, approximately {100 * internal:.0f} % of the section [@chevalier2018]. "
            "With that area fraction the same rates imply $rho$ between "
            f"{sig(min(deeper), 3)} and {sig(max(deeper), 3)}. The bounds of @sec:results hold for "
            "any choice, whereas the implied ratio depends on it.",
            "*Thermal ageing.* The reference rates are from as-received specimens and not from "
            "specimens subjected to the same thermal history without the gas. The authors of the "
            "tests cite a study that found no change in creep properties due to that history "
            "alone [@eatonmckay2022], and an internal report finds no significant effect of that "
            "ageing on the bulk creep properties, in two tests [@chevalier2018]. No such control "
            "is among the published tests considered here.",
            "*Minimum creep rate.* The minimum creep rate represents the steady state only if the "
            "layer is intact. The layer may crack before the minimum is reached, and a cracked "
            "layer does not carry its share of the load. An internal report disregards the "
            "minimum rates of its carburised solid bars for this reason: they were reached at "
            "creep strains well beyond 1 %, by which the layer is expected to be extensively "
            "cracked. It relies instead on one hollow specimen, which gives the lower strength "
            f"ratio of {sig(earlier, 3)} [@chevalier2018]. The inference made here from solid bars "
            "is open to the same objection.",
            "*Hardness.* The peak hardness of the layer "
            f"({sig(thick[0]['hardness_ratio'], 2)} times that of the bulk) and its proof stress "
            f"({sig(study['proof_stress_ratio'], 2)} times) are comparable with the implied "
            "$rho$, but proportionality between creep strength and hardness is an assumption "
            "without support. In one published case an increase in tensile strength is not "
            "accompanied by a comparable increase in creep strength. Type 316H steel "
            "pre-compressed to 8 % has a proof stress at 550 °C of approximately 257 MPa, against "
            "170 MPa in the as-received condition, while its creep curve at 300 MPa shows a "
            "secondary rate that is lower by a factor of approximately two [@mehmanparast2013]. "
            "For an exponent near 10 this corresponds to less than 10 % in creep strength. (The "
            "ratio of the rates was read from Fig. 1(b) of that source for the present work, and "
            "the as-received specimen had itself been strained by approximately 4 % on loading.) "
            "The hardening in this case is due to cold work and not to carbon. It shows only that "
            "the inference of creep strength from hardness requires separate evidence.",
        ),
    ]
