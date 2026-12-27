"""Section 5: what the theorems give for the published specimens, and the creep strength that
the published creep rates imply, with its caveats."""

from __future__ import annotations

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


def _percent(strain: float, digits: int = 2) -> str:
    return sig(100.0 * strain, digits)


def _signed(strain: float, digits: int) -> str:
    """A strain as a percentage with its sign, the minus as a minus sign."""
    return ("+" if strain > 0 else "\u2212") + _percent(abs(strain), digits)


def section(paper: Context) -> list:
    results = paper.results
    n = paper.numbered
    study = results["published_tests"]
    thick = [row for row in study["rows"] if row["layer_share"] > 0.05]
    (thin,) = (row for row in study["rows"] if row["layer_share"] <= 0.05)
    implied = [row["strength_ratio_needed"] for row in thick]
    # the same reading with the share of [@chevalier2018]: rho - 1 goes as 1 / share
    internal = study["earlier_value"]["solid_specimen_layer_share"]
    deeper = [1 + (ratio - 1) * thick[0]["layer_share"] / internal for ratio in implied]
    reductions = [row["measured_reduction"] for row in thick]
    earlier = study["earlier_value"]["strength_ratio"]
    cases = results["cases"]["rows"]
    quoted = [row for row in cases if row["strength_ratio"] > earlier + 1e-9]
    over = [row["layer_over_strain"] for row in quoted]
    constants = [row["time_constant"] for row in quoted]
    low_tensile, high_tensile = results["cases"]["tensile_ratios"]
    single = results["cases"]["single_specimens"]
    cracking = results["cases"]["cracking_strain"]
    history = results["history"]
    loading = results["graded_loading"]
    _, graded = loading["rows"]
    assert min(over) < 0 < max(over), "the text says the transient can go either way"
    return [
        "## The published specimens {#sec:tests}",
        text(
            "Eaton-Mckay and co-authors measured minimum creep rates at 550 °C on 7 mm",
            "specimens of Type 316H steel, as received and after pre-carburisation in",
            "simulated reactor gas [@eatonmckay2022]. They give a carburised depth, taken where",
            "the hardness is 120 % of the bulk, of",
            f"{1000 * thick[0]['carburised_depth']:.0f} µm",
            f"({100 * thick[0]['layer_share']:.1f} % of the section) for {count(len(thick))}",
            f"tests and {1000 * thin['carburised_depth']:.0f} µm",
            f"({100 * thin['layer_share']:.1f} %) for one.",
            "Here the bulk creeps by Norton's law fitted to the",
            f"{study['as_received_tests']} as-received rates of the same cast",
            f"($n = {sig(study['fitted_exponent'])}$), and the layer needs $rho$ times the",
            "stress of the bulk for the same rate: the *creep strength ratio*. Appendix C",
            "lists the values and the cases. The model @eq:model is integrated for the two",
            "creep strains with",
            "the LSODA method [@petzold1983] of SciPy [@virtanen2020], without the reduction",
            f"of {n.name('reduction')}, and the inequalities of {n.name('one-way')},",
            f"{n.name('strain-bound')} and {n.name('upper-bound')} are asserted at every",
            f"stored instant of all {len(cases)} cases.",
        ),
        text(
            "**The transient is bounded, and its sign is open.** All the test stresses",
            "exceed the proof stress of the bulk, so plasticity sets the start of the dwell.",
            "One number of the layer's tensile curve matters to the model, the *tensile",
            "ratio* $tau$: the stress of the layer over that of the bulk when loading ends.",
            "The start and the steady state then have the same form,",
        ),
        tb.equation(
            "sigma_1 (0) = P / (phi_1 + phi_2 tau), quad sigma_1^* = P / (phi_1 + phi_2 rho), "
            "quad a_2 approx P / E_2 (tau - rho)",
            label="eq:thin",
        ),
        text(
            f"with the layer at $tau$ and $rho$ times these ({n.name('layer')}, Appendix A). Here",
            "$a_2 = Z (sigma_2 (0) - sigma_2^*) \\/ E_2$ is the redistribution allowance of",
            f"{n.name('strain-bound')} with a sign, positive if the layer is the bar that sheds,",
            "and the last expression is its value for a thin layer: *the",
            "layer sheds stress if it is stronger in tension than in creep, relative to the",
            "bulk, and gains stress otherwise.* The published proof stresses give a",
            f"$tau$ of {sig(study['specimen_proof_stress']['tensile_ratio'], 2)} from the mean of",
            f"the specimens and of {sig(high_tensile, 2)} from the layer itself. The cases take",
            f"{sig(high_tensile, 2)} and, as a round lower value, {sig(low_tensile, 2)}. The",
            f"reading below puts $rho$ between {sig(min(implied), 2)} and {sig(max(implied), 2)},",
            "so either sign is possible. Over those cases the creep strain of the layer stays",
            f"within {_signed(min(over), 1)} to {_signed(max(over), 2)} % strain of the",
            f"steady-state line ({n.name('strain-bound')}; evaluated, and confirmed by the",
            f"solver). Single specimens give $tau$ from {sig(single['tensile_ratios'][0], 2)} to",
            f"{sig(single['tensile_ratios'][1], 2)}. Over this range the bound for the deeper",
            f"layer is {_signed(single['over_strain'][0], 2)} to",
            f"{_signed(single['over_strain'][1], 2)} %. For scale, the tests report cracks as",
            "deep as the layer once the creep",
            f"strain of the specimen has reached {100 * cracking:.1f} %. The time constant of",
            f"the redistribution, {hours(float(sig(min(constants), 2)))} to",
            f"{hours(float(sig(max(constants), 2)))} hours in these cases, does not enter the",
            "bound.",
        ),
        tb.figure(
            figures.redistribution(results),
            caption=(
                f"The {100 * history['layer_share']:.1f} % layer loaded plastically to "
                f"{history['load']:.0f} MPa with a tensile ratio of "
                f"{sig(history['tensile_ratio'])} and a creep strength ratio of "
                f"{sig(history['strength_ratio'])}, from the solver. Left: stress in "
                "each bar over the applied stress, with the single-point bound of @eq:single "
                "on the layer and the steady states (logarithmic time axis). Right: creep "
                "strain of each bar beyond the steady-state line, with the redistribution "
                "allowance (shaded)."
            ),
            label="fig:redistribution",
        ),
        text(
            "@fig:redistribution shows the largest transient of the cases for the layer",
            f"of {100 * history['layer_share']:.1f} % at {history['load']:.0f} MPa. The",
            "creep strains of the two bars leave the",
            "steady-state line in opposite directions and stay inside the allowance of",
            f"{_percent(history['allowance'])} %. The solution of @eq:single lies above the",
            f"two-bar stress, as {n.name('upper-bound')} requires, by no more than",
            f"{sig(history['largest_gap_to_single_point'], 2)} MPa: with the steady-state",
            "stress of the structure as its primary stress, the single-point equation is",
            "here almost exact (observed in the solver).",
        ),
        text(
            f"For {n.name('many-bars')} the layer was cut into {loading['slices']} rings on a",
            "core, with a creep strength taken in proportion to the published hardness (an",
            "assumption, used here only to make a test case) and a tensile ratio of",
            f"{sig(graded['surface_tensile_ratio'])} at the surface. The spread of",
            f"the over-strains is {_percent(graded['spread'], 2)} % strain, and the largest",
            "departure of a creep strain from the steady-state line in the solver's history",
            f"is {_percent(graded['largest_departure_from_line'], 2)} %. The stress of",
            f"{count(graded['slices_whose_stress_turns'])} slices inside the layer falls below",
            "its steady-state value and then rises again, by up to",
            f"{sig(graded['largest_stress_beyond_its_ends'], 1)} MPa: small, but one-way",
            "movement is a property of two bars.",
        ),
        text(
            "**The creep strength that the published rates imply.** The creep rate of the",
            "layer is read in practice from the secondary creep rate of carburised",
            "specimens, with the layer taken as uniform [@hughes2019], and the steady state",
            f"({n.name('norton')}, Appendix A) is the formula for that reading: a uniform",
            "layer lowers the steady",
            "creep rate of the specimen by the factor $R = (phi_1 + phi_2 rho)^n$. The",
            f"{count(len(thick))} tests on the deeper layer, with rates lower than as received",
            f"by factors of {sig(min(reductions), 2)} to {sig(max(reductions), 2)}, then imply",
            f"$rho$ between {sig(min(implied), 2)} and {sig(max(implied), 2)}",
            "(@tbl:published). The one test on the shallow layer would need",
            f"$rho = {sig(thin['strength_ratio_needed'], 2)}$ and a layer stress of about",
            f"{float(sig(thin['layer_stress_needed'], 2)):.0f} MPa, which is not credible:",
            "that test is outside the model. These values are a reading and not a finding,",
            "and four things limit them.",
        ),
        bullets(
            "*What is called the layer.* The implied excess strength is inversely "
            "proportional to the share taken as layer: "
            "$rho - 1 = (R^(1\\/n) - 1) \\/ phi_2$. The depth used is the published one, at "
            "120 % of the bulk hardness; for plant components a depth of 0.25 to 1 mm is "
            "quoted at 10 % above the bulk hardness [@hughes2019], and an internal analysis "
            "of 7 mm pre-carburised specimens takes 250 µm on that measure, about "
            f"{100 * internal:.0f} % of the section [@chevalier2018]. With that share the same "
            f"rates imply $rho$ "
            f"between {sig(min(deeper), 3)} and {sig(max(deeper), 3)}. The bounds of "
            "@sec:results hold for any choice; the implied ratio depends on it.",
            "*Ageing.* The reference rates are from specimens as received, not from "
            "specimens given the same thermal history without the gas. The authors of the "
            "tests cite a study that found no change in creep properties from that "
            "history alone [@eatonmckay2022], and an internal report finds no significant "
            "effect of that ageing on the bulk creep properties, in two tests "
            "[@chevalier2018]. No such control is among the published tests read here.",
            "*The minimum creep rate.* It is the steady state of an intact layer only. The "
            "layer may crack before the minimum is reached, and a cracked layer does not "
            "carry its share. An internal report sets aside the minimum rates of its "
            "carburised solid bars for this reason: they were reached well beyond 1 % creep "
            "strain, by when the layer is expected to be extensively cracked. It relies on "
            "one hollow specimen instead, which gives the lower strength ratio of "
            f"{sig(earlier, 3)} [@chevalier2018]. The reading from solid bars made here is "
            "open to the same objection.",
            "*Hardness.* The layer's peak hardness "
            f"({sig(thick[0]['hardness_ratio'], 2)} times the bulk) and proof stress "
            f"({sig(study['proof_stress_ratio'], 2)} times) are of the size of the implied "
            "$rho$, but creep strength in proportion to hardness is an assumption without "
            "support. One public case where strength in tension does not carry over to "
            "creep: Type 316H pre-compressed to 8 % has a proof stress at 550 °C of about "
            "257 MPa against 170 MPa as received, while its creep curve at 300 MPa shows a "
            "secondary rate lower by a factor of about two [@mehmanparast2013], which for an "
            "exponent near 10 is less than 10 % in creep strength (the rate ratio was read "
            "from their Fig. 1(b) for this paper; the as-received specimen had itself "
            "strained about 4 % on loading). That is hardening by cold work and not by "
            "carbon: it shows only that the step from hardness to creep strength needs its "
            "own evidence.",
        ),
    ]
