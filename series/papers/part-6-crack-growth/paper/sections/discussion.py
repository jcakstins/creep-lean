"""Section 6: how far the tests support the model, what it means for an assessment, and limits."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, steps, text

import tables
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    t = f.tests
    low, high = t["against_deepest"]["crowded"]
    average = t["against_mean"]
    strength = f.results["fracture"]["strength_ratio"]
    return [
        "## Discussion {#sec:discussion}",
        "### How far the tests support the model {#sec:support}",
        text(
            "The straight line of the thicker layers is the strongest evidence. It comes from the",
            "measurements alone and does not depend on the constants of the growth law. The model",
            "explains it with two causes that were both observed in the test pieces, a brittle",
            "layer and many cracks. The cracks beyond the layer agree with the doubt about arrest",
            f"in [@chevalier2018] and with {n.name('arrest')}. The effect of neighbours agrees in",
            "trend with the computations for two cracks [@katinic2014]. By @eq:limits it grows",
            "with the creep exponent, because the driving length of a single crack does and",
            "that of close cracks hardly changes.",
        ),
        text("Three points count against the comparison."),
        text(
            "*The bulk ductility was chosen after the first comparison.* It was first taken as",
            f"{sig(100 * t['low_ductility'], 2)} %, read from a published curve for low creep",
            "rates [@bradford23]. The predicted depths were then many times too large, with a",
            "scatter no better than with no model (@tbl:explanations). The larger value is a",
            "measured ductility for the same steel and temperature. The agreement in size and",
            "scatter holds only if the bulk is about that ductile.",
        ),
        text(
            "*Thin layers are predicted worse than thick ones.* Their shallowest cracks are",
            f"over-predicted by up to {sig(low['most'], 2)} and {sig(high['most'], 2)} times for",
            "the two spacings.",
        ),
        text(
            "*The mean crack is not predicted.* The mean depths are over-predicted by",
            f"{sig(average[0]['mean'], 2)} to {sig(average[1]['mean'], 2)} times. Most cracks",
            "start late or fall behind, and the model has neither.",
        ),
        "### Meaning for assessment {#sec:assessment}",
        text("The results suggest seven points for an assessment of creep crack growth."),
        steps(
            "*Screen a dwell without a creep law.* @eq:total needs the start stress, the modulus, "
            "the follow-up factor, the dwell length and the creep exponent. For a given "
            "start stress and growth law, a crack that is acceptable with it is acceptable for "
            "every creep law and hardening rule.",
            "*Do not take the fastest-creeping cast as the worst case.* The worst cast for growth "
            f"in a dwell is the one that relaxes the stress to one ratio ({n.name('worst')}).",
            "*Check the driving length of a shallow crack.* The elastic $K$ with the remote stress "
            "gave a $C^*$ too low by a factor of "
            f"{sig(f.single(f.results['exponent']) / f.cracks['reference_factor'], 2)} "
            f"at $n = {f.results['exponent']:g}$ in plane strain.",
            "*Count the cracks in a test piece.* Growth data from test pieces with many cracks "
            "should be corrected for spacing before they are used for one crack.",
            "*In a layer, use the stress of the layer with the creep law of the layer,* or bulk "
            f"values for both. Do not mix them ({n.name('powers')}).",
            "*Assume a slower crack beyond a step in ductility, not a stopped one* "
            f"({n.name('arrest')}).",
            "*Treat the start of the crack as the end of the layer's life.* Once there is a crack, "
            f"the ductility left in the layer gives little more life ({n.name('used')}).",
        ),
        "### Fracture {#sec:fracture}",
        text(
            "A cracked component can also fail by fracture. A fracture assessment weighs $K$",
            "against toughness and the load against the limit load of the cracked section, the",
            "load ratio $L_r$. A hard layer raises the limit load. Take the wall as a strip of",
            "thickness $T_w$ with a layer of $M_y$ times the bulk yield stress. The limit load is",
            "then at most $1 + (M_y - 1) t_L \\/ T_w$ times that of bulk material, so bulk values",
            "give a load ratio that is too high, on the safe side, by at most",
        ),
        tb.equation('(L_r^"bulk") / L_r - 1 <= (M_y - 1) t_L / T_w', label="eq:lr"),
        text(
            "With the published proof stresses of layer and bulk [@eatonmckay2022],",
            f"$M_y = {sig(strength, 2)}$, the error is large only for thin walls (@tbl:walls).",
            "This is a hand estimate and is not in Lean. The toughness of the carburised layer,",
            "and the effect of the change in yield stress on the crack tip, are open. The",
            "second matters most for a crack whose tip is near the edge of the layer.",
        ),
        tables.walls(f),
        "### Limits {#sec:limits}",
        bullets(
            "**Growth constants.** They are for a wide range of metals and for plane stress. "
            "Whether growth is inversely proportional to ductility at a carburised grain boundary "
            "is not known. The constant for plane strain is 30 to 50 times higher [@zhou2020; "
            "@webster1994]. It would raise every growth rate as much and spoil the agreement in "
            "size and scatter. The finite elements are for plane strain, so the two parts are not "
            "consistent.",
            "**Very small cracks.** The cracks are between a fraction of a grain and a few grains "
            "deep. $C^*$ assumes a crack that is long against the grain and against the zone of "
            "failure at its tip.",
            "**Crack spacing.** It comes from an average count. Real cracks are neither equal nor "
            "evenly spaced, and in a round bar they are not two-dimensional. A section can miss "
            "the deepest one.",
            "**Neighbours and layer together.** Both were computed, but not in one model. The "
            f"rise of $C^*$ near the edge of the layer, up to {sig(f.layered(0.95), 2)} times, is "
            "not in the predictions for the tests.",
            "**A sharp layer.** Carburisation is graded. The model has one step in strength and "
            "ductility.",
            "**The start of the cracks.** Every crack is given a depth of "
            f"{f.results['first_depth']:g} mm at time zero. The time to form it is left out, and "
            "with it the reason why most cracks stay small.",
            "**Air and gas.** The tests were in air. In pressurised carbon dioxide the tip of a "
            "crack takes up carbon as it grows [@zimina2025]. The ductility ahead of it may then "
            "be lower than that of the bulk.",
            "**The dwell.** The bound is for a stress that relaxes by @eq:relax at the place of "
            "the crack. Stress also moves between layer and bulk within a dwell [@cakstins2026e], "
            "the crack itself adds follow-up, and plasticity shortens the transient. None of these "
            "is included. The bound was checked against a solver and not against a cracked "
            "specimen in relaxation.",
            "**Literature.** The texts of R5, R6 and RCC-MR were not available, so some of these "
            "results may already be known there. The literature on interacting cracks was not "
            "reviewed in full. [@nikbin1986], [@he1981], [@riedel1980], [@kapadia2015], "
            "[@katinic2014], [@biglari2015] and [@zimina2025] are cited from their abstracts and "
            "from later papers.",
        ),
    ]
