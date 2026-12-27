"""Section 6: how far the tests support the model, what it means for an assessment, and limits."""

from __future__ import annotations

from paperkit import Context, bullets, sig, steps, text

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    t = f.tests
    low, high = t["against_deepest"]["crowded"]
    average = t["against_mean"]
    return [
        "## Discussion {#sec:discussion}",
        "### How far the tests support the model {#sec:support}",
        text(
            "The straight line of the thicker layers is the strongest evidence. It comes from the",
            "measurements and the exponent $q$, with steady creep in each test. That it excludes a",
            "growth function which does not fall with depth, for cracks that start far shallower,",
            "is",
            f"{n.name('shape')}, which holds for any constants of the",
            "growth law and with steps. The model explains it with two causes that were both",
            "observed in the test pieces, a brittle layer and many cracks. The cracks beyond the",
            "layer agree with the doubt about arrest",
            f"in [@chevalier2018] and with {n.name('arrest')}. The effect of neighbours agrees in",
            "trend with the computations for two cracks [@katinic2014]. By @eq:limits it grows",
            "with the creep exponent, because the driving length of a single crack does and",
            "that of close cracks hardly changes.",
        ),
        text("Three points count against the comparison."),
        text(
            "*The ductility and the growth coefficient cannot be told apart.* The tests give only",
            "their ratio (@sec:implied). The size of the predicted depths therefore rests on $D$,",
            "which is a value for many metals. The prediction uses the measured ductility. That",
            f"choice was made after the lower value of {sig(100 * t['low_ductility'], 2)} % had",
            "been tried and gave depths many times too large (@tbl:explanations).",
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
        text("The results suggest ten points for an assessment of creep crack growth."),
        steps(
            "*Screen a dwell without a creep law.* @eq:total needs the start stress, the modulus, "
            "the follow-up factor, the dwell length, the creep exponent and the two driving "
            "lengths. For a dwell that starts elastic and relaxes with a constant follow-up "
            "factor, a crack that is acceptable with it is acceptable whatever the creep rate does "
            "in the dwell. The driving lengths are those of one depth, so growth within the dwell "
            "has to be small against the depth.",
            "*Do not take the fastest-creeping cast as the worst case.* For Norton creep with a "
            "given exponent, the worst creep coefficient for growth in a dwell is the one that "
            f"relaxes the stress to one ratio ({n.name('worst')}).",
            "*Use a lower bound for the ductility.* The depth is then an upper bound, whatever the "
            f"ductility depends on ({n.name('ductility')}). The growth load to a given depth is in "
            "proportion to the value that is assumed.",
            "*Check the driving length of a shallow crack.* The elastic $K$ with the remote stress "
            "gave a $C^*$ too low by a factor of "
            f"{sig(f.single(f.results['exponent']) / f.cracks['reference_factor'], 2)} "
            f"at $n = {f.results['exponent']:g}$ in plane strain.",
            "*Count the cracks in a test piece.* Growth data from test pieces with many cracks "
            "should be corrected for spacing before they are used for one crack.",
            "*In a layer, use the stress of the layer with the creep law of the layer,* or bulk "
            "values for both, which give a $C^*$ that is low by the factor $M$ or more. Do not mix "
            f"them ({n.name('powers')}).",
            "*Assume a slower crack beyond a step in ductility, not a stopped one* "
            f"({n.name('arrest')}).",
            "*Treat the start of the crack as the end of the layer's life.* Once there is a crack, "
            "the ductility left in the layer gives little more life, for conditions like those of "
            f"the tests ({n.name('used')}).",
            "*Compare the wall with $T^*$ first,* for the longest crack that may be there. In a "
            "thinner wall that cannot rotate only collapse has to be assessed for cracks up to 0.8 "
            f"of the wall, and the toughness is not needed ({n.name('wall')}).",
            "*Assess fracture with bulk properties.* Take the crack at least as deep as the layer, "
            "and in $K$ use the depth $a_e$ of @eq:extra with the geometry factor of the true "
            f"depth ({n.name('bulk')}). This is shown for cracks that are shallow against "
            "the wall. For deep ones the condition on the weight can fail, and sooner where the "
            "wall can rotate, as at a long crack along a tube (@sec:strong). The toughness of the "
            "layer is not needed if the bulk can arrest a crack as deep as the layer "
            f"({n.name('run')}).",
        ),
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
            "**A sharp layer.** Carburisation is graded. The numbers for growth are for one step "
            f"in strength and ductility, although {n.name('separation')} and {n.name('extra')} "
            "hold for a graded layer, the first as long as the stresses at all depths keep their "
            "ratio.",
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
            "**Fracture.** The toughness values are for other casts, and for crept steel they "
            "are from room temperature. The one for creep damage at the tip rests on two tests. "
            "All are for the start of tearing, so stable tearing is not counted. The factors for "
            "long cracks are for a thin tube of even thickness with one crack. The effect of "
            "plasticity on the extra stress of the layer enters only through $V$. The modulus "
            "of the layer may be about 30 % higher than that of the bulk [@chevalier2018]. This "
            "raises its stress in the same way as strength does and can be put into $M$. A deep "
            f"crack can break the condition of {n.name('extra')}, and sooner where the wall can "
            "rotate.",
            "**Literature.** The texts of R5, R6 and RCC-MR were not available, so some of these "
            "results may already be known there. The literature on interacting cracks was not "
            "reviewed in full. [@nikbin1986], [@he1981], [@riedel1980], [@kapadia2015], "
            "[@katinic2014], [@biglari2015], [@zimina2025] and [@mills1986] are cited from "
            "their abstracts and "
            "from later papers.",
        ),
    ]
