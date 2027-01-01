"""Section 6: agreement with the tests, implications for assessment and limitations."""

from __future__ import annotations

from paperkit import Context, bullets, sig, steps, text

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    dwell = f"{n.name('any-law')} and {n.name('transient')}"
    f = facts(paper)
    t = f.tests
    low, high = t["against_deepest"]["crowded"]
    average = t["against_mean"]
    return [
        "## Discussion {#sec:discussion}",
        "### Agreement with the tests {#sec:support}",
        text(
            "The linear increase of the depth in the thicker layers is the strongest evidence. It",
            "follows from the measurements and the exponent $q$, with steady creep in each test.",
            "The exclusion of a growth function that does not decrease with depth, for cracks with",
            f"a far smaller initial depth, follows from {n.name('shape')}, which holds for any",
            "constants of the growth law and with steps. The model explains the linear increase by",
            "two causes that were both observed in the specimens, a brittle layer and many cracks.",
            "The cracks that extend beyond the layer are consistent with the doubt about arrest in",
            f"[@chevalier2018] and with {n.name('arrest')}. The effect of neighbouring cracks",
            "agrees in trend with the computations for two cracks [@katinic2014]. By @eq:limits it",
            "increases with the creep exponent, because the driving length of a single crack",
            "increases more strongly than that of closely spaced cracks.",
        ),
        text("Three observations weaken the comparison."),
        text(
            "*Ductility and growth coefficient.* The two cannot be separated, because the tests",
            "give only their ratio (@sec:implied). The magnitude of the predicted depths therefore",
            "depends on $D$, which is a value for many metallic materials. The prediction uses the",
            "measured ductility. This choice was made after the lower value of",
            f"{sig(100 * t['low_ductility'], 2)} % had been tried and had given depths many times",
            "too large (@tbl:explanations).",
        ),
        text(
            "*Thin layers.* The predictions are less accurate for thin layers than for thick ones.",
            "The largest overpredictions are for the shallowest cracks in thin layers, by",
            f"factors of {sig(low['most'], 2)} and {sig(high['most'], 2)} for the two spacings.",
        ),
        text(
            "*Mean crack depth.* The mean depth is not predicted. It is overpredicted by a factor",
            f"of {sig(average[0]['mean'], 2)} to {sig(average[1]['mean'], 2)}. Most cracks start",
            "late or lag behind, and neither effect is included in the model.",
        ),
        "### Implications for assessment {#sec:assessment}",
        text(
            "The results suggest ten points for an assessment of creep crack growth.",
        ),
        steps(
            f"""*Screening of a dwell without a creep law.* {paper.claim("dwell-bound", see=dwell)}
            Under these conditions @eq:total can replace the creep law in a screening. @eq:total
            requires the initial stress, the modulus, the follow-up factor, the dwell duration, the
            creep exponent, the two driving lengths and $q$, and the growth in mm also $D$ and the
            ductility. The driving lengths are those of a single depth, so that the growth within
            the dwell has to be small relative to the depth. A dwell with a primary load requires
            the creep law, because the primary stress continues to cause creep after the
            relaxation.""",
            f"""*Most severe creep rate.* The cast with the highest creep rate should not be taken
            as the most severe case without further analysis.
            {paper.claim("worst-creep", see=n.name("worst"))} With a primary load this rule does
            not apply. In a computed case of Norton creep, the growth load decreases as the creep
            rate increases if there is no primary load, and increases if there is one.""",
            f"""*Lower-bound ductility.* {paper.claim("lower-bound", see=n.name("ductility"))}""",
            f"""*Driving length of a shallow crack.* The driving length should be verified.
            {paper.claim("elastic-length")}""",
            f"""*Number of cracks in a specimen.* Growth data from specimens with many cracks should
            be corrected for the crack spacing before they are applied to a single crack.
            {paper.claim("spacing")}""",
            f"""*Consistent stress and creep law in a layer.* The stress of the layer should be used
            with the creep law of the layer, and the two should not be mixed with bulk values.
            {paper.claim("layer-properties", see=n.name("powers"))}""",
            f"""*Step in ductility.* Beyond a step to a higher ductility slower growth should be
            assumed, and not arrest. {paper.claim("arrest", see=n.name("arrest"))}""",
            f"""*Life of the layer.* For conditions like those of the tests, crack initiation
            should be treated as the end of the life of the layer.
            {paper.claim("layer-life", see=n.name("used"))}""",
            f"""*Comparison of the wall thickness with $T^*$.* This comparison should be made first,
            for the longest crack that may be present. {paper.claim("wall", see=n.name("wall"))}
            {paper.claim("wall-size")} Both a penetrated layer of higher strength (@sec:strong) and
            a tensile residual or thermal stress lower $T^*$.""",
            f"""*Fracture assessment with bulk properties.*
            {paper.claim("bulk-assessment", see=n.name("bulk"))} Deep cracks can violate the
            condition on the weight function, and so can shallower cracks where the wall can rotate,
            as at a long axial crack in a tube (@sec:strong).
            {paper.claim("layer-toughness", see=n.name("run"))}""",
        ),
        "### Limitations {#sec:limits}",
        bullets(
            "**Growth constants.** The constants are for a wide range of metallic materials and "
            "for plane stress. Whether growth is inversely proportional to ductility at a "
            "carburised grain boundary is not known. The constant for plane strain is 30 to 50 "
            "times higher [@zhou2020; @webster1994]. It would increase every growth rate by this "
            "factor and remove the agreement in magnitude and scatter. The finite element "
            "analyses are for plane strain, so that the two parts of the model are not "
            "consistent.",
            "**Crack size.** The cracks are between a fraction of a grain and a few grains deep. "
            "The use of $C^*$ assumes a crack that is long relative to the grain size and to the "
            "zone of failure at its tip.",
            "**Crack spacing.** The spacing is derived from an average count. The actual cracks "
            "are neither equal nor evenly spaced, and in a round bar they are not "
            "two-dimensional. A section can miss the deepest crack.",
            "**Combined effect of neighbouring cracks and layer.** Both were computed, but not in "
            "a single model. The increase of $C^*$ near the interface, by a factor of "
            f"{sig(f.layered(0.95), 2)} at 0.95 of the depth of the layer, is not included in the "
            "predictions for the tests.",
            "**Sharp layer.** Carburisation is graded. The numerical results for growth are for a "
            f"single step in strength and ductility, although {n.name('separation')} and "
            f"{n.name('extra')} hold for a graded layer, the former as long as the stresses at "
            "all depths keep their ratio.",
            "**Crack initiation.** Every crack is assigned a depth of "
            f"{f.results['first_depth']:g} mm at time zero. The time to initiation is omitted, "
            "and with it the reason why most cracks remain small.",
            "**Environment.** The tests were performed in air. In pressurised carbon dioxide the "
            "tip of a crack is carburised as it grows [@zimina2025]. The ductility ahead of it "
            "may then be lower than that of the bulk.",
            "**Relaxation dwell.** The bound is for a stress that relaxes by @eq:relax at the "
            "location of the crack, without a primary load. Stress is also redistributed "
            "between layer and bulk within a dwell [@cakstins2026e], the crack itself adds "
            "follow-up, and plasticity shortens the transient. None of these effects is "
            "included. The bound was compared with a solver and not with a cracked specimen in "
            "relaxation.",
            "**Fracture.** The toughness values are for other casts, and for crept steel they "
            "were measured at room temperature. The value for creep damage at the tip is based "
            "on two tests. All values are for the start of tearing, so that stable tearing is "
            "not included. The factors for long cracks are for a thin tube of uniform thickness "
            "with a single crack. The limit $T^*$ is for a homogeneous wall and the stress of "
            "the load alone. The effect of plasticity on the additional stress of the layer "
            "enters only through $V$. The modulus of the layer may be about 30 % higher than "
            "that of the bulk [@chevalier2018]. This raises its stress in the same way as a "
            "higher strength and can be included in $M$. A deep crack can violate the condition "
            f"of {n.name('extra')}, and so can a shallower one where the wall can rotate.",
            "**Literature.** The texts of R5, R6 and RCC-MR were not available, so that some of "
            "these results may already be known there. The literature on interacting cracks was "
            "not reviewed in full. [@nikbin1986], [@he1981], [@riedel1980], [@kapadia2015], "
            "[@katinic2014], [@biglari2015], [@zimina2025] and [@mills1986] are cited from their "
            "abstracts and from later papers.",
        ),
    ]
