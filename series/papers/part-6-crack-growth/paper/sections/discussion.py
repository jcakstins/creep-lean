"""Section 6: agreement with the tests, implications for assessment and limitations."""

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
            "increases and that of closely spaced cracks is nearly unchanged.",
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
            "The depths of the shallowest cracks in thin layers are overpredicted by factors of up",
            f"to {sig(low['most'], 2)} and {sig(high['most'], 2)} for the two spacings.",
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
            "*Screening of a dwell without a creep law.* @eq:total requires the initial stress, "
            "the modulus, the follow-up factor, the dwell duration, the creep exponent and the "
            "two driving lengths. For a dwell that starts from an elastic state and in which a "
            "tensile stress relaxes with a constant follow-up factor, a crack that is acceptable "
            "with this bound is acceptable for any creep rate in the dwell. The driving lengths "
            "are those of a single depth, so that the growth within the dwell has to be small "
            "relative to the depth.",
            "*Most severe creep rate.* The cast with the highest creep rate should not be taken "
            "as the most severe case without further analysis. For Norton creep with a given "
            "exponent, the most severe creep coefficient for growth in a dwell is the one that "
            f"relaxes the stress to a specific ratio ({n.name('worst')}).",
            "*Lower-bound ductility.* With a lower bound for the ductility the calculated depth "
            "is an upper bound, irrespective of the variables on which the ductility depends "
            f"({n.name('ductility')}). The growth load to a given depth is proportional to the "
            "assumed value.",
            "*Driving length of a shallow crack.* The driving length should be verified. The "
            "elastic $K$ with the remote stress gave a $C^*$ that was too low by a factor of "
            f"{sig(f.single(f.results['exponent']) / f.cracks['reference_factor'], 2)} at $n = "
            f"{f.results['exponent']:g}$ in plane strain.",
            "*Number of cracks in a specimen.* Growth data from specimens with many cracks should "
            "be corrected for the crack spacing before they are applied to a single crack.",
            "*Consistent stress and creep law in a layer.* The stress of the layer should be used "
            "with the creep law of the layer. Bulk values for both give a $C^*$ that is too low by "
            "the factor $M$ or more, which is not conservative, and the two should not be mixed "
            f"({n.name('powers')}).",
            "*Step in ductility.* Beyond a step to a higher ductility slower growth should be "
            f"assumed, and not arrest ({n.name('arrest')}).",
            "*Life of the layer.* Crack initiation should be treated as the end of the life of "
            "the layer. Once a crack is present, the remaining ductility of the layer provides "
            f"little additional life, for conditions like those of the tests ({n.name('used')}).",
            "*Comparison of the wall thickness with $T^*$.* This comparison should be made first, "
            "for the longest crack that may be present. In a thinner wall that is restrained "
            "against rotation only collapse has to be assessed for cracks up to 0.8 of the wall "
            f"thickness, and the toughness is not required ({n.name('wall')}).",
            "*Fracture assessment with bulk properties.* The crack should be taken to be at least "
            "as deep as the layer, and $K$ should be evaluated with the depth $a_e$ of @eq:extra "
            f"and the geometry factor of the actual depth ({n.name('bulk')}). This is shown for "
            "cracks that are shallow relative to the wall. For deep cracks the condition on the "
            "weight function can be violated, and at smaller depths where the wall can rotate, as "
            "at a long axial crack in a tube (@sec:strong). The toughness of the layer is not "
            f"required if the bulk can arrest a crack as deep as the layer ({n.name('run')}).",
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
            "a single model. The increase of $C^*$ near the interface, by a factor of up to "
            f"{sig(f.layered(0.95), 2)}, is not included in the predictions for the tests.",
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
            "location of the crack. Stress is also redistributed between layer and bulk within a "
            "dwell [@cakstins2026e], the crack itself adds follow-up, and plasticity shortens the "
            "transient. None of these effects is included. The bound was compared with a solver "
            "and not with a cracked specimen in relaxation.",
            "**Fracture.** The toughness values are for other casts, and for crept steel they "
            "were measured at room temperature. The value for creep damage at the tip is based on "
            "two tests. All values are for the start of tearing, so that stable tearing is not "
            "included. The factors for long cracks are for a thin tube of uniform thickness with "
            "a single crack. The effect of plasticity on the additional stress of the layer "
            "enters only through $V$. The modulus of the layer may be about 30 % higher than that "
            "of the bulk [@chevalier2018]. This raises its stress in the same way as a higher "
            "strength and can be included in $M$. A deep crack can violate the condition of "
            f"{n.name('extra')}, and at smaller depths where the wall can rotate.",
            "**Literature.** The texts of R5, R6 and RCC-MR were not available, so that some of "
            "these results may already be known there. The literature on interacting cracks was "
            "not reviewed in full. [@nikbin1986], [@he1981], [@riedel1980], [@kapadia2015], "
            "[@katinic2014], [@biglari2015], [@zimina2025] and [@mills1986] are cited from their "
            "abstracts and from later papers.",
        ),
    ]
