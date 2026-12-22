"""Section 9: the limits of the model and of the evidence."""

from __future__ import annotations

from paperkit import Context, bullets, sig

from facts import facts


def section(paper: Context) -> list:
    f = facts(paper)
    first, second = f.tests["spacings"]
    return [
        "## Limits {#sec:limits}",
        bullets(
            "**No growth data for carburised steel.** The constants of the growth law are for a "
            "wide range of metals. No crack growth test on carburised Type 316H was found, and "
            "whether growth is inversely proportional to ductility at a carburised grain boundary "
            "is not known.",
            "**Uniaxial ductility.** The law is used with the uniaxial ductility. For plane strain "
            "the same family of models divides the ductility by about 30 [@zhou2020]. That would "
            "raise every growth rate as much and spoil the agreement in size and scatter. The "
            "finite elements are for plane strain, so the two parts are not consistent.",
            "**Very small cracks.** The cracks are between a fraction of a grain and a few grains "
            "deep. $C^*$ assumes a crack that is long against the grain and against the zone of "
            "failure at its tip.",
            "**Crack count.** The spacing comes from an average count, and it is not said whether "
            f"one edge or both were counted. Hence {sig(first, 2)} and {sig(second, 2)} mm. Real "
            "cracks are neither equal nor evenly spaced, and in a round bar they are not two-"
            "dimensional. A section can miss the deepest one.",
            "**Neighbours and layer together.** Both were computed, but not in one model. The "
            f"rise of $C^*$ near the edge of the layer, up to {sig(f.layered(0.95), 2)} times, is "
            "not in the predictions for the tests.",
            "**A sharp layer.** Carburisation is graded. The model has one step in strength and "
            "ductility.",
            "**The start of the cracks.** Every crack is given a depth of "
            f"{f.results['first_depth']:g} mm at time zero. The time to form it is left out, and "
            "with it the reason why most cracks stay small.",
            "**The dwell.** The bound is for a stress that relaxes by @eq:relax at the place of "
            "the crack. Redistribution between layer and bulk within a dwell, as in Part V, is not "
            "in it. Nor is the extra follow-up that the crack itself causes, or the plasticity "
            "that would shorten the transient.",
            "**No test of the dwell results.** The tests are at constant load. The dwell bound is "
            "proved and has been checked against a solver, not against a cracked specimen in "
            "relaxation.",
            "**Sources.** R5, R6 and RCC-MR were not available. [@nikbin1986], [@riedel1980] and "
            "[@he1981] are cited from abstracts, bibliographic records and later papers.",
        ),
    ]
