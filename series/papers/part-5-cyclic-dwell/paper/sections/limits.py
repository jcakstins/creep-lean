"""Section 6: the limits of the model and of the evidence."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    sig,
)

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    overtakes = f.results["hardening"]["surface_overtakes_at"]
    lowest, highest = (
        f.percent(choose(row["hardening"] for row in overtakes.values())) for choose in (min, max)
    )
    softest, stiffest = f.results["stiffness"]["rows"][1], f.results["stiffness"]["rows"][-1]
    assert softest["ratio"] < f.stiffness_ratio < stiffest["ratio"]
    return [
        "## Limits {#sec:limits}",
        bullets(
            "**Untested.** No data from cyclic tests with dwells on carburised specimens "
            "were available. An internal report records that such tests exist "
            "[@chevalier2018]. Every number here is a prediction of the model.",
            "**Perfect plasticity and one yield stress.** The cycle results take each slice "
            "as elastic and perfectly plastic, with the proof stress measured on first "
            "loading. The bulk hardens under cycling. A higher yield stress of the bulk in the "
            "steady cycle moves the strain ranges of Section 5 upwards. Yield that starts below "
            "the proof stress, as in the hardening law of @eq:hardening, moves them downwards: the "
            "surface then has the creep strain of the bulk at a strain range of "
            f"{lowest} to {highest} %, for the two dwell lengths of the figures.",
            "**The moduli.** The ratio of the moduli is that of the author's thesis "
            f"[@cakstins2020], {sig(f.stiffness_ratio, 3)}. The thesis gives a range for the "
            f"modulus of the layer, and the ratio is then between {sig(softest['ratio'], 3)} "
            f"and {sig(stiffest['ratio'], 3)}. @tbl:stiffness shows what this does to the "
            "strain ranges. The modulus of the bulk that turns strains into per cent is that of "
            "the cast of [@eatonmckay2022], which is a little lower than that of the thesis.",
            "**Creep strain, not damage.** The comparisons are of creep strain per cycle. "
            "The ductility advised for the layer is the lower-bound ductility of the bulk "
            "divided by 3.5 [@chevalier2018], so a slice that is behind in creep strain by "
            "less than that "
            "factor is still ahead in damage. The comparison of strains is the test of an "
            "approach that takes the creep strain of the homogeneous section with the "
            "ductility of the layer.",
            "**Strain control for the cycle.** "
            f"Propositions {n.number('steady')} and {n.number('steady-cycle')} and "
            f"{n.name('regions')} are for "
            "$Z = 1$, except for the last two sentences of "
            f"{n.name('steady')}. With follow-up the slices are coupled. That their starts "
            "settle, and how much they creep per cycle, was only computed. Load-controlled "
            "dwells are not treated.",
            "**Secondary creep, one exponent.** Creep is Norton's law with one exponent for "
            "layer and bulk. Primary creep would speed the first relaxation.",
            "**Uniaxial, tensile dwell.** The slices carry one stress component, the strain "
            "is cycled between fixed limits, and the dwell is at the top. With follow-up the "
            "strain grows in the dwell, and the unloading is assumed to take that growth back. "
            "Bending, a multiaxial stress state, a dwell in compression, thermal stress, the "
            "residual stress that carburisation leaves, the oxide and cracks are left out.",
            "**The grading.** The modulus and the creep strength of a slice are assumed to rise "
            "linearly with its yield stress, from those of the bulk to the values at the surface. "
            "There the modulus has the ratio of the thesis, and the creep strength gives the "
            "measured factor on the creep rate. "
            "The proved results do not use this. The two figures, @tbl:followup, the computed "
            "creep strains of the slices inside the layer, and the sentence in Section 5 on "
            "its softest slices do.",
        ),
    ]
