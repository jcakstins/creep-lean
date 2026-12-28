"""Section 6: limitations of the model and of the evidence."""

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
        "## Limitations {#sec:limits}",
        bullets(
            "**Absence of test data.** No data from cyclic tests with dwells on carburised "
            "specimens were available. An internal report records that such tests exist "
            "[@chevalier2018]. Every number given here is a prediction of the model.",
            "**Perfect plasticity and yield stress.** In the results for the cycle each slice "
            "is elastic-perfectly plastic, with the proof stress measured on first loading. The "
            "bulk hardens under cycling. A higher yield stress of the bulk in the steady cycle "
            "increases the strain ranges of @eq:ranges. With the hardening law of "
            "@eq:hardening, in which yield starts below the proof stress, they are lower: the "
            "creep strain at the surface then equals that of the bulk at a strain range of "
            f"{lowest} to {highest} %, for the two dwell lengths of the figures.",
            "**Elastic moduli.** The ratio of the moduli is that of "
            f"[@cakstins2020], {sig(f.stiffness_ratio, 3)}. The same source gives a range for the "
            f"modulus of the layer, for which the ratio is between {sig(softest['ratio'], 3)} "
            f"and {sig(stiffest['ratio'], 3)}. @tbl:stiffness gives the effect on the "
            "strain ranges. The modulus of the bulk that converts strains into per cent is that "
            "of the cast of [@eatonmckay2022], which is slightly lower than that of "
            "[@cakstins2020].",
            "**Creep strain and creep damage.** The comparisons are of creep strain per cycle and "
            "not of damage. "
            "The ductility advised for the layer is the lower-bound ductility of the bulk "
            "divided by 3.5 [@chevalier2018], so that a slice whose creep strain is lower than "
            "that of the bulk by less than this factor still has the higher damage. The "
            "comparison of strains is the test of an approach that combines the creep strain of "
            "the homogeneous section with the ductility of the layer.",
            "**Strain control in the cycle.** "
            f"Propositions {n.number('steady')} and {n.number('steady-cycle')} and "
            f"{n.name('regions')} are for "
            "$Z = 1$, except for the last two sentences of "
            f"{n.name('steady')}. With follow-up the slices are coupled. The convergence of their "
            "start-of-dwell stresses and their creep strain per cycle were only computed, and the "
            "limiting strain ranges of @eq:ranges do not apply. "
            "Load-controlled dwells are not treated.",
            "**Secondary creep with a common exponent.** Creep is represented by Norton's law "
            "with one exponent for layer and bulk. Primary creep would accelerate the initial "
            "relaxation.",
            "**Uniaxial stress and tensile dwell.** The slices carry one stress component, the "
            "strain is cycled between fixed limits, and the dwell is at the maximum strain. With "
            "follow-up the strain increases in the dwell, and the unloading is assumed to reverse "
            "this increase. Bending, a multiaxial stress state, a dwell in compression, thermal "
            "stress, the residual stress due to carburisation, the oxide and cracks are not "
            "included.",
            "**Fully formed layer.** The properties of the slices do not change with time. The "
            "growth of the layer during service is not modelled.",
            "**Grading of the properties.** The modulus and the creep strength of a slice are "
            "assumed to increase linearly with its yield stress, from those of the bulk to the "
            "values at the surface. There the modulus has the ratio of [@cakstins2020], and the "
            "creep strength gives the measured factor on the creep rate. The proved results do "
            "not depend on this assumption. @fig:cycle, @fig:regions, @tbl:followup, the numbers "
            "for the slices inside the layer, and the statements of @sec:layer on which slices "
            "have more creep strain than the bulk do.",
        ),
    ]
