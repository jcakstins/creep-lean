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
    stiff = f.steel["stiffer_layer"]
    return [
        "## Limits {#sec:limits}",
        bullets(
            "**Untested.** No data from cyclic tests with dwells on carburised specimens "
            "were available. An internal report records that such tests exist "
            "[@chevalier2018]. Every number here is a prediction of the model.",
            "**Perfect plasticity and one yield stress.** The cycle results take each slice "
            "as elastic and perfectly plastic, with the proof stress measured on first "
            "loading. The bulk hardens under cycling, which raises its yield stress in the "
            "steady cycle and moves the strain ranges of Section 5 upwards. The one check "
            "with a hardening law kept the pattern and changed the values.",
            "**One modulus.** The strain ranges and creep strains of Section 5, the figures and "
            "@tbl:followup take the modulus of the bulk for the layer. A layer that is $m$ times "
            "as stiff moves them down. With its stresses divided by $m$ it is a layer with the "
            "modulus of the bulk, a yield stress $m$ times lower and a creep rate $k \\/ m^n$ "
            "times lower than the bulk's. "
            f"{n.name('regions')} applies to that layer if $m$ is at most $k^(1 \\/ n)$ and at "
            "most the ratio of the yield stresses. The author's thesis [@cakstins2020] gives "
            f"moduli whose ratio is {sig(stiff['ratio'], 3)}. "
            f"With it the {f.percent('surface_no_higher_than_bulk')} % and "
            f"{f.percent('surface_ahead_for_any_dwell')} % of Section 5 become "
            f"{100 * stiff['surface_no_higher_than_bulk']:.2f} % and "
            f"{100 * stiff['surface_ahead_for_any_dwell']:.2f} %.",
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
            "**The grading.** The creep strength of a slice is assumed to rise linearly with "
            "its yield stress, from that of the bulk to the value at the surface that gives the "
            "measured factor on the creep rate. "
            "The proved results do not use this. The two figures, @tbl:followup, the computed "
            "creep strains of the slices inside the layer, and the sentence in Section 5 on "
            "its softest slices do.",
        ),
    ]
