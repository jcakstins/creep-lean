"""Section 1: background, literature, objectives and contributions."""

from __future__ import annotations

from paperkit import (
    Context,
    steps,
    text,
)

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Introduction {#sec:introduction}",
        "### Background",
        text(
            "Boiler components of the UK's advanced gas-cooled reactors (AGRs) are manufactured",
            "from Type 316H stainless steel and are carburised by the carbon dioxide coolant. The",
            "carburised layer has a higher elastic modulus and yield stress than the bulk, and a",
            "lower creep rate at equal stress [@cakstins2020; @eatonmckay2022]. The behaviour of",
            "such a layer under a constant load was analysed in [@cakstins2026b;",
            "@cakstins2026c; @cakstins2026d]. The concern in assessment is creep-fatigue: the",
            "operation of the plant is cyclic, and creep damage accumulates in the dwell of each",
            "cycle [@hughes2019].",
        ),
        text(
            "On loading, the layer reaches a higher stress than the bulk, which raises its creep",
            "rate, whereas its creep law lowers it. The partition of creep strain between layer",
            "and bulk depends on the balance of these two effects, which can change during a dwell",
            "and from cycle to cycle, and on elastic follow-up from the surrounding structure.",
        ),
        "### Previous work",
        text(
            "For a single material, the simple estimates of R5 take the start-of-dwell stress as",
            "the elastic stress range less the yield stress inside shakedown, and as the yield",
            "stress outside it, and treat the dwells of an elastic cycle as one continued",
            "relaxation, according to public tutorial notes [@bradfordnotes]. Propositions",
            f"{n.number('return-map')}, {n.number('once')} and {n.number('steady')} derive these",
            "rules. No application of them to the individual slices of a hardened layer was",
            "identified.",
        ),
        text(
            "An internal report of 2014 [@chevalier2014b] models a bar with a graded layer in one",
            "dwell under load control and under displacement control. It concludes that the layer",
            "accumulates more creep strain than the bulk when the stress mismatch on loading",
            "exceeds the mismatch that creep would leave, and less otherwise, and it finds the",
            f"largest creep strain below the surface in its example. {n.name('complete')} is the",
            "exact form of that conclusion for strain control and Norton's law, and it shows that",
            "a mismatch in modulus also has an effect. The same report assumes that significant",
            "cycling removes the residual stress of the layer, and lists the modelling of that",
            "assumption as work to be done.",
        ),
        text(
            "An internal report of 2018 [@chevalier2018] treats the layer in isolation under",
            "strain control, with a start-of-dwell stress of half the stabilised cyclic stress",
            "range. The creep strain of the layer overtakes that of homogeneous material at a",
            "crossover time, and the homogeneous treatment is judged applicable below a total",
            "strain range of about 0.3 % for a dwell of 10 000 h, with large uncertainty.",
        ),
        text(
            "The expected trend is described in [@hughes2019]. The layer carries a higher stress,",
            "the strain range of the structure is expected to decrease, and the homogeneous",
            "treatment is expected to be conservative at low strain ranges and not at high ones.",
            "The criterion that separates the two is described there as current work.",
        ),
        text(
            "Creep-fatigue tests with load-controlled dwells on carburised specimens are reported",
            "to have tolerated more creep strain than the simplified approach predicts",
            "[@r5r6news56]. No data from strain-controlled dwell tests on carburised specimens",
            "were identified. Among related models, two bars of one material with perfect",
            "plasticity and a creep dwell are solved in closed form in [@skamniotis2022]. The",
            "redistribution strain of a structure is of the order of an elastic strain",
            "[@webster1994, Section 3.4.2].",
        ),
        "### Objectives and contributions",
        text(
            "The objective of the present work is to determine the partition of creep strain",
            "between a carburised layer and the bulk in a single dwell and under repeated cycles,",
            "and the influence of elastic follow-up on it. The contributions are as follows:",
        ),
        steps(
            "*Elastic follow-up of a layered section.* The creep strain of a slice in a dwell is "
            "the sum of the follow-up strain of the whole section and the elastic stress drop of "
            f"the slice divided by its modulus ({n.name('identity')}). While every slice is in "
            "tension and none has a negative creep rate, the creep strain of a slice exceeds the "
            "mean creep strain of the section, weighted by area and modulus, by at most its "
            "elastic strain at the start of the dwell, for any follow-up factor "
            f"({n.name('excess')}). If slices also yield in the dwell, both results hold for the "
            "sum of the creep strain and the plastic strain of the dwell. Each slice relaxes with "
            f"an individual follow-up factor ({n.name('slice-rate')}).",
            "*Criterion for a strain-controlled dwell.* Let slice and bulk follow Norton's law "
            "with a common exponent $n > 1$ and start in tension. The creep strain of the slice is "
            "at least that of the bulk for every dwell length if and only if the slice starts with "
            "at least the creep rate and at least the elastic strain of the bulk, and at most "
            "that of the bulk for every dwell length if and only if it starts with at most both "
            f"({n.name('complete')}). For a slice with a modulus $m$ times that of the bulk and a "
            "creep rate lower by a factor of $k$ at equal stress, the limits are the higher and "
            "the lower of $m$ and $k^(1 \\/ n)$ times the stress of the bulk. Propositions "
            f"{n.number('more')} and {n.number('less')} give sufficient conditions for other "
            "creep laws as well. If $m < k^(1 \\/ n)$ and the slice starts below $k^(1 \\/ n)$ "
            "times the stress of the bulk, its creep rate overtakes that of the bulk at a time "
            f"given in closed form ({n.name('crossover')}).",
            "*Start-of-dwell stress under cyclic loading.* Under strain control, a slice with a "
            "yield stress above half its elastic stress range is not returned to its yield stress "
            "by the cycle. Creep shifts its cycle towards compression until its start-of-dwell "
            "stress is the elastic stress range less the yield stress, or zero if this difference "
            f"is negative ({n.name('steady')}). In combination with the criterion this gives the "
            "strain ranges and yield stresses for which the creep strain of the layer is higher or "
            f"lower than that of the bulk ({n.name('regions')}, @fig:regions).",
        ),
        text(
            "For the proof stresses of one published cast [@eatonmckay2022] and the ratio of the",
            "moduli of layer and bulk in [@cakstins2020], the third result gives a creep strain",
            "per steady cycle at the surface of the layer that is at most that of the bulk up to a",
            f"strain range of {f.percent(f.surface['surface_behind_up_to'])} %, and at least that",
            f"of the bulk from {f.percent(f.surface['surface_ahead_from'])} %. These numbers are",
            "computed from the model and have not been compared with a test.",
        ),
        text(
            "None of the three results was found in the sources that could be consulted. The R5",
            "and R6 procedures and a methodology report of 2016 cited in [@chevalier2018] were",
            "not available, so any of these results may already be known.",
        ),
        "### Formal verification",
        text(
            "The theorems are proved in Lean 4, a proof assistant [@demoura2021], with the library",
            "Mathlib [@mathlib2020]. The statement and its proof are written in a formal language,",
            "and every step is checked by a small, fixed program. A result described as *proved*",
            "therefore holds for the model exactly as it is stated. A result described as",
            "*computed* rests on computer algebra or on a numerical solver, which were tested but",
            "not proved. The verification concerns the model and not the material: the validity of",
            "the constitutive assumptions for the steel can only be established by experiment. The",
            "proofs were generated by an AI model, as described in @sec:ai.",
        ),
    ]
