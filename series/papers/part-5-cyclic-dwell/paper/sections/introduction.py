"""Section 1: the question, what is claimed and what is already known."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    steps,
    text,
)

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Introduction {#sec:introduction}",
        text(
            "Parts II to IV of this series treated a carburised layer under a constant load",
            "[@cakstins2026b; @cakstins2026c; @cakstins2026d]. The concern in assessment is",
            "creep-fatigue: the plant cycles, and creep damage accumulates in the dwell of",
            "each cycle [@hughes2019]. The layer is harder than the bulk and creeps more",
            "slowly. On loading it reaches a higher stress, which raises its creep rate, and",
            "its creep law lowers it. This part asks which wins, in one dwell and over many",
            "cycles, and what elastic follow-up does to the answer.",
        ),
        text("**What is claimed.** Three results, none found stated in the sources read."),
        steps(
            "*Follow-up acts on the section, not on the layer.* The creep strain of a slice "
            "in a dwell is the follow-up strain of the whole section plus the slice's own "
            f"elastic stress drop ({n.name('identity')}). A slice can exceed the mean creep "
            "strain of the section, weighted by area and modulus, by at most its start-of-dwell "
            "elastic strain. This holds for any follow-up factor while every slice is in "
            f"tension and none creeps backwards ({n.name('excess')}). If slices also yield in the "
            "dwell, both hold for the creep strain and the plastic strain of the dwell together. "
            "Each slice relaxes "
            f"with a follow-up factor of its own ({n.name('slice-rate')}).",
            "*A complete criterion for one strain-controlled dwell.* Let slice and bulk follow "
            "Norton's law with one exponent $n > 1$ and start in tension. The slice has at "
            "least the creep strain of the bulk for every dwell length exactly when it starts "
            "with at least the creep rate and at least the elastic strain of the bulk, and at "
            "most that of the bulk for every dwell length exactly when it starts with at most "
            f"both ({n.name('complete')}). For a slice that is $m$ times as stiff and creeps "
            "$k$ times more slowly, the limits are the higher and the lower of $m$ and $k^(1 "
            f"\\/ n)$ times the stress of the bulk. Propositions {n.number('more')} and "
            f"{n.number('less')} give sufficient conditions for other creep laws as well. If $m "
            "< k^(1 \\/ n)$, the creep rate of a slice that starts below $k^(1 \\/ n)$ times "
            "the stress of the bulk overtakes the bulk's at a time given in closed form "
            f"({n.name('crossover')}).",
            "*A hard slice starts its dwells lower from cycle to cycle.* Under strain control, a "
            "slice whose yield stress exceeds half its elastic stress range is not returned to "
            "yield by the cycle. Creep moves its cycle down until its dwells start at the range "
            "less its "
            f"yield stress, or at zero if that is negative ({n.name('steady')}). "
            "With the criterion this gives the strain "
            "ranges and hardnesses at which the layer is ahead of the bulk or behind it "
            f"({n.name('regions')}, @fig:regions).",
        ),
        text(
            "For the proof stresses of one published cast [@eatonmckay2022], and the ratio of the",
            "moduli of layer and bulk in the author's thesis [@cakstins2020], the third result",
            "gives the surface of the layer, once the cycle has settled, no more creep strain per",
            "cycle than the bulk up to a strain range of",
            f"{f.percent(f.surface['surface_behind_up_to'])} %, and at least as much",
            f"from {f.percent(f.surface['surface_ahead_from'])} % on. These numbers are computed",
            "from the model and have not been compared with a test.",
        ),
        text("**What is already known.**"),
        bullets(
            "*The start-of-dwell stress of one material.* The simple estimates of R5 take "
            "the start-of-dwell stress as the elastic stress range less the yield stress "
            "inside shakedown, and as the yield stress outside it, and treat the dwells of "
            "an elastic cycle as one continued relaxation, according to public tutorial "
            f"notes [@bradfordnotes]. Propositions {n.number('return-map')}, {n.number('once')} "
            f"and {n.number('steady')} derive these rules. Applying them slice by slice to a "
            "hardened layer was not found.",
            "*Mismatch on loading against mismatch in creep.* An internal report of 2014 "
            "models a bar with a graded layer in one dwell under load and under "
            "displacement control. It concludes that the layer accumulates more creep "
            "strain than the bulk when the stress mismatch on loading exceeds the mismatch "
            "that creep would leave, and less otherwise, and it finds the largest creep "
            "strain below the surface in its example [@chevalier2014b]. "
            f"{n.name('complete')} is the exact form of that conclusion for strain control and "
            "Norton's law, and it shows that a mismatch in modulus counts as well. "
            "The same report assumes that significant cycling removes the layer's residual "
            "stress, and lists the modelling of that assumption as work to be done.",
            "*A range of applicability.* An internal report of 2018 treats the layer in "
            "isolation under strain control, with a start-of-dwell stress of half the "
            "stabilised cyclic stress range. The creep strain of the layer overtakes that "
            "of homogeneous material at a crossover time, and the homogeneous treatment is "
            "judged applicable below a total strain range of about 0.3 % for a dwell of "
            "10 000 h, with large uncertainty [@chevalier2018].",
            "*The expected trend.* The layer carries a higher stress, the strain range of "
            "the structure is expected to fall, and the homogeneous treatment is expected "
            "to be conservative at low strain ranges and not at high ones; the criterion "
            "that separates the two is described as current work [@hughes2019].",
            "*Tests.* Creep-fatigue tests with load-controlled dwells on carburised "
            "specimens are reported to have tolerated more creep strain than the simplified "
            "approach predicts [@r5r6news56]. No data from strain-controlled dwell tests on "
            "carburised specimens were found.",
            "*Related models.* Two bars of one material with perfect plasticity and a creep "
            "dwell are solved in closed form in [@skamniotis2022]. The redistribution "
            "strain of a structure is of the order of an elastic strain "
            "[@webster1994, Section 3.4.2].",
        ),
        text(
            "New here means not found in the sources that could be read for this work. R5",
            "and R6 themselves and a methodology report of 2016 that [@chevalier2018] cites",
            "were not available, so any of these results may already be known.",
        ),
    ]
