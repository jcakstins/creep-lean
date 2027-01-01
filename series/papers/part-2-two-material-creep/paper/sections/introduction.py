"""Section 1: background, literature, objectives and contributions."""

from __future__ import annotations

from paperkit import (
    Context,
    steps,
    text,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Introduction {#sec:intro}",
        "### Background",
        text(
            "Boiler components of the UK's advanced gas-cooled reactors (AGRs) are manufactured",
            "from Type 316H stainless steel and operate at temperatures of approximately 550 °C.",
            "Carbon diffuses from the carbon dioxide coolant into the steel, and a carburised",
            "layer forms at the exposed surface [@cakstins2020]. The layer has a higher strength",
            "and, at equal stress, a lower creep rate than the bulk material, and the two are",
            "constrained to deform together. Hughes, Chevalier and Dean describe the",
            "consequences: stress is",
            "redistributed between the layer and the bulk, this redistribution affects the early",
            "creep of carburised specimens, and the creep strain accumulated in the layer may be",
            "smaller or larger than in a homogeneous component [@hughes2019].",
        ),
        text(
            "The steady state that the redistribution approaches is known in closed form for",
            "Norton creep with a single exponent. The present work concerns the preceding",
            "transient. For creep rates that depend on stress alone and do not decrease with it,",
            "the deviations of the creep strain and the stress of each material from their",
            "steady-state values during redistribution are bounded without a solution of the",
            "transient problem. For two materials the creep damage is also bounded, by means of",
            "a single relaxation equation, if its rate has the same property. The simplest",
            "applicable model is used, that of bars in parallel under a constant load, in which",
            "the bars represent either two materials or the slices of a graded layer.",
        ),
        "### Previous work",
        text(
            "*Steady state.* For Norton creep with a single exponent, two bars of different",
            "materials creep at a common rate in the steady state, and the more creep-resistant",
            "bar carries the higher stress [@hyde1996]. Bars at different temperatures constitute",
            "the same problem [@boylespence1983, Section 3.2]. Hyde, Yehia and Sun also derived",
            "closed-form solutions for the two-material beam and the two-material thick cylinder.",
            "The two-bar solution was applied to a carburised layer, and extended to graded bars",
            "and cylinders, in [@cakstins2020].",
        ),
        text(
            "*Transient.* The equations of a two-bar structure reduce to a single relaxation",
            "equation [@boylespence1983, Section 7.1], and the follow-up factor of a member",
            "adjacent to an elastic one is a classical result [@robinson1955;",
            "@boylenakamura1987]. The relaxation equation with primary load and a follow-up",
            "factor $Z$ is given for the reference stress of a structure under combined loading",
            "in [@hughes2019, eqs (8) to (10)], together with the resulting total strain, which",
            "is a steady creep strain plus $Z - 1$ times the elastic strain of the stress drop.",
        ),
        text(
            "*Energy theorems and reference stress estimates.* Under a constant load, and for a",
            "creep rate that is monotone in stress, the elastic energy of the difference between",
            "the stresses and the steady state does not increase with time. For a power law",
            "after elastic loading, the work of the loads on the additional deflection due to",
            "redistribution lies, in the limit of long time, between two multiples of an elastic",
            "energy [@boylespence1983, Sections 8.1 to 8.3]. These theorems are compared with",
            "the present bounds in @sec:prior, where the cases in which they are tighter are",
            "identified. Reference stress estimates place the additional creep strain due to",
            "redistribution at approximately one elastic strain for a beam and a thick cylinder",
            "[@webster1994, Section 3.4.2]. The bounds derived here are exact statements of this",
            "kind for each bar, and no novelty is claimed for the order of magnitude.",
        ),
        text(
            "*Creep properties of the layer.* In published practice the creep rate of the layer",
            "is inferred from the secondary creep rate of carburised specimens with the layer",
            "taken as uniform, and the uniform layer is described as a simplification",
            "[@hughes2019]. An internal report derives this rate from a single hollow specimen,",
            "for which it is lower than that of the bulk by a factor of approximately 22 at one",
            "stress, and emphasises its uncertainty [@chevalier2018]. The same value is quoted in",
            "[@cakstins2020].",
        ),
        text(
            "No published form of the results listed below was identified. The R5 and R6",
            "procedures themselves and the papers listed in @sec:limits were not consulted, so",
            "that any of these results may already be known.",
        ),
        "### Objectives and contributions",
        text(
            "The objective of the present work is to bound the creep strain and the stress of",
            "materials in parallel, and for two materials also the creep damage, during stress",
            "redistribution under a constant load. The results listed below are proved in Lean.",
            "In the list, $phi_i$ is the area fraction and $E_i$ the Young's modulus of bar $i$.",
            "All symbols are given in @tbl:symbols. The contributions are as follows.",
        ),
        steps(
            f"""**Bounds for each bar at every instant.**
            {paper.claim("bars", see=f"{n.name('strain-bound')} and {n.name('many-bars')}")}
            {paper.claim("spread", see=n.name("many-bars"))} The initial stresses may result from
            elastic or plastic loading or from a residual mismatch. The proof orders the stresses
            of the bars by a comparison argument and does not use the energy argument of the
            classical theorems.""",
            f"""**Single-point relaxation equation as a bound for two bars.**
            {paper.claim("single-point", see=n.name("upper-bound"))}""",
            f"""**Follow-up factor and time constant of two bars.**
            {paper.claim("follow-up", see=n.name("reduction"))}
            {paper.claim("time-constant", see=n.name("norton"))} Both results are elementary.""",
        ),
        text(
            "The results are evaluated in @sec:tests for published creep tests on pre-carburised",
            "Type 316H steel at 550 °C.",
        ),
        "### Formal verification",
        text(
            "The theorems are proved in Lean 4, a proof assistant [@demoura2021], with the library",
            "Mathlib [@mathlib2020]. The statement and its proof are written in a formal language,",
            "and every step is checked by a small, fixed program. A result described as *proved*",
            "therefore holds for the model exactly as it is stated. A result described as",
            "*computed* rests on computer algebra, a numerical solver or published test data, each",
            "of which is subject to error. The verification concerns the model and not the",
            "material: the validity of the constitutive assumptions for the steel can only be",
            "established by experiment. The proofs were generated by an AI model, as described in",
            "@sec:ai.",
        ),
    ]
