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
            "and a lower creep rate than the bulk material, and the two are constrained to deform",
            "together. Hughes, Chevalier and Dean describe the consequences: stress is",
            "redistributed between the layer and the bulk, this redistribution affects the early",
            "creep of carburised specimens, and the creep strain accumulated in the layer may be",
            "smaller or larger than in a homogeneous component [@hughes2019].",
        ),
        text(
            "The steady state that the redistribution approaches is known in closed form for",
            "Norton creep with a single exponent. The present work concerns the preceding",
            "transient. The deviations of the creep strain, the stress and the creep damage of",
            "each material from their steady-state values during redistribution are bounded",
            "without a solution of the transient problem. The simplest applicable model is used,",
            "that of bars in parallel under a constant load, in which the bars represent either",
            "two materials or the slices of a graded layer.",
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
            "*Energy theorems and reference stress estimates.* Under a constant load the elastic",
            "energy of the difference between the stresses and the steady state does not increase",
            "with time. For a power law after elastic loading, the additional deflection due to",
            "redistribution in the limit of long time lies between two multiples of an elastic",
            "energy [@boylespence1983, Sections 8.1 to 8.3]. These theorems are compared with the",
            "present bounds in @sec:prior, where the cases in which they are tighter are",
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
            "The objective of the present work is to bound the creep strain, the stress and the",
            "creep damage of materials in parallel during stress redistribution under a constant",
            "load. The contributions are as follows.",
        ),
        steps(
            "*Bounds for each bar at every instant.* The creep strain of each bar deviates from "
            "the steady-state line by at most one elastic follow-up strain, which for any number "
            "of bars is the spread of the elastic over-strains at the start of the dwell. The "
            "deviations of the total strain and of every stress are bounded by the same spread. "
            "The bounds hold for any creep law in which the rate depends on stress alone and does "
            "not decrease with it, for any initial stresses (after elastic or plastic loading, or "
            "with a residual mismatch) and for any number of bars, provided that a steady state "
            "exists. They are expressed in the maximum norm, and the reciprocal of the area "
            "fraction of a slice does not appear in them: the constant is unchanged when a bar is "
            f"divided into thinner slices ({n.name('strain-bound')} and {n.name('many-bars')}; "
            "proved in Lean). The proof orders the stresses of the bars by a comparison argument "
            "and does not use the energy argument of the classical theorems.",
            "*Single-point relaxation equation as a bound.* In a structure of two bars, the "
            "relaxation equation with primary load, with the steady-state stress of the bar as "
            "the primary stress and the follow-up factor of item 3, bounds the stress and the "
            "creep strain of the bar that sheds load from above, although the adjacent bar also "
            "creeps. It also bounds the creep damage of this bar from above if the damage rate "
            "does not decrease with stress. For the bar that gains load the same equation is a "
            f"bound from below ({n.name('upper-bound')}; proved in Lean).",
            "*Follow-up factor and time constant of two bars.* Each bar relaxes with the "
            "follow-up factor of a bar adjacent to an elastic one, $1 + phi_2 E_2 \\/ (phi_1 "
            "E_1)$ for bar 2 and $1 + phi_1 E_1 \\/ (phi_2 E_2)$ for bar 1, although the adjacent "
            "bar creeps. For Norton creep with a single exponent under a tensile load, the time "
            "constant of the redistribution is obtained in closed form "
            f"({n.name('reduction')} and {n.name('norton')}; proved in Lean). Both results are "
            "elementary.",
        ),
        text(
            "The bounds are evaluated in @sec:tests for published creep tests on pre-carburised",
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
