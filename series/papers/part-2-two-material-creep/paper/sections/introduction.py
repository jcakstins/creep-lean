"""Section 1: the question, what is claimed, and what is already known."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    steps,
    text,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Introduction {#sec:intro}",
        text(
            "A carburised surface layer on Type 316H steel is stronger than the metal beneath",
            "it and creeps more slowly, and the two strain together. Hughes, Chevalier and",
            "Dean describe the consequence: stress moves between layer and bulk, this",
            "redistribution affects the early creep of carburised specimens, and the creep",
            "strain accumulated in the layer may be less or greater than in a homogeneous",
            "component [@hughes2019]. The steady state that the redistribution approaches is",
            "known in closed form for Norton creep with one exponent. This paper is about the time",
            "before it: how far the creep strain, the stress and the damage of each material can",
            "be from their steady-state values while the stresses are still moving, found without",
            "solving the transient. The model is the simplest one, bars in parallel under a",
            "constant load: two bars, or the slices of a graded layer.",
        ),
        text(
            "**What is claimed.** Each item names its kind of evidence. None was found in the",
            "sources read.",
        ),
        steps(
            f"*A bound for each bar at every instant.* The creep strain of each bar is "
            f"within one elastic follow-up strain of the steady-state line: for many bars, "
            f"the spread of the elastic over-strains at the start. The total strain and "
            f"every stress are bounded by the same spread. The bound holds for any creep "
            f"law in which the rate depends on stress alone and does not decrease with it, any "
            f"starting stress (elastic, plastic or with a residual mismatch) and any number of "
            f"bars, if they have a steady state. It is in the maximum norm, and no factor of one "
            f"over the share of a slice appears in it: the constant stays the same when a bar is "
            f"cut into thinner slices "
            f"({n.name('strain-bound')} and {n.name('many-bars')}; proved in Lean). The proof "
            f"orders the stresses bar by bar with a comparison argument. It is not the "
            f"energy argument of the classical theorems.",
            f"*A link to the single-point equation.* Take two bars. For the one that sheds load, "
            f"the relaxation equation with primary load, with the bar's own steady-state stress "
            f"as the primary stress and the follow-up factor of item 3, bounds its stress and "
            f"creep strain from above, although its partner creeps, and its damage too if the "
            f"damage rate does not fall with stress. For the bar that gains load the same equation "
            f"is a bound from below ({n.name('upper-bound')}; proved in Lean).",
            "*Two bars read as elastic follow-up.* Each bar relaxes with the follow-up factor of "
            "a bar beside an elastic partner, $1 + phi_2 E_2 \\/ (phi_1 E_1)$ for bar 2 and $1 + "
            "phi_1 E_1 \\/ (phi_2 E_2)$ for bar 1, although the partner creeps. For Norton "
            "creep with one exponent and under a load, the time constant of the redistribution "
            "has a closed form "
            f"({n.name('reduction')} and {n.name('norton')}; proved in Lean). Both are simple.",
        ),
        text("**What is already known.**"),
        bullets(
            "*The steady state.* For Norton creep with one exponent, two bars of different "
            "materials creep at one rate in the steady state and the more creep-resistant bar "
            "carries the higher stress [@hyde1996]; bars at different temperatures are the same "
            "problem [@boylespence1983, Section 3.2]. Hyde, Yehia and Sun also give the "
            "two-material beam and thick cylinder in closed form; the author's thesis applied the "
            "two-bar solution to the carburised layer and added graded bars and cylinders "
            "[@cakstins2020].",
            "*The transient as one equation.* The equations of a two-bar structure reduce "
            "to one relaxation equation [@boylespence1983, Section 7.1], and the follow-up "
            "factor of a member beside an elastic one is classical "
            "[@robinson1955; @boylenakamura1987].",
            "*Energy theorems.* Under a constant load the elastic energy of the difference "
            "between the stresses and the steady state never rises, and for a power law "
            "after elastic loading the extra deflection in the end lies between two multiples of "
            "an elastic energy [@boylespence1983, Sections 8.1 to 8.3]. @sec:prior compares "
            "these with the bounds here and says where they are tighter.",
            "*The size of the redistribution strain.* Reference stress estimates put the "
            "extra creep strain of redistribution at about an elastic strain for a beam and "
            "a thick cylinder [@webster1994, Section 3.4.2]. The bounds here are exact "
            "statements of that kind for each bar; the order of magnitude is not a finding.",
            "*The single-point equation.* The relaxation equation with primary load and a "
            "follow-up factor, and the total strain it gives, a steady creep strain plus "
            "$Z - 1$ times the elastic strain of the stress drop, are given for the "
            "reference stress of a structure under combined loading "
            "[@hughes2019, eqs (8) to (10)].",
            "*Layer properties.* Reading the creep rate of the layer from the secondary "
            "creep rate of carburised specimens, with the layer taken as uniform, is the "
            "published practice, and the uniform layer is described there as a "
            "simplification [@hughes2019]. An internal report takes that rate from a single "
            "hollow specimen, about 22 times slower than the bulk at one stress, and "
            "stresses how uncertain it is [@chevalier2018]; that is the value quoted in the "
            "author's thesis [@cakstins2020].",
        ),
        text(
            "*New* in this paper means not found in the sources read for it. R5 and R6",
            "themselves and the papers listed in @sec:limits were not read, so any of these",
            "results may already be known.",
        ),
    ]
