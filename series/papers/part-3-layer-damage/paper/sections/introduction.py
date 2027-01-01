"""Section 1: background, literature, objectives and contributions."""

from __future__ import annotations

from paperkit import (
    Context,
    steps,
    text,
)

from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Introduction {#sec:introduction}",
        "### Background",
        text(
            "Type 316H stainless steel components of the UK's advanced gas-cooled reactors",
            "(AGRs) carburise in the carbon dioxide coolant. The carburised layer is harder than",
            "the bulk material, has a lower creep rate at equal stress and a lower creep",
            "ductility, and cracks initiate in it [@hughes2019]. The R5 procedure evaluates creep",
            "damage by ductility",
            "exhaustion [@ainsworth2006], so that an assessment requires the creep strain and the",
            "creep ductility at the surface. Both are obtained from tests on specimens that were",
            "carburised without load and loaded afterwards, referred to below as",
            "*pre-carburised*. In the simplest treatment they are assigned to a uniform layer.",
        ),
        text(
            "Hughes, Chevalier and Dean identify both steps as open: uniform properties over the",
            "carburised depth are \u201cknown to be a simplification\u201d, and there is",
            "\u201cconsiderable uncertainty\u201d in the transfer of properties from",
            "pre-conditioned laboratory specimens to components in service [@hughes2019].",
        ),
        "### Previous work",
        text(
            "The redistribution of stress between a layer and the bulk has been analysed for bars",
            "in parallel. Under constant load, and for creep rates that depend on stress alone",
            "and do not decrease with it, the creep strains of parallel slices with a common",
            "total strain agree to within an elastic strain [@cakstins2026b], as the standard",
            "estimate of the redistribution strain would suggest [@webster1994, Section 3.4.2].",
            "In the steady state a layer of higher creep strength carries a higher stress while",
            "it creeps at the rate of the section [@hyde1996]. Its strength therefore does not",
            "protect it: a thick section creeps at the rate of its bulk, while the ductility at",
            "its surface is lower [@chevalier2014].",
        ),
        text(
            "Creep cavitation is controlled by strain. Constrained cavity growth gives a constant",
            "strain to failure [@hales1994], and the number of cavities in austenitic steels is",
            "approximately proportional to the creep strain (Needham and co-workers, as quoted in",
            "[@hesandstrom2016]). The authors of the sectioned tests used in the present work",
            "reported that crack depth increases with creep strain [@eatonmckay2022], and an",
            "internal report on interrupted tests concludes that cracking of the layer is",
            "sensitive to creep strain and not to the plastic strain of loading",
            "[@chevalier2018]. The observation in @sec:cracking that crack depth depends on",
            "strain and only weakly on strain rate is consistent with these sources, and no",
            "novelty is claimed for it.",
        ),
        text(
            "The effective creep ductility of the layer, determined from interrupted tests",
            "inspected for cracks, is well below that of the bulk [@hughes2019]. The internal",
            "report on which that advice is based gives 0.75 % at 550 °C as a bounding value",
            "[@chevalier2018]. In the finite element analyses of [@cakstins2020] the radial and",
            "hoop stresses in the gauge length of a carburised uniaxial specimen reduce its",
            "ductility by less than 1.5 %. A model that couples carburisation to multiaxial creep",
            "damage and predicts multiple cracking was published by Biglari and Nikbin",
            "[@biglari2015]. It is the closest prior work known to the author and was not read",
            "for the present work.",
        ),
        "### Objectives and contributions",
        text(
            "The objective of the present work is to quantify both simplifications in the",
            "simplest model that contains a layer: a uniaxial specimen under constant load,",
            "divided into slices with a common strain. The two contributions are as follows.",
            "A result is described as *new* if it was not found in the sources that could be",
            "consulted. The R5 and R6 procedures and the sources listed in @sec:limits were not",
            "available, so that either result may already be known.",
        ),
        steps(
            "*Layer formed under load.* If the section is homogeneous when it is loaded and the "
            "layer forms afterwards, the creep strain of the layer does not exceed that of the "
            "section, and lags it by at most the elastic strain of the stress that the layer gains "
            f"({n.name('service')}, @sec:service). The comparison is with the same fully formed "
            "layer in an equal section under the same load, but carburised before loading. If that "
            "layer starts above its steady-state stress, it has the higher creep strain at equal "
            "strain of the two sections. The difference is at most the elastic strain of the "
            "excess of its initial stress over the mean stress, which is "
            f"{span(f.more)} % strain in the cases computed, for the layers of one cast at 200 to "
            "296 MPa. The bounds are proved in Lean for a "
            "layer and a bulk with one modulus and Norton creep with one exponent, and for a layer "
            "that is uniform through its depth and whose strength follows any history between that "
            "of the bulk and its final value. The magnitudes are computed from published tensile "
            "data. The influence of the higher modulus of carburised steel is given with the "
            "general theorem of [@cakstins2026h] and by numerical solutions.",
            "*Uniform-layer approximation.* For Norton creep with one exponent, a uniform layer "
            "with the area mean of the creep strength gives the correct steady-state creep "
            "rate. In the steady state it underestimates the stress at the surface of the four "
            f"published layers by a factor of {span(f.surface_stress_factors)} and, for a "
            "published ductility that decreases with stress, the damage rate at the surface by "
            f"a factor of {span(f.surface_factors)} ({n.name('stress-modified')}, "
            "@sec:uniform), if creep strength is proportional to hardness. This proportionality "
            "is an assumption without direct support. The ratio is proved in Lean, and the "
            "magnitudes are computed for assumed profile shapes. That the uniform layer is a "
            "simplification is known; the contribution is the magnitude of its effect.",
        ),
        "### Formal verification",
        text(
            "The theorems are proved in Lean 4, a proof assistant [@demoura2021], with the",
            "library Mathlib [@mathlib2020]. The statement and its proof are written in a formal",
            "language, and every step is checked by a small, fixed program. A result described",
            "as *proved* therefore holds for the model exactly as it is stated. A result",
            "described as *computed* rests on computer algebra, a numerical solver or test data,",
            "each of which can be in error. The verification concerns the model and not the",
            "material: whether the model describes the steel, and whether a result is new,",
            "remain matters of judgement. The proofs were generated by an AI model, as described",
            "in @sec:ai.",
        ),
    ]
