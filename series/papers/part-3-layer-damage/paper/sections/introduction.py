"""Section 1: the question, the two claims, and what is already known."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    steps,
    text,
)

from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Introduction {#sec:introduction}",
        text(
            "Type 316H steel carburises in the carbon dioxide coolant of the advanced",
            "gas-cooled reactors. The carburised layer is harder than the bulk, creeps more",
            "slowly and is less ductile, and cracks start in it [@hughes2019]. The R5",
            "procedure counts creep damage by ductility exhaustion [@ainsworth2006], so an",
            "assessment needs the creep strain and the ductility at the surface. Both are",
            "taken from tests on specimens that were carburised without load and loaded",
            "afterwards, and in the simplest treatment are assigned to a uniform layer.",
            "Hughes, Chevalier and Dean name both steps as open: uniform properties over the",
            "carburised depth are \u201cknown to be a simplification\u201d, and there is",
            "\u201cconsiderable uncertainty\u201d in carrying properties from pre-conditioned",
            "laboratory specimens to components in service [@hughes2019]. This part puts a",
            "size on each, in the simplest model that has a layer: a test bar cut into slices",
            "that share one strain, under constant load.",
        ),
        text(
            "**What is claimed.** Two results that were not found in the sources read.",
        ),
        steps(
            "*A layer that forms under load* lags the section in creep strain, never leads "
            "it, and by at most the elastic strain of the stress it gains "
            f"({n.name('service')}, @sec:service). At "
            "one strain of the section, the layer of a specimen carburised before "
            "loading has crept more than a layer formed under the same load, if it starts "
            "above its steady-state stress. The difference is at most the elastic strain of "
            f"the stress by which it starts above the mean stress: {span(f.more)} % strain "
            "in the cases computed. *Evidence:* the bounds are proved "
            "in Lean for a uniform layer that hardens on any course; the sizes are computed "
            "from published tensile data.",
            "*A uniform layer with the area mean of the creep strength* gives the right "
            "steady creep rate but understates the stress at the surface by a factor of "
            f"{span(f.surface_stress_factors)} and, for a published ductility that falls "
            f"with stress, the damage rate there by {span(f.surface_factors)} "
            f"({n.name('stress-modified')}, @sec:uniform), if creep strength is "
            "proportional to hardness. That is an assumption without direct support. "
            "*Evidence:* the ratio is proved in Lean; the sizes are computed from assumed "
            "profile shapes. That the uniform layer is a simplification is known; the "
            "claim is the size.",
        ),
        text(
            "**What is already known**, and is used here without being claimed:",
        ),
        bullets(
            "Slices that strain together share one creep strain to within an elastic "
            "strain [@cakstins2026b], as the standard estimate of the redistribution strain "
            "would suggest [@webster1994, Section 3.4.2], and in the steady state a stronger "
            "layer carries more "
            "stress while it creeps at the rate of the section [@hyde1996], so its strength "
            "does not protect it: a thick section creeps at the rate of its bulk while the "
            "ductility at its surface is lower [@chevalier2014].",
            "Creep cavitation is controlled by strain: constrained cavity growth gives a "
            "constant strain to failure [@hales1994], and the number of cavities in "
            "austenitic steels is about proportional to the creep strain (Needham and "
            "co-workers, as quoted in [@hesandstrom2016]). The authors of the sectioned "
            "tests used here reported crack depth growing with creep strain "
            "[@eatonmckay2022], and an internal report on interrupted tests concludes that "
            "cracking of the layer is sensitive to creep strain and not to the plastic "
            "strain of loading [@chevalier2018]. That the depth follows strain and hardly "
            "rate (@sec:cracking) is consistent with this and is not a finding.",
            "The effective creep ductility of the layer, from interrupted tests inspected "
            "for cracks, is well below that of the bulk [@hughes2019]; the internal report "
            "behind that advice gives 0.75 % at 550 °C as a bounding value [@chevalier2018].",
            "The radial and hoop stresses in the gauge length of a carburised uniaxial specimen "
            "reduce its ductility by less than 1.5 % in the finite-element analyses of "
            "[@cakstins2020].",
            "A model that couples carburisation to multiaxial creep damage and predicts "
            "multiple cracking exists [@biglari2015]. It is the closest prior work known to "
            "the author and was not read.",
        ),
        text(
            "New here means not found in the sources that could be read for this work. R5",
            "and R6 themselves and the sources listed in @sec:limits were not available, so",
            "either result may already be known.",
        ),
    ]
