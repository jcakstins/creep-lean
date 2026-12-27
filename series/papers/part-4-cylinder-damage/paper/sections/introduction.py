"""Section 1: the question, what is claimed and what is already known."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    count,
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
            "The components that carburise in the advanced gas-cooled reactors are tubes and",
            "headers under pressure [@hughes2019]. Parts II and III of this series treated a",
            "carburised section under uniaxial load [@cakstins2026b; @cakstins2026c]. In a",
            "pressurised wall the stress is multiaxial, and creep ductility falls as the",
            "triaxiality of the stress rises [@wen2016]. This part asks what a layer that is",
            "stronger in creep and lower in ductility does to the multiaxial ductility and to",
            "the damage of the surface it lies on, and at what strain the layer of a",
            "carburised tube should be damaged through.",
        ),
        text(
            "**What is claimed.** Two observations and a prediction, none found stated in the",
            "sources read.",
        ),
        steps(
            "*A layer does not change the multiaxial ductility factor at the surface.* At a "
            "free surface of a tube with no axial creep the stress ratios are fixed, whatever "
            "the grading of the wall. In the steady state a layer that hardens towards the "
            "surface does not raise the triaxiality within itself above that of a wall of one "
            f"strength ({n.name('stress-state')} and "
            f"{n.name('layer-triaxiality')}, proved in Lean; each follows in two lines). "
            "This is about the factor. That the layer has the multiaxial ductility the "
            "factor gives is an assumption.",
            "*In the steady state, a layer on the outer surface changes the damage rate of that "
            "surface only through the creep rate of the wall and its uniaxial ductility* "
            f"({n.name('surface-damage')}, proved in "
            "Lean).",
            "*A prediction that a test could refute.* If a published factor holds in the "
            "layer, and the tube has closed ends and is in its steady state from the start, a "
            "carburised tube under internal pressure reaches a creep damage of one "
            "through its layer at a "
            f"hoop creep strain of {span(f.hoop_strains())} %, the range over "
            f"{count(len(f.factors))} published factors (inferred from uniaxial tests; no "
            "tube test was found).",
        ),
        text("**What is already known.** The mechanics of the wall, which is not claimed here."),
        bullets(
            "Steady creep of a pressurised cylinder, its creep rate as $1 \\/ r^2$, its axial "
            "force, and a wall whose creep coefficient varies with radius through a "
            "temperature gradient: Section 4.3 of [@boyle1983].",
            "Two concentric cylinders of different creep strength in closed form: "
            "Section 3.4 of [@hyde1996]. The "
            "author's thesis [@cakstins2020] applied this to graded rings for carburised "
            "Type 316H, and saw in its numbers that a uniform outer layer leaves the "
            "triaxiality within itself unchanged.",
            "A graded pressurised wall in the steady state and before it, where “the hard "
            "part ... will bear more loads than the soft part”, for a sphere [@chen2011]; "
            "that paper cites [@yang2000] for cylinders, which was not read for this work.",
            "For carburised Type 316H: that the layer is stronger in creep and lower in "
            "ductility, that its stress is higher than in a homogeneous wall, and that the "
            "creep strain in it may be less or more [@hughes2019].",
            "The multiaxial ductility factors and the scatter of the biaxial data behind "
            "them [@wen2016].",
        ),
        text(
            "New here means not found in the sources that could be read for this work. R5",
            "and R6 themselves, [@yang2000] and the original paper on Spindler's factor",
            "[@spindler2004] were not available, so any of these results may already be",
            "known.",
        ),
    ]
