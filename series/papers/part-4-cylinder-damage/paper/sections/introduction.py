"""Section 1: background, literature, objectives and contributions."""

from __future__ import annotations

from paperkit import (
    Context,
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
        "### Background",
        text(
            "The components of the UK's advanced gas-cooled reactors (AGRs) that carburise are",
            "tubes and headers under pressure [@hughes2019]. In Type 316H stainless steel the",
            "carburised layer has a higher creep strength and a lower creep ductility than the",
            "bulk material [@hughes2019]. A carburised section under uniaxial load was analysed",
            "in [@cakstins2026b; @cakstins2026c]. In a pressurised wall the stress is multiaxial,",
            "and the creep ductility decreases with increasing triaxiality of the stress",
            "[@wen2016]. These analyses do not cover the multiaxial ductility and the creep",
            "damage at the surface of a pressurised wall.",
        ),
        "### Previous work",
        text(
            "The mechanics of the wall are largely established. The steady creep of a pressurised",
            "cylinder, its creep rate, which is proportional to $1 \\/ r^2$, its axial force, and",
            "a wall whose creep coefficient varies with radius through a temperature gradient are",
            "treated in Section 4.3 of [@boyle1983]. A closed-form solution for two concentric",
            "cylinders of different creep strength is given in Section 3.4 of [@hyde1996]. In",
            "[@cakstins2020] this solution was applied to graded rings that represent carburised",
            "Type 316H, and the numerical results showed that a uniform outer layer leaves the",
            "triaxiality within itself unchanged. A graded pressurised sphere was analysed in the",
            "steady state and before it in [@chen2011], where “the hard part ... will bear more",
            "loads than the soft part”. That paper cites [@yang2000] for cylinders, which was not",
            "read for the present work.",
        ),
        text(
            "For carburised Type 316H, [@hughes2019] report that the stress in the layer is",
            "higher than in a homogeneous wall and that the creep strain in the layer may be",
            "lower or higher. The multiaxial ductility factors, and the scatter of the biaxial",
            "data on which they are based, are reviewed in [@wen2016].",
        ),
        "### Objectives and contributions",
        text(
            "The present technical note examines the effect of a surface layer of higher creep",
            "strength and lower ductility on the multiaxial ductility and on the creep damage of",
            "the surface, and the strain at which a creep damage of one extends through the layer",
            "of a carburised tube. No novelty is claimed for the mechanics of the wall. The",
            "contributions are two observations and one prediction:",
        ),
        steps(
            "*Multiaxial ductility factor at the surface.* At the free outer surface of a tube "
            "with no axial creep the stress ratios are fixed for any grading of the wall, so "
            "that a layer does not change the multiaxial ductility factor there. In the steady "
            "state a layer whose strength increases towards the surface does not raise the "
            "triaxiality within itself above that of a wall of uniform strength "
            f"({n.name('stress-state')} and {n.name('layer-triaxiality')}, proved in Lean). The "
            "result concerns the factor. That the layer has the multiaxial ductility given by "
            "the factor is an assumption.",
            "*Damage rate at the surface.* In the steady state, a layer on the outer surface "
            "changes the damage rate of that surface only through the creep rate of the wall and "
            f"its uniaxial ductility ({n.name('surface-damage')}, proved in Lean).",
            "*Hoop creep strain at damage of the layer.* If a published factor holds in the "
            "layer, and the tube has closed ends and is in its steady state from the start, a "
            "carburised tube under internal pressure is predicted to reach a creep damage of one "
            f"through its layer at a hoop creep strain of {span(f.hoop_strains())} %, the range "
            f"over {count(len(f.factors))} published factors. The prediction is inferred from "
            "the mean crack depths in uniaxial tests, which is not conservative (@sec:prediction). "
            "It can be refuted by a tube test. No such test was identified.",
        ),
        text(
            "No published statement of these results was identified in the sources that could be",
            "read for the present work. The procedures R5 and R6, [@yang2000] and the original",
            "paper on Spindler's factor [@spindler2004] were not available, so that any of the",
            "results may already be known.",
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
