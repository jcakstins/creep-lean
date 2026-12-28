"""Section 1: background, literature, objectives and contributions."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, steps, text

import schematic


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Introduction {#sec:introduction}",
        "### Background",
        text(
            "Boiler tubes in the UK's advanced gas-cooled reactors (AGRs) are manufactured from",
            "Type 316H stainless steel and operate at temperatures of approximately 550 °C. The",
            "primary coolant is predominantly carbon dioxide. Carbon diffuses from the coolant",
            "into the steel, and a hardened layer with a depth of about 0.25 mm forms at the",
            "outer surface [@cakstins2020; @eatonmckay2021]. The carburised layer has a higher",
            "elastic modulus, yield stress and creep resistance than the bulk material, and a",
            "lower creep ductility.",
        ),
        text(
            "The published creep tests on carburised material that were identified were",
            "performed on specimens carburised before the load was applied, referred to below as",
            "*pre-carburised*. The layer cracked at small strains [@nasser2016;",
            "@eatonmckay2022], and the specimens failed earlier than uncarburised ones",
            "[@nasser2016]. In service the sequence is reversed: the component is loaded from",
            "the start of operation, and the layer forms over the following years",
            "(@fig:problem). The two sequences lead to different stresses in the layer, and data",
            "obtained from pre-carburised specimens are therefore not directly representative of",
            "a layer formed under load.",
        ),
        tb.figure(
            schematic.problem(),
            caption=(
                "Formation of a carburised layer under load. (a) Strip of a wall under the mean "
                "stress $P$, with one face exposed to the carburising gas. (b) Layer of depth "
                "$d(t)$ at time $t$. (c) Schematic distribution of the elastic modulus, the yield "
                "stress and the creep resistance through the depth at three times. The change "
                "progresses inwards while the material creeps."
            ),
            label="fig:problem",
        ),
        "### Previous work",
        text(
            "The need for a rate form of the elastic law when new stiffness forms under stress",
            "is established for other materials. For concrete, which hardens under load, Bažant",
            "showed that the dissipated energy is positive only if the elastic law is written in",
            "the *rates* of stress and strain during solidification, and in stress and strain",
            "themselves during melting [@bazant1979; @bazantprasannan1989]. Constitutive models",
            "for resins that cure under load use the same form [@hossain2009]. No published",
            f"application to a carburised layer was identified. {n.name('loop')} is the simplest",
            "case of this argument, and no novelty is claimed for it.",
        ),
        text(
            "Energy bounds on creep deformation originate with Martin, Leckie and Ponter",
            "[@martin1966; @leckiemartin1967; @ponter1974]. They apply to materials with constant",
            "properties. Bounds on displacement and creep damage for all creep laws within a",
            "scatter band, also for constant moduli, were derived in [@cakstins2026g].",
        ),
        text(
            "A carburised layer with creep properties that differ from those of the bulk has",
            "been treated analytically for bars in parallel [@cakstins2026b], pressurised",
            "cylinders [@cakstins2026d], cyclic loading with dwells [@cakstins2026e] and creep",
            "crack growth [@cakstins2026f]. In these analyses the layer is present when the load",
            "is applied. A layer that hardens under a steady load was considered in",
            "[@cakstins2026c] for a single constant modulus. The finite element study of a tube",
            "joint in [@cakstins2020] included layers that form during creep. No bound was",
            "identified for a creeping body whose stiffness or strength increases with time.",
        ),
        "### Objectives and contributions",
        text(
            "The objective of the present work is to quantify the creep deformation and creep",
            "damage of a surface layer that forms while the component is under load, and to",
            "establish which bounds remain valid when the elastic modulus, yield stress, creep",
            "rate and creep ductility change during creep. The contributions are as follows. A",
            "result is described as *new* if it was not found in the sources consulted",
            "(@sec:limits).",
        ),
        steps(
            "*Constitutive formulation.* The elastic law of a material whose stiffness grows "
            "under stress is written in rate form. With the total form, in which the current "
            "modulus multiplies the total elastic strain, the stress changes with the modulus "
            "even at constant strain, and the material can release more energy than the "
            f"external work supplied ({n.name('loop')}).",
            "*Energy of the difference between two solutions.* Growth of the stiffness does not "
            f"increase this energy if it is common to both solutions ({n.name('growth')}). For "
            "two histories of one component under the same loads and an inelastic strain rate "
            "that is a monotone function of the stress alone, the energy of the difference "
            "between the stress fields does not increase from the time at which both have the "
            f"same properties and the same thermal strains and swelling ({n.name('forget')}).",
            "*Bounds for evolving properties.* A single trial solution bounds the creep damage for "
            f"all materials within a scatter band ({n.name('damage')}). The elastic and hardening "
            "moduli may increase, and the yield stress, creep rate and ductility may vary "
            "arbitrarily in space and time.",
            "*Bounds for unknown kinetics.* A single steady stress field bounds the creep damage "
            f"for arbitrary kinetics of the property change ({n.name('every-course')}), provided "
            "that the load, the thermal strains and the swelling are steady. A layer that "
            "continues to swell while it forms is not covered by this result.",
            "*Straight section under steady tension.* The creep strain of a layer that forms "
            "under load, and whose properties change simultaneously over its depth, does not "
            f"exceed that of the uncarburised section ({n.name('lag')}). The conditions are "
            "that the moduli do not decrease, "
            "that the creep rate of the layer does not exceed that of the bulk at equal stress, "
            "and that the creep rate of the bulk depends on its stress alone and does not "
            "decrease with it. Under these conditions the homogeneous assessment is "
            f"conservative ({n.name('usual')}).",
            "*Quantitative assessment.* The effect of the sequence of loading and carburisation is "
            "computed for a flat wall (@sec:wall) and for a branched boiler tube (@sec:tube). The "
            "implications for assessment, and an experimental test of the rate formulation, are "
            "discussed in @sec:assessment.",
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
