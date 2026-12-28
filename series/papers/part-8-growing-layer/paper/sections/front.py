"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

from facts import FORMED, facts, percent, thousands

TITLE = "Creep damage in a layer carburised in service"
SUBTITLE = (
    "Rate formulation, energy bounds and application to Type 316H stainless steel boiler components"
)
DATE = "28 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    assert all(statement.proved for statement in paper.sources.statements.values())
    f = facts(paper)
    before, under = f.tube_course(0.0), f.tube_course(FORMED)
    return [
        tb.note(
            "**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
            "code and the text of this paper under the author's direction. A computer program "
            "checked the proofs. It did not check the assumptions. The principal ones are "
            "listed under Limitations. The author has read an earlier version of this draft but "
            "has not compared its results with the Lean statements, and it needs review by a "
            "specialist.",
            kind="warning",
        ),
        "---",
        text(
            "**Abstract.** In the UK's advanced gas-cooled reactors (AGRs), Type 316H stainless",
            "steel boiler components operate at approximately 550 °C in a carbon dioxide coolant",
            "that carburises the exposed surface. The carburised layer has a higher elastic",
            "modulus, yield stress and creep resistance than the bulk material and a lower creep",
            "ductility. Laboratory specimens are generally carburised before the load is",
            "applied, whereas in service the layer forms while the component carries its",
            "operating loads. The present work examines the effect of this sequence on creep",
            "deformation and creep damage. Stiffness that forms in a strained material is",
            "assumed to be initially free of stress, and the elastic law is accordingly written",
            "in rate form. For small-strain finite element models with positive integration",
            "weights it is proved that growth of the stiffness that is common to two solutions",
            "does not increase the energy of their difference. Three results follow for a",
            "stiffness that does not decrease. First, if the inelastic strain rate is at each",
            "time a monotone function of the stress alone, which excludes hardening, the energy",
            "of the difference between the stress fields of two histories does not increase once",
            "both have the same properties, loads, thermal strains and swelling. Second, bounds",
            "on displacement and creep damage that hold for all creep laws within a scatter",
            "band, and that were derived for constant moduli, remain valid while the elastic and",
            "hardening moduli increase and the yield stress, creep rate and ductility vary",
            "arbitrarily, with the mean of the initial and the final elastic displacement in the",
            "bound on displacement. Third, if the load, the thermal strains and the swelling are",
            "steady, a single steady stress field bounds the creep damage for arbitrary kinetics",
            "of the property change. Sharper results are proved for a straight section under",
            "steady tension in which the properties of the layer change simultaneously over its",
            "depth. Provided that the moduli do not decrease, that the creep rate of the bulk",
            "depends on its stress alone and does not decrease with it, and that the creep rate",
            "of the layer does not exceed that of the bulk at equal stress, the creep strain of",
            "a layer formed under load does not exceed that of the same section without a layer.",
            "Under these conditions the simplified assessment, which divides the creep strain of",
            "the homogeneous bulk section by the minimum ductility of the layer, is",
            "conservative. All theorems are proved in the Lean 4 proof assistant. In",
            "computations for Type 316H steel over 250 000 hours, a layer formed during the",
            f"first {thousands(FORMED)} hours accumulates less creep damage than a",
            f"pre-carburised layer, by a factor of {sig(min(f.all_times_less), 2)} to",
            f"{sig(max(f.all_times_less), 2)} in a flat wall and of {sig(f.tube_times_less, 2)}",
            f"at the flank of a branched boiler tube ({sig(under['damage'], 2)} against",
            f"{sig(before['damage'], 2)}). The time over which the layer forms has a minor",
            "influence. The total elastic law commonly used in finite element programs, in which",
            "the current modulus multiplies the total elastic strain, does not reproduce this",
            "difference. It generates stress in the absence of any change of load, and for the",
            f"tube it predicts {percent(f.tube_total['damage'] / before['damage'])} % of the",
            "damage of the pre-carburised layer. An experimental test of the rate formulation is",
            "proposed, based on the compressive stress that is predicted to remain after",
            "unloading in a layer formed under load.",
        ),
        text(
            "**Keywords:** creep; in-service carburisation; evolving elastic modulus; energy",
            "bounds; finite element analysis; creep damage; ductility exhaustion; Type 316H",
            "stainless steel; formal proof; Lean 4.",
        ),
        "---",
    ]
