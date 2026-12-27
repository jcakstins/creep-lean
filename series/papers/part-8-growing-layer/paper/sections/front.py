"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import SERIES, Context, sig, text

from facts import FORMED, facts, percent, thousands

TITLE = "A layer that grows under load"
SUBTITLE = (
    "Creep damage and proved bounds for a metal whose stiffness, strength and ductility change "
    "while it creeps, applied to carburised Type 316H steel"
)
DATE = "27 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part VIII of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed and not "
    "submitted anywhere."
)


def section(paper: Context) -> list:
    assert all(statement.proved for statement in paper.sources.statements.values())
    f = facts(paper)
    before, under = f.tube_course(0.0), f.tube_course(FORMED)
    return [
        tb.note(
            "**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
            "code and the text of this paper under the author's direction. A computer program "
            "checked the proofs. It did not check the assumptions, which are listed under Limits. "
            "The author has read this draft but has not compared its results with the Lean "
            "statements, and it needs review by a specialist.",
            kind="warning",
        ),
        "---",
        text(
            "**Abstract.** A steel tube in hot gas takes up carbon while it carries its load. A",
            "hard layer forms on its face: stiffer, stronger, slower to creep and more brittle.",
            "The creep tests of it that we found, and most earlier parts of this series, have it",
            "there before the load comes. We ask what changes if it forms under load. New",
            "stiffness that forms in a strained metal carries no stress at first. We write this as",
            "an elastic law in rates and prove, for any finite element model with positive",
            "integration weights, that the growth of the stiffness adds nothing to the energy of",
            "the difference between two runs. Three things follow. The energy of the difference",
            "between the stresses of two histories never grows once both have the same properties,",
            "loads, thermal strains and swelling, if more stress never means less creep. The",
            "bounds of Part VII on displacement and creep damage, which hold for every creep law",
            "in a band, still hold while the modulus and the hardening grow and the yield stress,",
            "the creep rate and the ductility change in any way. And if the load, the thermal",
            "strains and the swelling are steady, one steady state bounds the damage for every",
            "course of the change. For a layer that changes all at once over its depth, in a",
            "straight section under steady tension, we prove more: if it forms under load and",
            "creeps no faster than the metal does at the same stress, it never creeps more than",
            "the same section without a layer. The creep rate of the metal may depend on its",
            "stress alone here, and must not fall with it. So the usual assessment, the creep of",
            "the plain metal over the least ductility of the layer, is safe for it. All theorems",
            "are proved in Lean. In numbers for Type 316H steel, a layer that forms in",
            f"{thousands(FORMED)} hours of service takes {sig(min(f.all_times_less), 2)} to",
            f"{sig(max(f.all_times_less), 2)} times less creep damage in a flat wall than one that",
            f"was there before the load, and {sig(f.tube_times_less, 2)} times less at the flank",
            f"of a boiler tube with a branch ({sig(under['damage'], 2)} against",
            f"{sig(before['damage'], 2)} after 250 000 hours). How long the layer takes to form",
            "hardly matters. Finite element programs that multiply the modulus of the instant by",
            "the whole elastic strain, as is usual, do not show this. They give a stress that no",
            "load has caused, and for the tube",
            f"{percent(f.tube_total['damage'] / before['damage'])} % of the damage of a layer that",
            "was there before. A simple test can decide: after the load is taken off, a layer that",
            "formed under it is left in compression.",
        ),
        text(
            "**Keywords:** creep; carburisation; growing stiffness; bounds; finite elements; creep",
            "damage; ductility exhaustion; Type 316H; formal proof; Lean 4.",
        ),
        "---",
    ]
