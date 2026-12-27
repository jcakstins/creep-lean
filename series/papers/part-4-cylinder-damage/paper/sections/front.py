"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    SERIES,
    Context,
    count,
    text,
)

from facts import facts, span

TITLE = "Creep damage in a carburised cylinder"
SUBTITLE = (
    "A short note: two observations on the stress state of a pressurised wall with a "
    "hardened surface layer, and a strain to damage through the layer that a tube test "
    "could refute"
)
DATE = "27 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part IV of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed "
    "and not submitted anywhere."
)


def section(paper: Context) -> list:
    statements = paper.sources.statements
    assert all(statement.proved for statement in statements.values())
    f = facts(paper)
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
            "**Abstract.** A pressurised tube with closed ends and a carburised layer on its outer",
            "surface is treated as a wall whose creep strength varies with radius, in steady",
            "creep. Nearly all of its",
            "mechanics is in the literature and is cited, not claimed. Two observations were",
            "not found in the sources read. At a free surface the stress ratios",
            "are fixed by the flow rule and the boundary condition, so no grading of the wall",
            "changes a multiaxial ductility factor there, and a layer that hardens towards",
            "the surface does not raise the triaxiality within itself above that of a wall of one",
            "strength (proved in Lean). The",
            "layer therefore changes the damage rate at its surface only through the creep rate",
            "of the wall and its uniaxial ductility (also proved in Lean). One prediction could be",
            "refuted by a test: such a tube, in its steady state from the start, reaches a creep",
            "damage of one through its layer at a hoop creep strain of about",
            f"{span(f.hoop_strains())} %, the range over {count(len(f.factors))} published",
            "ductility factors. No tube test was found, and R5 was not available, so any of",
            "this may already be known.",
        ),
        text(
            "**Keywords:** creep damage; multiaxial ductility; carburisation; Type 316H;",
            "pressurised cylinder; graded wall; formal proof; Lean 4.",
        ),
        "---",
    ]
