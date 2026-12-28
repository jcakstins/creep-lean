"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    text,
)

from facts import facts

TITLE = "A carburised layer under cyclic loading with dwells"
SUBTITLE = (
    "Elastic follow-up, partition of creep strain and start-of-dwell stress in a layered section "
    "of Type 316H stainless steel"
)
DATE = "28 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    statements = paper.sources.statements
    assert all(statement.proved for statement in statements.values())
    f = facts(paper)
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
            "**Abstract.** Type 316H stainless steel boiler components of advanced gas-cooled",
            "reactors are carburised by the coolant and subjected to cyclic loading with dwells.",
            "The partition of creep strain between a fully formed layer and the bulk is examined",
            "for a section of slices of common strain, each with its own modulus, yield stress",
            "and creep law, cycled with a tensile dwell, with and without elastic follow-up.",
            "Three results, not found for a layered section in the sources consulted, are proved",
            "in Lean 4.",
            paper.claim("abstract"),
            "The results are combined for a carburised layer of Type 316H steel.",
            paper.claim("limits-316h"),
            f"For this cast {f.surface['surface_behind_up_to']:.2f} and",
            f"{f.surface['surface_ahead_from']:.2f} bulk yield strains are",
            f"{f.percent(f.surface['surface_behind_up_to'])} % and",
            f"{f.percent(f.surface['surface_ahead_from'])} %. The comparison is of creep strain",
            "and not of damage: it tests an assessment that combines the creep strain of a",
            "homogeneous section with the ductility of the layer. No cyclic test data were",
            "available. R5 was not available, so any of this may already be known.",
        ),
        text(
            "**Keywords:** creep-fatigue; stress relaxation; elastic follow-up; shakedown;",
            "carburisation; Type 316H stainless steel; formal proof; Lean 4.",
        ),
        "---",
    ]
