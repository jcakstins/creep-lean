"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    SERIES,
    Context,
    text,
)

from facts import facts, span, upper

TITLE = "Creep damage through a carburised layer"
SUBTITLE = (
    "A layer that forms under load, and what a uniform layer misstates at the surface, in a "
    "model of a layered test bar"
)
DATE = "27 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part III of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed "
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
            "**Abstract.** A carburised test bar of Type 316H steel is modelled as slices",
            "that share one strain, under a constant load, the layer stronger in creep than the",
            "bulk and both with one Young's modulus. Two results",
            "were not found in the sources read. (1) A layer that forms under load, in a section",
            "that was loaded while all of it was alike, lags the section in creep strain and",
            "never leads it, by at most the elastic strain of the stress it gains. Take the same",
            "finished layer in an equal section under the same load, but hard before loading and",
            "starting above its steady-state stress. At equal section strain it has",
            "crept more: by at most the elastic strain of the stress by which it started",
            f"above the mean stress, which is at most {upper(max(f.more))}\u00a0% for the",
            "published layers of one cast at 200 to 296 MPa. The bounds are proved in Lean for a",
            "layer that is uniform through its depth and whose strength stays between that of the",
            "bulk and its final value; the size is computed from",
            "published tensile data. (2) In the steady state a uniform layer with the mean creep",
            "strength of the graded one understates the stress at the surface of the",
            f"four published layers by a factor of {span(f.surface_stress_factors)} and, for",
            "a published ductility that falls with stress, the damage rate there by",
            f"{span(f.surface_factors)}. This is computed for three assumed shapes of the hardness",
            "profile and a creep strength that follows hardness, an assumption without direct",
            "support. A ductility profile read earlier from",
            "published crack depths is withdrawn. R5 itself was not available; either result",
            "may already be known.",
        ),
        text(
            "**Keywords:** creep damage; ductility exhaustion; carburisation; Type 316H;",
            "graded layer; formal proof; Lean 4.",
        ),
        "---",
    ]
