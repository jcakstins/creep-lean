"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    SERIES,
    Context,
    text,
)

TITLE = "Stress redistribution in two-material creep"
SUBTITLE = "Machine-checked bounds on the transient, for two and many bars in parallel"
DATE = "27 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part II of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed "
    "and not submitted anywhere."
)


def section(paper: Context) -> list:
    statements = paper.sources.statements
    proved = sum(statement.proved for statement in statements.values())
    assert proved == len(statements), "the abstract says that every statement is proved"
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
            "**Abstract.** Bars in parallel that share a load and one strain, each with its own",
            "modulus and creep law, are the simplest model of a carburised layer on its substrate,",
            "or of a graded layer cut into slices. This paper bounds the transient before their",
            "steady state under a constant load. At every instant the creep strain of each bar is",
            "within one elastic follow-up strain of the steady-state line: the spread of the",
            "elastic over-strains at the start. This holds for any creep law in which the",
            "rate depends on stress alone and does not decrease with it, any starting stress and",
            "any number of bars, if they have a steady state. For two bars, the single-point",
            "relaxation equation, with the bar's own steady-state stress as the primary stress and",
            "the elastic follow-up factor of the two bars, bounds the stress of the bar that sheds",
            "load from above and that of the bar that gains load from below. The same holds for",
            "the damage if its rate does not fall with stress. Both results are proved in Lean, by",
            "ordering the stresses bar by bar and not by the classical energy theorems, whose",
            "bounds are compared here and are the tighter ones in some cases. Neither was found in",
            "the sources read; R5, R6 and several classical papers were not read, so both may",
            "already be known.",
        ),
        text(
            "**Keywords:** creep; stress redistribution; elastic follow-up; two-bar model;",
            "carburisation; formal proof; Lean 4.",
        ),
        "---",
    ]
