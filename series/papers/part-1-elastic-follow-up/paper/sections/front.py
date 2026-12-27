"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    SERIES,
    Context,
    text,
)

TITLE = "Elastic follow-up and creep damage in a dwell"
SUBTITLE = (
    "A master curve for the damage of a relaxation dwell, and why the conservative creep "
    "law depends on the ductility model"
)
DATE = "27 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part I of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed "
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
            "**Abstract.** In a dwell the stress at a point relaxes at a rate set by the elastic",
            "follow-up factor, and creep damage accumulates by ductility exhaustion. For Norton",
            "creep and a power-law ductility, three results are proved in the Lean 4 proof",
            "assistant. The damage of a dwell is a reference damage times one curve of the",
            "relaxation ratio. If the ductility rises with strain rate less than in proportion and",
            "does not rise with stress, the curve has one maximum, which bounds the damage",
            "whatever the creep rate. And which creep law of a scatter band is conservative",
            "depends on the ductility model. It is the fastest if the ductility depends on stress",
            "only and does not rise with it. It is the slowest if the damage rate depends on",
            "stress only and does not fall with it. If the ductility is assigned to strain rate,",
            "neither is always the worst. Tests on one cast cannot tell these apart. Sizes rest on",
            "a lower-shelf ductility that is not measured at 550 °C. New means not found in the",
            "sources read, which exclude R5 and R6; any of this may already be known.",
        ),
        text(
            "**Keywords:** creep damage; elastic follow-up; stress relaxation; ductility",
            "exhaustion; R5; formal proof; Lean 4.",
        ),
        "---",
    ]
