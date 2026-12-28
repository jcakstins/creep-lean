"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text

TITLE = "Elastic follow-up and creep damage in a dwell"
SUBTITLE = (
    "Master curve, damage bounds and conservative creep laws for ductility exhaustion, with "
    "application to Type 316H stainless steel"
)
DATE = "28 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    statements = paper.sources.statements
    proved = sum(statement.proved for statement in statements.values())
    assert proved == len(statements), "the abstract says that every statement is proved"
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
            "reactors experience dwells in which the stress relaxes by creep. A higher creep",
            "rate adds creep strain but can raise the ductility, so it is not evident which creep",
            "law of a scatter band gives the greatest damage.",
            paper.claim("abstract"),
            paper.claim("one-cast"),
            "Damage values depend on a lower-shelf ductility not measured at 550 °C. R5 and R6",
            "were not available, and any result may already be known.",
        ),
        text(
            "**Keywords:** creep damage; elastic follow-up; stress relaxation; ductility",
            "exhaustion; Type 316H stainless steel; R5; formal proof; Lean 4.",
        ),
        "---",
    ]
