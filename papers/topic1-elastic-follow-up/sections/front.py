"""The title block and the abstract."""

from __future__ import annotations

import opening

import sources
from context import Context
from wording import text

TITLE = "Elastic follow-up and creep damage in a dwell"
SUBTITLE = (
    "A master curve for the damage of a relaxation dwell, and why the conservative creep "
    "law depends on the ductility model"
)
DATE = "21 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"{sources.PART} of the series *{sources.SERIES}*. Draft of {DATE}. Not peer reviewed "
    "and not submitted anywhere."
)


def section(paper: Context) -> list:
    statements = paper.sources.statements
    proved = sum(statement.proved for statement in statements.values())
    assert proved == len(statements), "the abstract says that every statement is proved"
    return [
        opening.notice(),
        "---",
        text(
            "**Abstract.** In a dwell the stress at a point relaxes at a rate set by the",
            "elastic follow-up factor, and creep damage accumulates by ductility exhaustion.",
            "For Norton creep and a power-law ductility, two results are proved in the Lean 4",
            "proof assistant. The damage of a dwell is a reference damage times one curve of",
            "the relaxation ratio. The curve has one maximum, which bounds the damage",
            "whatever the creep rate. A third follows partly by hand: which creep law of a",
            "scatter band is conservative depends on the ductility model. It is the fastest",
            "if the ductility depends on stress only, the slowest if the damage rate depends",
            "on stress only, and neither if the ductility is assigned to strain rate. Tests",
            "on one cast cannot tell these apart. Sizes rest on a lower-shelf ductility that",
            "is not measured at 550 °C. New means not found in the sources read, which",
            "exclude R5 and R6; any of this may already be known.",
        ),
        text(
            "**Keywords:** creep damage; elastic follow-up; stress relaxation; ductility",
            "exhaustion; R5; formal proof; Lean 4.",
        ),
        "---",
    ]
