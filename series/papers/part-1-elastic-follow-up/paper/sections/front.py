"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    sig,
    text,
)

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
    curve = paper.results["master_curve"]
    return [
        tb.note(
            "**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
            "code and the text of this paper under the author's direction. A computer program "
            "checked the proofs. It did not check the assumptions, which are listed under "
            "Limitations. The author has read an earlier version of this draft but has not "
            "compared its results with the Lean statements, and it needs review by a specialist.",
            kind="warning",
        ),
        "---",
        text(
            "**Abstract.** Type 316H stainless steel boiler components of advanced gas-cooled",
            "reactors experience dwells in which the stress relaxes by creep. A higher creep",
            "rate adds creep strain but can raise the ductility, so the conservative creep law",
            "of a scatter band is not evident. For Norton creep, elastic follow-up and ductility",
            "exhaustion with a power-law ductility, it is proved in Lean 4 that the damage of a",
            "dwell equals a reference damage times a master curve of the relaxation ratio. If",
            "the ductility increases with strain rate less than in proportion and does not",
            f"increase with stress, the curve has one maximum ({sig(curve['peak'], 2)} for Type",
            "316H exponents), which bounds the damage for every creep coefficient. If only this",
            "coefficient scatters, its upper bound is conservative for a ductility that depends",
            "on stress only and does not increase with it, its lower bound for a damage rate",
            "that depends on stress only and does not decrease with it, and neither always for",
            "the rate-dependent ductility. Tests on one cast cannot distinguish these cases.",
            "Damage values depend on a lower-shelf ductility not measured at 550 °C. R5 and R6",
            "were not available, and any result may already be known.",
        ),
        text(
            "**Keywords:** creep damage; elastic follow-up; stress relaxation; ductility",
            "exhaustion; Type 316H stainless steel; R5; formal proof; Lean 4.",
        ),
        "---",
    ]
