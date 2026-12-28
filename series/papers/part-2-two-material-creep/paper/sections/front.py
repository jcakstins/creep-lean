"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    text,
)

from sections.tests import quoted_allowances, signed

TITLE = "Stress redistribution in two-material creep"
SUBTITLE = (
    "Bounds on the transient creep strain of materials in parallel and application to carburised "
    "Type 316H stainless steel"
)
DATE = "28 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    statements = paper.sources.statements
    proved = sum(statement.proved for statement in statements.values())
    assert proved == len(statements), "the abstract says that every statement is proved"
    allowances = quoted_allowances(paper.results)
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
            "**Abstract.** Type 316H stainless steel boiler components of the UK's advanced",
            "gas-cooled reactors are carburised by the coolant. Creep redistributes stress",
            "between the carburised layer and the bulk towards a steady state. No published",
            "bound on the transient creep strain of each material was identified; R5, R6 and",
            "several classical papers were not consulted. A fully formed layer and the bulk are",
            "modelled as bars in parallel under a constant load. It is proved in Lean that the",
            "creep strain of each bar deviates from the steady-state line by at most the spread",
            "of the initial elastic over-strains, for any number of bars and any initial",
            "stresses, if a steady state exists and each creep rate is a non-decreasing function",
            "of stress alone. For two bars, the single-point relaxation equation, with the",
            "steady-state stress of the bar as primary stress and the elastic follow-up factor",
            "of the two bars, bounds the stress from above for the bar that sheds load and from",
            "below for the bar that gains load. The same holds for creep damage if its rate does",
            "not decrease with stress. Classical energy theorems are tighter in some cases. For",
            "published tests on pre-carburised specimens, with inferred layer properties, the",
            f"computed creep strain of the layer is within {signed(min(allowances), 1)} to",
            f"{signed(max(allowances), 2)} % strain of this line. The steady state is",
            "non-conservative for the bar that sheds load.",
        ),
        text(
            "**Keywords:** creep; stress redistribution; elastic follow-up; two-bar model;",
            "carburisation; Type 316H stainless steel; formal proof; Lean 4.",
        ),
        "---",
    ]
