"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    sig,
    text,
)

from sections.tests import outward, quoted_allowances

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
    low_tensile, high_tensile = paper.results["cases"]["tensile_ratios"]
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
            "**Abstract.** Type 316H stainless steel boiler components of the UK's advanced",
            "gas-cooled reactors are carburised by the coolant. Creep redistributes stress",
            "between the carburised layer and the bulk towards a steady state. No published",
            "bound on the transient creep strain of each material was identified; R5, R6 and",
            "several classical papers were not consulted. The bulk and a fully formed layer are",
            "modelled as bars, and the following is proved in Lean.",
            paper.claim("abstract"),
            "Classical energy theorems are tighter in some cases. For published tests on",
            "pre-carburised specimens, with inferred creep strengths of the layer, an initial",
            f"stress of the layer of {sig(low_tensile, 2)} or {sig(high_tensile, 2)} times that of",
            f"the bulk and a modulus of {sig(paper.results['cases']['modulus_ratio'], 3)} times",
            "that of the bulk, the computed creep strain of the layer is within",
            f"{outward(min(allowances), 1)} to {outward(max(allowances))} % strain of that of the",
            "steady state if neither material yields again during the dwell.",
        ),
        text(
            "**Keywords:** creep; stress redistribution; elastic follow-up; two-bar model;",
            "carburisation; Type 316H stainless steel; formal proof; Lean 4.",
        ),
        "---",
    ]
