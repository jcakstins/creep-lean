"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    count,
    text,
)

from facts import facts, span

TITLE = "Creep damage in a carburised cylinder"
SUBTITLE = (
    "Steady-state stress, multiaxial ductility factor and predicted hoop strain at damage for a "
    "pressurised Type 316H stainless steel tube"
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
            "**Abstract.** In the UK's advanced gas-cooled reactors, pressurised tubes and headers",
            "of Type 316H stainless steel are carburised by the carbon dioxide coolant. The",
            "effect of the layer on multiaxial creep ductility is examined for a closed-ended",
            "tube with radially varying creep strength under internal pressure in steady creep.",
            "The stress analysis is largely established. It is proved in Lean 4 that the stress",
            "ratios at the free outer surface, and hence any multiaxial ductility factor of these",
            "ratios, are independent of the wall grading, and that a layer whose strength",
            "increases towards the surface does not raise the triaxiality within itself above",
            "that of a uniform wall. The layer therefore changes the damage rate at its surface",
            "only through the creep rate of the wall and the uniaxial ductility. If a published",
            "factor holds in the layer, a tube in its steady state from the start is predicted,",
            "from mean crack depths in uniaxial tests, to reach a creep damage of one through the",
            f"layer at about {span(f.hoop_strains())} % hoop creep strain, the range over",
            f"{count(len(f.factors))} factors. No tube test was identified. R5 was not available,",
            "and the results may already be known.",
        ),
        text(
            "**Keywords:** creep damage; multiaxial ductility; carburisation; Type 316H;",
            "pressurised cylinder; graded wall; formal proof; Lean 4.",
        ),
        "---",
    ]
