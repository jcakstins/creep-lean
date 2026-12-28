"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    sig,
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
            "and creep law, cycled with a tensile dwell. Three results are proved in Lean 4. The",
            "first is an upper bound on the creep strain by which a slice exceeds the mean in a",
            "dwell with elastic follow-up. The second is the necessary and sufficient condition",
            "for a slice to accumulate at least, or at most, the creep strain of the bulk in a",
            "strain-controlled dwell of any length. The third is the limit of the stress at the",
            "start of the dwell in cycles with perfect plasticity under strain control. The",
            f"results are applied to a layer whose surface has {sig(f.surface_yield, 3)} times",
            f"the yield stress and {sig(f.stiffness_ratio, 3)} times the modulus of the bulk and",
            f"a creep rate lower by a factor of {sig(f.rate_factor, 2)} at equal stress, as",
            "given for Type 316H steel by one published cast at 550 °C and by the author's",
            "thesis. Layer and bulk are perfectly plastic and follow Norton's law with the",
            f"common exponent {sig(f.exponent, 2)}. In the steady cycle under strain control",
            "with equal dwells the creep strain per cycle at the surface is then, for every",
            "dwell length, at most that of the bulk up to a strain range of",
            f"{f.percent(f.surface['surface_behind_up_to'])} % and at least that of the bulk",
            f"from {f.percent(f.surface['surface_ahead_from'])} % on. In the first dwell it can",
            "be several times that of the bulk below these limits. The comparison is of creep",
            "strain and not of damage. It tests an assessment that combines the creep strain of",
            "a homogeneous section with the ductility of the layer. No cyclic test data were",
            "available, and R5 itself was not available.",
        ),
        text(
            "**Keywords:** creep-fatigue; stress relaxation; elastic follow-up; shakedown;",
            "carburisation; Type 316H stainless steel; formal proof; Lean 4.",
        ),
        "---",
    ]
