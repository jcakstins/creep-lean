"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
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
            "checked the proofs. It did not check the assumptions, which are listed under "
            "Limitations. The author has read an earlier version of this draft but has not "
            "compared its results with the Lean statements, and it needs review by a specialist.",
            kind="warning",
        ),
        "---",
        text(
            "**Abstract.** Type 316H stainless steel boiler components of advanced gas-cooled",
            "reactors are carburised by the coolant and subjected to cyclic loading with",
            "dwells. The partition of creep strain between a fully formed layer and the bulk is",
            "examined for a section of slices of common strain, each with its own modulus, yield",
            "stress and creep law, cycled with a tensile dwell, with and without elastic",
            "follow-up. Three results, not found in the sources consulted, are proved in Lean 4.",
            "First, the follow-up strain in a dwell is governed by the decrease of the mean stress",
            "of the section, not by the higher stress of the layer. If every slice is in tension,",
            "creeps at a non-negative rate and does not yield in the dwell, the layer exceeds the",
            "mean creep strain, weighted by area and modulus, by at most its initial elastic",
            "strain. Second, let layer and bulk start a strain-controlled dwell in tension, with",
            "Norton creep of a common exponent $n > 1$, a modulus ratio $m$ of layer to bulk and a",
            "layer creep rate lower by a factor of $k$ at equal stress. The creep strain of the",
            "layer is at least that of the bulk for every dwell length if and only if its initial",
            "stress is at least $max(m, k^(1 \\/ n))$ times that of the bulk, and at most that of",
            "the bulk for every dwell length if and only if it is at most $min(m, k^(1 \\/ n))$",
            "times. Third, under strain control and Norton creep, the start-of-dwell stress of a",
            "slice whose yield stress exceeds half its elastic stress range tends to the range",
            "less the yield stress, or to zero if this is negative. Among such slices of equal",
            "modulus it does not increase with the yield stress, and the highest creep strain per",
            "cycle can lie below the surface. For",
            "the proof stresses of one cast at 550 °C and the moduli in the author's thesis, the",
            "creep strain per steady cycle at the surface is at most that of the bulk up to a",
            f"strain range of {f.percent(f.surface['surface_behind_up_to'])} % and at least that",
            f"from {f.percent(f.surface['surface_ahead_from'])} %. In the first dwell it can be",
            "several times higher. This comparison tests an assessment with homogeneous creep",
            "strain and the ductility of the layer. The model is elastic-perfectly plastic, and no",
            "cyclic test data were available. R5 was not available, so any of this may already be",
            "known.",
        ),
        text(
            "**Keywords:** creep-fatigue; stress relaxation; elastic follow-up; shakedown;",
            "carburisation; Type 316H stainless steel; formal proof; Lean 4.",
        ),
        "---",
    ]
