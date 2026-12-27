"""The title block and the abstract."""

from __future__ import annotations

from paperkit import (
    SERIES,
    Context,
    opening,
    text,
)

from facts import facts

TITLE = "A carburised layer under cyclic loading with dwells"
SUBTITLE = (
    "A short note: how elastic follow-up acts on a layered section, when the layer creeps "
    "more than the bulk in a dwell, and why a hard layer starts its dwells lower from cycle "
    "to cycle"
)
DATE = "27 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part V of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed "
    "and not submitted anywhere."
)


def section(paper: Context) -> list:
    statements = paper.sources.statements
    assert all(statement.proved for statement in statements.values())
    f = facts(paper)
    return [
        opening.notice(),
        "---",
        text(
            "**Abstract.** A section with a carburised layer is treated as slices that share",
            "one strain. Each slice has its own yield stress and creep law. The section is",
            "cycled with a tensile dwell, with and without elastic follow-up. Three results",
            "were not found in the sources read, and all are proved in Lean. First, in a",
            "dwell the follow-up strain is set by the drop of the mean stress of the section and",
            "not by the higher stress of the layer. While all of the section is in tension, no",
            "part of it creeps backwards and none yields in the dwell, the layer can exceed the",
            "mean creep strain, weighted by area and modulus, by at most its own elastic strain at",
            "the start of the dwell. Second, in a strain-controlled dwell a layer with the modulus",
            "of the bulk that creeps $k$ times more slowly has at least the creep strain of the",
            "bulk for every dwell length if it starts at least $k^(1 \\/ n)$ times higher, where",
            "$n$ is the creep exponent, and at most that of the bulk if it starts no higher.",
            "Third, under strain control a slice whose yield stress is more than half the elastic",
            "stress range does not return to its yield stress each cycle. Creep moves its cycle",
            "down until its dwells start at the range less its yield stress, or at zero if that is",
            "negative. Among such slices of equal modulus a harder one then starts its dwells no",
            "higher, and the slice with the most creep strain per cycle can lie below the surface.",
            "For the proof stresses of one published cast, with the modulus of the bulk taken for",
            "the layer as well, the surface of the layer settles to no more creep strain per cycle",
            f"than the bulk up to a strain range of {f.percent('surface_no_higher_than_bulk')} %.",
            "It can have several times as much as the bulk in the first dwell. The model is",
            "elastic and perfectly plastic, and no cyclic test was available to compare with. R5",
            "was not available, so any of this may already be known.",
        ),
        text(
            "**Keywords:** creep-fatigue; stress relaxation; elastic follow-up; shakedown;",
            "carburisation; Type 316H; formal proof; Lean 4.",
        ),
        "---",
    ]
