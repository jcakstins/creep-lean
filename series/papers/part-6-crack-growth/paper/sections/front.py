"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text

TITLE = "Creep crack growth under varying load"
SUBTITLE = (
    "General crack growth law up to fracture and application to a carburised layer of "
    "Type 316H steel"
)
DATE = "28 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    assert all(statement.proved for statement in paper.sources.statements.values())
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
            "**Abstract.** In the UK's advanced gas-cooled reactors, Type 316H stainless steel",
            "boiler components are carburised by the coolant. Creep cracks in them can grow under",
            "relaxing stresses, through material of varying ductility and in the vicinity of other",
            "cracks, whereas growth laws are mostly derived from single cracks in one material",
            "under steady load. A general model of growth up to fracture is derived and applied to",
            "a carburised layer. The growth rate is taken as $D (C^*)^q \\/ epsilon_f$, with the",
            "crack-tip parameter $C^*$ from finite element analysis, the creep ductility",
            "$epsilon_f$ and constants $D$ and $q$, and fracture is assessed with the",
            "SINTAP/FITNET procedure. For this growth law it is proved in Lean 4 that, if the",
            "ductility and the driving length depend on depth only, the depth reached from a given",
            "initial depth depends on the load history through a single scalar, the growth load.",
            "Further theorems give a bound on the growth load of a relaxing dwell without a",
            "primary load, the wall thickness up to which the ligament of a homogeneous wall that",
            "is restrained against rotation and free of residual and thermal stress yields before",
            "fracture, and conditions under which a fracture assessment with bulk properties is",
            "conservative for a crack that has penetrated a layer of higher strength.",
            paper.claim("spacing"),
            paper.claim("abstract-tests"),
        ),
        text(
            "**Keywords:** creep crack growth; $C^*$; stress relaxation; elastic follow-up;",
            "multiple cracks; carburisation; Type 316H stainless steel; fracture; formal proof;",
            "Lean 4.",
        ),
        "---",
    ]
