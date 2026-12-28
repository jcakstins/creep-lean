"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

from facts import facts, span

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
    f = facts(paper)
    crowded = f.tests["against_deepest"]["crowded"]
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
            "**Abstract.** In the UK's advanced gas-cooled reactors, Type 316H stainless steel",
            "boiler components are carburised by the coolant. Creep cracks in them can grow under",
            "relaxing stresses, through material of varying ductility and in the vicinity of other",
            "cracks, whereas growth laws are mostly derived from single cracks in one material",
            "under steady load. A general model of growth up to fracture is derived and applied to",
            "a carburised layer. The growth rate is taken as $D (C^*)^q \\/ epsilon_f$, with $C^*$",
            "from finite element analysis, and fracture is assessed with the SINTAP/FITNET",
            "procedure. The general results are proved in the Lean 4 proof assistant. The load",
            "history affects the depth through a single scalar, the growth load. A lower bound on",
            "the ductility gives an upper bound on the depth, irrespective of the variables that",
            "determine the ductility. For a constant follow-up factor and a stress that remains",
            "tensile, the growth load of a relaxation dwell has an upper bound independent of the",
            "creep law. More ductile material at depth slows a crack but does not arrest it. At",
            "the creep exponent of this steel, the $C^*$ of equal cracks closer than about eight",
            "times their depth is governed by their spacing. A layer of higher strength that a",
            "crack has penetrated no longer contributes to the limit load. If the crack is shallow",
            "relative to the wall and the additional stress of the layer does not increase with",
            "depth, a fracture assessment with bulk properties and a defined greater depth is",
            "conservative. In a wall restrained against rotation and no thicker than a limit set",
            "by toughness, proof stress and crack geometry factor, the ligament collapses before",
            "the crack fractures, for cracks up to 0.8 of the wall thickness. In the thicker",
            f"layers of {f.tests['count']} published interrupted tests, the depth of the deepest",
            "cracks increases linearly with the growth load. A single crack in uniform material",
            "that starts far shallower than this line cannot show this behaviour, whereas a",
            "brittle layer and closely spaced cracks together explain it. With published growth",
            "constants, and cracks that start with the test, the depths imply a bulk ductility of",
            f"at least {sig(100 * f.least_implied(), 2)} %. With a measured value of",
            f"{100 * f.results['ductility']['bulk']:.0f} % the predicted depths are",
            f"{span([crowded[0]['least'], crowded[1]['most']])} times the measured ones. Growth",
            "measured on specimens with many cracks, which shield each other, can underestimate",
            "that of a single crack in a component.",
        ),
        text(
            "**Keywords:** creep crack growth; $C^*$; stress relaxation; elastic follow-up;",
            "multiple cracks; carburisation; Type 316H stainless steel; fracture; formal proof;",
            "Lean 4.",
        ),
        "---",
    ]
