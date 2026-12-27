"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

from facts import facts, span

TITLE = "Creep crack growth under varying load"
SUBTITLE = (
    "A general law for growth up to fracture, and its use for a carburised layer of Type 316H steel"
)
DATE = "27 December 2026"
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
            "checked the proofs. It did not check the assumptions, which are listed under Limits. "
            "The author has read this draft but has not compared its results with the Lean "
            "statements, and it needs review by a specialist.",
            kind="warning",
        ),
        "---",
        text(
            "**Abstract.** Creep cracks in service can grow under stresses that relax, through",
            "material whose ductility changes with depth, and beside other cracks. This paper",
            "derives a general model of such growth up to fracture and applies it to a carburised",
            "layer on Type 316H steel. The growth rate is taken as $D (C^*)^q \\/ epsilon_f$, and",
            "fracture is judged with the SINTAP/FITNET procedure. The general results are proved",
            "in Lean, a proof assistant, and $C^*$ is computed with finite elements. The load",
            "history enters the depth through one number, the growth load. The ductility is a",
            "variable: a lower bound on it gives an upper bound on the depth, whatever it depends",
            "on. The growth load of a relaxation dwell has an upper bound that needs no creep",
            "law. More ductile material at depth slows a crack and does not stop it. At the creep",
            "exponent of this steel, equal cracks closer than about eight times their depth have a",
            "$C^*$ that is set by their spacing. Once a crack has crossed a strong layer, the",
            "layer no longer adds to the limit load. While the crack is shallow",
            "against the wall, the layer raises the stress intensity factor by no more than",
            "a certain greater depth would, and a fracture assessment with bulk properties",
            "and this depth is safe. The toughness of the layer is not needed if the bulk can",
            "arrest a crack as deep as the layer. In a wall that cannot rotate and is no thicker",
            "than a limit set by the toughness, the proof stress and the geometry factor of the",
            "crack, the ligament collapses before the crack fractures, for cracks up to 0.8 of the",
            "wall. The model",
            f"is compared with {f.tests['count']} published interrupted tests. In the thicker",
            "layers the deepest cracks rise in a straight line with the growth load. A single",
            "crack in uniform material that starts far shallower than this line cannot do this,",
            "but a brittle layer and close neighbours together explain it. With the growth",
            "constants of the literature, and cracks that start with the test, the depths imply a",
            "bulk ductility of at least",
            f"{sig(100 * f.least_implied(), 2)} %.",
            "With a measured value of",
            f"{100 * f.results['ductility']['bulk']:.0f} % the predicted depths are",
            f"{span([crowded[0]['least'], crowded[1]['most']])} times the measured ones.",
            "Because close cracks shield each other, growth measured on test pieces with",
            "many cracks can understate the growth of a single crack in a component.",
        ),
        text(
            "**Keywords:** creep crack growth; $C^*$; stress relaxation; elastic follow-up;",
            "multiple cracks; carburisation; Type 316H; fracture; formal proof; Lean 4.",
        ),
        "---",
    ]
