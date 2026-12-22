"""The title block and the abstract."""

from __future__ import annotations

from paperkit import Context, opening, text

from facts import facts, span

TITLE = "Creep crack growth under varying load"
SUBTITLE = (
    "A general growth law for any load history, creep law and profile of ductility, and its use "
    "for a carburised layer of Type 316H steel"
)
DATE = "22 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    assert all(statement.proved for statement in paper.sources.statements.values())
    f = facts(paper)
    crowded = f.tests["against_deepest"]["crowded"]
    return [
        opening.notice(),
        "---",
        text(
            "**Abstract.** Creep cracks in service can grow under stresses that relax, through",
            "material whose ductility changes with depth, and beside other cracks. This",
            "paper derives a general model of such growth and applies it to a carburised layer",
            "on Type 316H steel. The growth rate is taken as $D (C^*)^q \\/ epsilon_f$. The",
            "load history and the depth then separate, and the history enters through one",
            "number, called the growth load. The general results are proved in Lean, a proof",
            "assistant, and $C^*$ is computed with finite elements. In a relaxation dwell the",
            "growth load has an upper bound that needs no creep law, only the start stress, the",
            "modulus, the elastic follow-up factor and the dwell length. A more ductile",
            "material at depth slows a crack and does not stop it. The share of a layer's",
            "ductility that is used up when a crack has crossed the layer does not depend on",
            "that ductility. Equal cracks closer than about eight times their depth have a",
            "$C^*$ that is set by their spacing and not by their depth. The model is compared",
            f"with {f.tests['count']} published interrupted tests. In the thicker layers the",
            "deepest cracks rise in a straight line with the growth load. A single crack in",
            "uniform material cannot do this. A brittle layer and close neighbours together",
            "explain it. The predicted depths are",
            f"{span([crowded[0]['least'], crowded[1]['most']])} times the measured ones, with a",
            "bulk ductility that was chosen from two published values after both had been",
            "tried. Because close cracks shield each other, growth measured on test pieces with",
            "many cracks can understate the growth of a single crack in a component.",
        ),
        text(
            "**Keywords:** creep crack growth; $C^*$; stress relaxation; elastic follow-up;",
            "multiple cracks; carburisation; Type 316H; formal proof; Lean 4.",
        ),
        "---",
    ]
