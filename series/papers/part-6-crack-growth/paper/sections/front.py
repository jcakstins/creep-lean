"""The title block and the abstract."""

from __future__ import annotations

from paperkit import SERIES, Context, opening, sig, text

from facts import facts, span

TITLE = "Creep crack growth under varying load"
SUBTITLE = (
    "A general growth law for any load history, creep law and profile of ductility, and its use "
    "for a carburised layer of Type 316H steel"
)
DATE = "22 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part VI of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed and not "
    "submitted anywhere."
)


def section(paper: Context) -> list:
    assert all(statement.proved for statement in paper.sources.statements.values())
    f = facts(paper)
    crowded = f.tests["against_deepest"]["crowded"]
    line, base = f.tests["line"]["thick"], f.tests["baseline_scatter"]
    return [
        opening.notice(),
        "---",
        text(
            "**Abstract.** A creep crack is taken to grow at the rate $D (C^*)^q \\/ epsilon_f$.",
            "The load may change with time, the material with depth, and other cracks may be",
            "near. The load history and the depth then separate: the depth depends on the",
            "history only through one number, called the growth load here. Three results that",
            "follow, all proved in Lean, were not found in the sources read. First, the growth",
            "load of a relaxation dwell has a bound that needs no creep law, only the start",
            "stress, the elastic modulus, the follow-up factor and the dwell length. Second, a",
            "more ductile material at depth slows a crack and does not stop it. Third, the creep",
            "strain at which a crack has crossed a layer, as a fraction of the layer's",
            "ductility, does not depend on that ductility. Finite elements give $C^*$ where no",
            "closed form is at hand. For equal cracks closer than about eight times their depth",
            "it is set by the spacing and not by the depth. The law is compared with the deepest",
            f"cracks of {f.tests['count']} published interrupted tests on carburised Type 316H.",
            "For the thicker layers these depths rise in a straight line with the growth load,",
            f"from {sig(line['start'], 2)} mm. A single crack in uniform material that starts",
            "shallow cannot do that. A brittle layer and close neighbours together can. The",
            f"predicted depths are then {span([crowded[0]['least'], crowded[1]['most']])} times",
            f"the measured ones, with a scatter factor of {sig(crowded[0]['scatter'], 2)} to",
            f"{sig(crowded[1]['scatter'], 2)}, against {sig(base['layer_depth'], 2)} for a fixed",
            "multiple of the layer depth. No constant was fitted, but the ductility of the bulk",
            "was chosen between two published values after both had been tried. R5 and R6 were not",
            "available, so any of this may already be known.",
        ),
        text(
            "**Keywords:** creep crack growth; $C^*$; stress relaxation; elastic follow-up;",
            "multiple cracks; carburisation; Type 316H; formal proof; Lean 4.",
        ),
        "---",
    ]
