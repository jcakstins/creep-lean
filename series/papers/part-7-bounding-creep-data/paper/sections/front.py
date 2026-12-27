"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import SERIES, Context, sig, text

from facts import BENDS, FLANK, STRAIGHT, facts, percent, span

TITLE = "When is bounding creep data safe?"
SUBTITLE = (
    "Bounds on the creep strain and the creep damage of every material in a scatter band, proved "
    "for any body and any finite element model, with an application to carburised Type 316H steel"
)
DATE = "27 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part VII of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed and not "
    "submitted anywhere."
)


def section(paper: Context) -> list:
    assert all(statement.proved for statement in paper.sources.statements.values())
    f = facts(paper)
    low, high = 100 * min(f.shares_that_matter[BENDS]), 100 * max(f.shares_that_matter[STRAIGHT])
    return [
        tb.note(
            "**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
            "code and the text of this paper under the author's direction. A computer program "
            "checked the proofs. It did not check the assumptions, which are listed under Limits. "
            "The author has not yet reviewed this draft, and it needs review by a specialist.",
            kind="warning",
        ),
        "---",
        text(
            "**Abstract.** Creep rates of one steel can differ by a factor of ten from test to",
            "test. A common way to allow for this is to run a structure once with the slowest and",
            "once with the fastest data, and to trust that the truth lies between. We ask when",
            "that is safe. For a structure with one displacement, such as bars in parallel, a",
            "shaft or a long tube, it is: the two runs bound every material whose creep rate stays",
            "in the band. We prove that no other structure has this property. In a section that",
            "can bend, a slower material can creep more. For all other structures we give a bound",
            "of another kind. It needs one run of the model, with any material, and one number at",
            "each integration point that says how far that run is from the band. It bounds a",
            "displacement, a mean strain or the mean creep damage of a region for every material",
            "in the band, in any finite element model with small strains, linear elasticity and",
            "von Mises creep. We derive it from equilibrium by the weak form, for a body without a",
            "mesh, and put creep damage into a weak form of its own. The bound also covers real",
            "loads: start-ups and shut-downs, thermal stress, an unknown residual stress, and",
            "metal that yields and hardens in every cycle. A stress that no load balances can",
            "only spend the elastic energy that it stores, whatever the creep law, so scatter in",
            "creep matters much less for it. All theorems are proved in Lean. The bound is",
            "computed for a section, a plate with a hole, a steam pipe and a boiler tube with",
            "branches, checked with the finite element program CalculiX, and the error of the mesh",
            "is measured. The band itself is compared with published tests of tubes and of",
            "relaxation. As an application we take a carburised layer on Type 316H steel whose",
            "creep rate is known from one test",
            f"only, and leave this rate open by a factor of nearly {f.layer_width}. In a wall that",
            f"can bend, the usual estimate with the fastest data then falls {span(f.wall_missed)}",
            "% short of a material in the band. The bound is at most",
            f"{percent(max(f.wall_excess))} % above such a material. Last, we ask from which share",
            "of the area such a layer matters. By a rule that we prove, and published tests of",
            "carburised bars, it changes the creep of the metal below by 10 % once it takes",
            f"between {low:.1f} and {high:.1f} % of the area. The layer itself, which breaks at a",
            "smaller strain, is damaged more than plain metal at any small share. In a boiler tube",
            "with branches under steady pressure the bound on the mean creep damage of the layer,",
            f"where its stress is highest, is {sig(f.tube_bounds[FLANK]['bound'], 2)} after",
            "250 000 hours, for every creep rate in the band.",
        ),
        text(
            "**Keywords:** creep; scatter; bounds; finite elements; creep damage; ductility",
            "exhaustion; carburisation; Type 316H; formal proof; Lean 4.",
        ),
        "---",
    ]
