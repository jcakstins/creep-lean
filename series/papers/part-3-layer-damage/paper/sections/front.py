"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    text,
)

from facts import facts, span, upper

TITLE = "Creep damage through a carburised layer"
SUBTITLE = (
    "Layer formation under load and graded creep strength in uniaxial specimens of Type 316H "
    "stainless steel"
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
            "**Abstract.** In the UK's advanced gas-cooled reactors, Type 316H stainless steel",
            "boiler components are carburised by the carbon dioxide coolant while they carry",
            "service loads. Material data are obtained from specimens carburised before loading,",
            "and the simplest treatment assumes a uniform layer. Both simplifications are",
            "quantified for a uniaxial specimen under constant load, modelled as parallel slices",
            "with a common strain, one elastic modulus and Norton creep with one exponent.",
            "First, a uniform layer formed in a section loaded while homogeneous, with a creep",
            "strength between that of the bulk and its final value, does not exceed the section",
            "in creep strain and lags it by at most the elastic strain of the stress gained. The",
            "same fully formed layer, if present before loading in an equal section under the",
            "same load and starting above its steady-state stress, has the higher creep strain",
            "at equal section strain, by at most the elastic strain of the excess of its initial",
            f"stress over the mean stress (at most {upper(max(f.more))}\u00a0% for the published",
            "layers of one cast at 200 to 296 MPa). For given initial stresses the higher",
            "modulus of carburised steel reduces both differences. Second, if creep strength is",
            "proportional to hardness, an assumption without direct support, a uniform layer",
            "with the mean creep strength of the graded layer is non-conservative for the stress",
            "at the surface in the steady state. For three assumed hardness profiles it",
            "underestimates the steady-state stress at the surface of the four published layers",
            f"by a factor of {span(f.surface_stress_factors)} and, for a published ductility that",
            "decreases with stress, the steady-state damage rate there by",
            f"{span(f.surface_factors)}. Bounds and ratios are proved in Lean 4; magnitudes are",
            "computed. The ductility profile of an earlier draft is withdrawn. R5 was not",
            "available, and either result may already be known.",
        ),
        text(
            "**Keywords:** creep damage; ductility exhaustion; carburisation; Type 316H",
            "stainless steel; stress redistribution; graded layer; formal proof; Lean 4.",
        ),
        "---",
    ]
