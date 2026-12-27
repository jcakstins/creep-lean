"""The title block and the abstract."""

from __future__ import annotations

from paperkit import (
    SERIES,
    Context,
    opening,
    text,
)

from facts import facts, span, upper

TITLE = "Creep damage through a carburised layer"
SUBTITLE = (
    "A layer that forms under load, and what a uniform layer misstates at the surface, in a "
    "model of a layered test bar"
)
DATE = "27 December 2026"

AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part III of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed "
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
            "**Abstract.** A carburised test bar of Type 316H steel is modelled as slices",
            "that share one strain, the layer stronger in creep than the bulk. Two results",
            "were not found in the sources read. (1) A layer that hardens under load lags",
            "the section in creep strain, never leads it, by at",
            "most the elastic strain of the stress it gains. A layer that was hard before",
            "loading and starts above its steady-state stress has, at equal section strain,",
            "crept more: by at most the elastic strain of the stress by which it started",
            f"above the mean stress, which is at most {upper(max(f.more))}\u00a0% for the",
            "published layers. The bounds are proved in Lean for a layer that is uniform",
            "through its depth and hardens on any course; the size is computed from",
            "published tensile data. (2) If creep strength",
            "follows hardness, an assumption without direct support, a uniform layer",
            "understates the surface",
            f"stress by a factor of {span(f.surface_stress_factors)} and, for a published",
            "ductility that falls with stress, the surface damage rate by",
            f"{span(f.surface_factors)} (computed). A ductility profile read earlier from",
            "published crack depths is withdrawn. R5 itself was not available; either result",
            "may already be known.",
        ),
        text(
            "**Keywords:** creep damage; ductility exhaustion; carburisation; Type 316H;",
            "graded layer; formal proof; Lean 4.",
        ),
        "---",
    ]
