"""Appendix B: which Lean statements stand behind each numbered result."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    text,
)

from numbered import Numbered


def _entry(n: Numbered, key: str) -> str:
    """One numbered result and its Lean theorems."""
    theorems = ", ".join(f"{sid} `{name}`" for sid, name in n.theorem_names(key))
    return f"**{n.name(key)}.** {theorems}."


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. The Lean statements behind each result {#app:lean}",
        text(
            "The files are in the `lean` folder of this paper in the repository, which lists",
            "its papers by title. `Cylinder.lean` holds the relations at one radius and for",
            "given stresses, `Tube.lean` the steady state from the full equations, and",
            "`Rings.lean` the consequences for rings, a layer and the damage of the surface.",
            "`Example.lean` applies them to a graded tube, a plain tube and a tube of three",
            "rings that are written out.",
            "The hypothesis of `Tube.lean` and `Rings.lean` is the set of equations of @sec:model:",
            "equilibrium, the flow rule with Norton's law, no axial creep, and the two",
            "pressures. The definitions of von Mises stress and of Spindler's factor are",
            "those of Part I [@cakstins2026] and Part III [@cakstins2026c]. The exact Lean",
            "text of every statement is in `statements.md`, generated from the Lean sources",
            "with Lean's own report of the axioms each theorem depends on. The hypotheses in",
            "the Lean file are the authoritative ones.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
