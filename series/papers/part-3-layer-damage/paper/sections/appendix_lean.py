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
            "its papers by title: `Damage.lean` for the slices, `Service.lean` for a layer",
            "that hardens under load, `RoundBar.lean` for the round bar and `Example.lean` for",
            "structures to which the statements are applied. They build on the",
            "Lean developments of Part II [@cakstins2026b] and Part I [@cakstins2026]. The",
            "exact Lean text of every statement, with its hypotheses and the axioms it",
            "depends on, is in `statements.md`, generated from the Lean sources, and its",
            f"hypotheses are the authoritative ones. {n.name('service')} and",
            f"{n.name('stress-modified')} carry the two claims; the others are statements",
            "of the setting.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
