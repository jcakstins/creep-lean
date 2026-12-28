"""Appendix B: the Lean statements of each numbered result."""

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
        "## Appendix B. Lean statements of the numbered results {#app:lean}",
        text(
            "The files are in the `lean` folder of this paper in the repository, which lists",
            "its papers by title: `Damage.lean` for the slices, `Service.lean` for a layer",
            "formed under load, `RoundBar.lean` for the round bar and `Example.lean` for",
            "structures to which the statements are applied. They extend the Lean developments",
            "of [@cakstins2026b] and [@cakstins2026]. The Lean text of every statement, with its",
            "hypotheses and the axioms on which it depends, is given in `statements.md`, which is",
            "generated from the Lean sources. Those hypotheses are authoritative.",
            f"{n.name('service')} and {n.name('stress-modified')} are the two contributions of the",
            "paper; the others are preliminary results.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
