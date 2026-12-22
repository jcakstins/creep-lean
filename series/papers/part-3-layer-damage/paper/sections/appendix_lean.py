"""Appendix B: which Lean statements stand behind each numbered result, and what the paper
derives without Lean."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    text,
)

from numbered import Numbered


def _entry(n: Numbered, key: str) -> str:
    """One numbered result: its Lean theorems and what is not in Lean."""
    theorems = ", ".join(f"{sid} `{name}`" for sid, name in n.theorem_names(key))
    lean = f"{theorems}." if theorems else "No Lean statement of its own."
    by_hand = n.by_hand(key)
    return f"**{n.name(key)}.** {lean}" + (f" *Note:* {by_hand}" if by_hand else "")


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. The Lean statements behind each result {#app:lean}",
        text(
            "The theorems of this part are in `Damage.lean` and `RoundBar.lean` of",
            "`lean/TwoMaterialCreep/` in the repository, on top of the Lean developments of",
            "Part II [@cakstins2026b] and Part I [@cakstins2026]. The exact Lean text of",
            "every statement, with its hypotheses and the axioms it depends on, is in",
            "`docs/statements.md`, generated from the Lean sources, and its hypotheses are",
            f"the authoritative ones. {n.name('service')} and",
            f"{n.name('stress-modified')} carry the two claims; the others are statements",
            "of the setting.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
