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
    lean = f"{theorems}." if theorems else "No Lean statement in this repository."
    by_hand = n.by_hand(key)
    return f"**{n.name(key)}.** {lean}" + (f" *Note:* {by_hand}" if by_hand else "")


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. The Lean statements behind each result {#app:lean}",
        text(
            "The list ties each numbered result of this paper to the Lean theorems that were",
            "machine-checked, and names every part that is not in Lean. The theorems for two",
            "bars are in the file `lean/TwoMaterialCreep/TwoBar.lean` of the repository and",
            "those for many bars in `lean/TwoMaterialCreep/Bars.lean` and those for a graded",
            "layer against a uniform one in `lean/TwoMaterialCreep/Graded.lean`. They build on",
            "the definitions of a dwell and the comparison principle of the earlier",
            "development [@cakstins2026], which the Lean project imports at a fixed commit.",
            "The exact Lean text of every statement, with its hypotheses, is in",
            "`docs/statements.md`. That file is generated from the Lean sources together with",
            "Lean's own report of the axioms each theorem depends on, and the script that",
            "typesets this paper stops if a statement cited here is missing from it, is not",
            "proved, or is cited by no result. The hypotheses in the Lean file are the",
            "authoritative ones.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
