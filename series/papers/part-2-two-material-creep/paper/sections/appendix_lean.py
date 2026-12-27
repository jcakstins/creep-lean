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
            "The list ties each numbered result of this paper to the Lean theorems that were",
            "machine-checked. The files are in the `lean` folder of this paper in the",
            "repository, which lists its papers by title. The theorems for two bars are in",
            "`TwoBar.lean`, `Approach.lean` and `Mirror.lean`, those for many bars in",
            "`Bars.lean` and `Energy.lean`, and those for a graded layer against a uniform one",
            "in `Graded.lean`. `Example.lean` applies them to structures that are written out.",
            "They build on the definitions of a dwell and the comparison",
            "principle of Part I [@cakstins2026]. The exact Lean text of every statement,",
            "with its hypotheses, is in `statements.md`. That file is generated from the Lean",
            "sources together with Lean's own report of the axioms each theorem depends on,",
            "and the script that typesets this paper stops if a statement cited here is",
            "missing from it, is not proved, or is cited by no result. The hypotheses in the",
            "Lean file are the authoritative ones.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
