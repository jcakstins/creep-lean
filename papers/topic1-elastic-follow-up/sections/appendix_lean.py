"""Appendix B: which Lean statements stand behind each numbered result, and what the paper
derives by hand."""

from __future__ import annotations

from context import Context
from numbered import Numbered
from wording import bullets, text


def _entry(n: Numbered, key: str) -> str:
    """One numbered result: its Lean file, its Lean theorems and what is not in Lean."""
    theorems = ", ".join(f"{sid} `{name}`" for sid, name in n.theorem_names(key))
    files = ", ".join(f"`{file.rsplit('/', 1)[-1]}`" for file in n.files(key))
    lean = f"{files}: {theorems}." if theorems else "No Lean statement."
    by_hand = n.by_hand(key)
    return f"**{n.name(key)}.** {lean}" + (f" *Not in Lean:* {by_hand}" if by_hand else "")


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. The Lean statements behind each result {#app:lean}",
        text(
            "The list below ties each numbered result of this paper to the Lean theorems that",
            "were machine-checked, with the file that holds them and, where there is one, the",
            "step that is not in Lean. The files are in the directories `lean/CreepLean/ODE`",
            "(the comparison principle) and `lean/CreepLean/Topic1` of the repository. The",
            "exact Lean text of every statement, with its hypotheses, is in",
            "`docs/topic1-statements.md`. That file is generated from the Lean sources together",
            "with Lean's own report of the axioms each theorem depends on, and the script that",
            "typesets this paper stops if a statement cited here is missing from it, is not",
            "proved, or is cited by no result. The Lean statements are in places more general",
            "than the results as printed, and the hypotheses in the Lean file are the",
            "authoritative ones.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
