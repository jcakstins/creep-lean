"""Appendix A: which Lean statements stand behind each numbered result, and what the paper
derives without Lean."""

from __future__ import annotations

from paperkit import Context, bullets, text

from numbered import Numbered


def _entry(n: Numbered, key: str) -> str:
    """One numbered result: its Lean theorems and what is not in Lean."""
    theorems = ", ".join(f"{sid} `{name}`" for sid, name in n.theorem_names(key))
    by_hand = n.by_hand(key)
    return f"**{n.name(key)}.** {theorems}." + (f" *Note:* {by_hand}" if by_hand else "")


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix A. The Lean statements behind each result {#app:lean}",
        text(
            "The theorems are in the `lean` folder of this paper in the repository, which lists",
            "its papers by title. The exact Lean text of every statement is in `statements.md`,",
            "generated from the Lean sources with Lean's own report of the axioms each theorem",
            "depends on. The hypotheses in the Lean files are the authoritative ones. The equal",
            "areas of @fig:model are @eq:balance. Five things are not in Lean: the finite",
            "element results with the fit in @eq:limits, the argument that $C^*$ of close cracks",
            "is the energy of a strip, the limit walls for long cracks and with a layer, the",
            "critical depths of @fig:ending, and the comparison with tests.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
