"""Appendix A: the Lean statements of each numbered result, and what is derived without Lean."""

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
        "## Appendix A. Lean statements of the numbered results {#app:lean}",
        text(
            "The theorems are in the folder `lean/Part6` of this paper in the repository. The",
            "exact Lean text of every statement is given in `statements.md`, which is generated",
            "from the Lean sources with Lean's own report of the axioms on which each theorem",
            "depends. The hypotheses in the Lean files are authoritative. The equal areas of",
            "@fig:model are @eq:balance. Five items are not in Lean: the finite element results",
            "with the fit in @eq:limits, the argument that $C^*$ of closely spaced cracks is the",
            "energy of a strip, the limiting walls for long cracks and with a layer, the critical",
            "depths of @fig:ending, and the comparison with tests.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
