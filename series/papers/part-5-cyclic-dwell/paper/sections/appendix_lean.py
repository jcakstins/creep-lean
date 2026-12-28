"""Appendix A: the Lean statements of each numbered result."""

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
        "## Appendix A. Lean statements of the numbered results {#app:lean}",
        text(
            "The files are in the folder `lean/Part5` of this paper in the repository.",
            "`CyclicDwell.lean` contains the dwell with follow-up, the comparison of slice and",
            "bulk, and the rules of the cycle. `OneDwell.lean` derives @eq:follow from a structure",
            "in series and completes the comparison for one dwell. `PlasticCycle.lean` derives the",
            "cycle from the laws of perfect plasticity and combines it with the dwell.",
            "`Example.lean` applies every statement that has conditions on functions or for all",
            "times to sections, slices and cycles that are written out in full.",
        ),
        text(
            "The definitions of creep law and dwell, the closed form of Norton relaxation",
            "(statement A4) and the proof that a dwell has a unique stress history (statement A1)",
            "are those of [@cakstins2026]. The exact Lean text of every statement, with its",
            "hypotheses, is given in `statements.md`, which is generated from the Lean sources",
            "with Lean's own report of the axioms on which each theorem depends. Those hypotheses",
            "are authoritative.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
