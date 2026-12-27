"""Appendix A: which Lean statements stand behind each numbered result."""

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
        "## Appendix A. The Lean statements behind each result {#app:lean}",
        text(
            "The files are in the `lean` folder of this paper in the repository, which lists",
            "its papers by title. `CyclicDwell.lean` holds the dwell with follow-up, the slice",
            "against the bulk, and the rules of the cycle. `OneDwell.lean` derives @eq:follow",
            "from a structure in series and completes the comparison in one dwell.",
            "`PlasticCycle.lean` derives the cycle from the laws of perfect plasticity and",
            "combines it with the dwell. `Example.lean` applies every statement that has",
            "conditions to sections, slices and cycles that are written out in full. The",
            "definitions of creep law and dwell, the closed form of Norton relaxation",
            "(statement A4) and the proof that a dwell has one stress history (statement A1)",
            "are those of Part I [@cakstins2026]. The exact Lean text of every statement is in",
            "`statements.md`,",
            "generated from the Lean sources with Lean's own report of the axioms each theorem",
            "depends on. The hypotheses in the Lean file are the authoritative ones.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
