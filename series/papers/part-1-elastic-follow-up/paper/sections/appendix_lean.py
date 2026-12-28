"""Appendix C: the Lean statements of each numbered result."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    text,
)

from numbered import Numbered


def _entry(n: Numbered, key: str) -> str:
    """One numbered result: its Lean files, its Lean theorems and a note if it has one."""
    theorems = ", ".join(f"{sid} `{name}`" for sid, name in n.theorem_names(key))
    files = ", ".join(f"`{file.rsplit('/', 1)[-1]}`" for file in n.files(key))
    note = n.by_hand(key)
    return f"**{n.name(key)}.** {files}: {theorems}." + (f" *Note:* {note}" if note else "")


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix C. Lean statements of the numbered results {#app:lean}",
        text(
            "The list relates each numbered result to the Lean theorems that were machine-checked",
            "and to the files that contain them. The files are in the folder `lean/Part1` of this",
            "paper in the repository. The exact Lean text of every statement is given in",
            "`statements.md`, which is generated from the Lean sources together with Lean's own",
            "report of the axioms on which each theorem depends. The program that typesets this",
            "paper stops if a statement cited here is missing from that file or is not proved, or",
            "if a statement of the file is cited by no result. The Lean statements are in places",
            "more general than the results as printed, and the hypotheses in the Lean files are",
            "authoritative.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
