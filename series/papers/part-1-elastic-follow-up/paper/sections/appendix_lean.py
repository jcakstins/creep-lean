"""Appendix C: which Lean statements stand behind each numbered result."""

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
        "## Appendix C. The Lean statements behind each result {#app:lean}",
        text(
            "The list ties each numbered result to the Lean theorems that were",
            "machine-checked and the files that hold them. The files are in the `lean` folder",
            "of this paper in the repository, which lists its papers by title. The exact Lean",
            "text of every statement is in `statements.md`, which is generated from the Lean",
            "sources together with Lean's own report of the axioms each theorem depends on.",
            "The script that typesets this paper stops if a statement cited here is missing",
            "from that file, is not proved, or is cited by no result. The Lean statements",
            "are in places more general than the results as printed, and the hypotheses in",
            "the Lean file are the authoritative ones.",
        ),
        bullets(*(_entry(n, result.key) for result in n)),
    ]
