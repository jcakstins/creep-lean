"""Formulas and tables of the technical papers, as pandoc reads them. The papers write their
formulas for Typst. Word takes TeX."""

from __future__ import annotations

import re
import subprocess
from collections.abc import Iterable, Mapping, Sequence


def to_tex(formulas: Sequence[str]) -> dict[str, str]:
    """Each formula, which is written for Typst, as TeX."""
    if not formulas:
        return {}
    made = subprocess.run(
        ["pandoc", "--from=typst", "--to=markdown", "--wrap=none"],
        input="\n\n".join(f"$ {formula} $" for formula in formulas),
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    found = [piece.strip() for piece in re.findall(r"\$\$(.+?)\$\$", made, re.S)]
    if len(found) != len(formulas):
        raise SystemExit(f"pandoc read {len(found)} of {len(formulas)} formulas")
    tidy = [
        re.sub(r"(\\text\{[^}]*?)\s+\}", r"\1}", tex)
        .replace(r"\overset{\cdot}", r"\dot")
        .replace(r"\underset{¯}", r"\overline")  # pandoc reads the bar of Typst as one below
        for tex in found
    ]
    return dict(zip(formulas, tidy, strict=True))


def pipe_table(
    columns: Sequence[str],
    rows: Iterable[Sequence[object]],
    widths: Sequence[int],
    references: Mapping[str, str] | None = None,
) -> str:
    """A table for pandoc. Cells of a technical paper keep their formulas, which become TeX.

    `widths` are the shares of the columns in the width of the page. `references` says what stands
    in place of a reference to the technical paper, such as {"@eq:rccmr": "the RCC-MR law"}."""
    rows = [tuple(row) for row in rows]
    if any(len(row) != len(columns) for row in (widths, *rows)):
        raise SystemExit(f"every row and the widths have {len(columns)} entries: {columns}")
    formulas = [
        run.text
        for row in rows
        for cell in row
        for run in getattr(cell, "runs", ()) or ()
        if run.math
    ]
    tex = to_tex(list(dict.fromkeys(formulas)))

    def words(cell: object) -> str:
        return "".join(_words(run) for run in getattr(cell, "runs", None) or ()) or str(cell)

    def _words(run) -> str:
        if run.math:
            return f"${tex[run.text]}$"
        if run.ref is None:
            return run.text
        if run.text in (references or {}):
            return references[run.text]
        if run.text.startswith("[@"):
            return run.text
        raise SystemExit(f"say in `references` what stands for {run.text} in this table")

    rule = "|" + "|".join(":" + "-" * width for width in widths) + "|"
    lines = ["| " + " | ".join(map(words, row)) + " |" for row in (columns, *rows)]
    return "\n".join([lines[0], rule, *lines[1:]])
