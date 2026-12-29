"""Write the supplementary material of the journal version, supplement.pdf.

    cd series/papers/part-1-elastic-follow-up/numerics
    PYTHONPATH=../paper uv run --locked --group paper --with python-docx==1.2.0 \\
        python ../../../journal/part-1/supplement.py

It is the technical paper in papers/part-1-elastic-follow-up without its abstract, introduction and
advice: the same sections, taken from there as they are. Nothing is copied, so nothing can differ.
Its results are numbered S1, S2 and so on, because the article has a Theorem 1 of its own.
"""

from __future__ import annotations

import tempfile
from pathlib import Path

import tabard as tb
from paperkit import KIT, Context, load, save, text

import numbered
from sections import (
    appendix_lean,
    appendix_proofs,
    appendix_study,
    claims,
    closing,
    front,
    model,
    statement,
)

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1] / "papers" / "part-1-elastic-follow-up"


class Numbered(numbered.Numbered):
    """The results of the paper, called S1, S2 and so on."""

    def name(self, key: str) -> str:
        kind, number = super().name(key).split()
        return f"{kind} S{number}"


def main() -> None:
    sources = load(PAPER)
    paper = Context(sources, Numbered(sources.statements))
    opening = text(
        "This document gives the results of the article with all their conditions, the proofs, the",
        "numerical study and the comparison with published tests. The results are numbered",
        "S1 to S18. All other numbers, of equations, tables, figures and references, are those of",
        "this document and not of the article. *This paper* and *this manuscript* mean this",
        "supplementary document. Two counts differ from the article. The 729 cases in which the",
        "damage bound was examined include 27 dwells of the base curve twice, so that 702 are",
        "different. The 216 cases in which the growth of the damage with the follow-up factor was",
        "examined include 144 with a primary load. The article gives the other 72, in 14 of which",
        "the damage increased more than in proportion.",
    )
    assert len(list(paper.numbered)) == 18, "the opening says how many results there are"
    body = [opening, *model.section(paper), *claims.section(paper)]
    body += [*closing._tests(paper), *closing._limits(paper), *statement.section(paper)]
    after = [
        block
        for appendix in (appendix_proofs, appendix_study, appendix_lean)
        for block in appendix.section(paper)
    ]
    report = tb.Report(
        "Supplementary material",
        subtitle="Conservative choice of creep law for a relaxation dwell with elastic follow-up",
        date=f"Draft, {front.DATE}",
        brand=KIT,
        layout="paper",
        bibliography=PAPER / "paper" / "refs.bib",
        citation_style="ieee",
        section_numbers=True,
    )
    report.place(authors=front.AUTHORS, status=front.STATUS)
    report.add(*body, tb.references(), *after)
    with tempfile.TemporaryDirectory() as pages:
        save(report, HERE / "supplement.pdf", Path(pages), "page")


if __name__ == "__main__":
    main()
