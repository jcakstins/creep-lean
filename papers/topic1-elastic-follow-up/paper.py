"""Typeset the Topic 1 paper.

    python paper.py    # writes paper.pdf, and pages/paper-NN.png to look at, next to this file

Nothing is computed here, and no number is typed into the text. sources.py says where every
fact comes from; numbered.py holds the list of theorems and ties each to its Lean statements;
sections/ holds the text, one module per section; figures.py and tables.py draw from the
stored results. To change a number, change its source and rebuild.
"""

from __future__ import annotations

import tabard as tb

import sources
from context import Context
from numbered import Numbered
from sections import (
    appendix_lean,
    appendix_proofs,
    assessment,
    background,
    conclusions,
    existing_rules,
    experiments,
    front,
    introduction,
    limitations,
    model,
    new_results,
    numerical_study,
    statement,
)

# In reading order. The statement on AI use closes the body, just before the references.
BODY = (
    front,
    introduction,
    background,
    model,
    existing_rules,
    new_results,
    numerical_study,
    experiments,
    assessment,
    limitations,
    conclusions,
    statement,
)
APPENDICES = (appendix_proofs, appendix_lean)


def build() -> tb.Report:
    loaded = sources.load()
    paper = Context(loaded, Numbered(loaded.statements))
    report = tb.Report(
        front.TITLE,
        subtitle=front.SUBTITLE,
        date=f"Private draft, {front.DATE}",
        brand=sources.KIT,
        layout="paper",
        bibliography=sources.HERE / "refs.bib",
        citation_style="ieee",
        section_numbers=True,
    )
    report.place(authors=front.AUTHORS, status=front.STATUS)
    for part in BODY:
        report.add(*part.section(paper))
    report.add(tb.references())
    for part in APPENDICES:
        report.add(*part.section(paper))
    return report


if __name__ == "__main__":
    pages = sources.HERE / "pages"
    for stale in pages.glob("paper-*.png"):  # a shorter paper must not keep old last pages
        stale.unlink()
    problems = build().save(sources.HERE / "paper.pdf", pages / "paper.png")
    if problems:
        raise SystemExit("the layout has problems:\n" + "\n".join(str(p) for p in problems))
    print(f"wrote {sources.HERE / 'paper.pdf'} and page images in {pages}")
