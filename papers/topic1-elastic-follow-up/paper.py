"""Typeset the Topic 1 paper.

    python paper.py    # writes part-1-elastic-follow-up.pdf and pages/paper-NN.png here

Nothing is computed here, and no number is typed into the text. sources.py says where every
fact comes from; numbered.py holds the list of theorems, says which set the scene and which
are new, and ties each to its Lean statements; sections/ holds the text, one module per
section; figures.py and tables.py draw from the stored results. To change a number, change
its source and rebuild.
"""

from __future__ import annotations

import sys

import tabard as tb

import sources
from context import Context
from numbered import Numbered

# The opening on method is the same in every paper of the series.
sys.path.insert(0, str(sources.HERE.parent / "method"))
import opening

from sections import (
    appendix_lean,
    appendix_proofs,
    appendix_study,
    claims,
    closing,
    front,
    introduction,
    model,
    statement,
)

# In reading order: what is claimed and what is known, the model, the claims with their
# sizes, what published tests say, what the claims would change in an assessment, and the
# limits. The statement on AI use closes the body, just before the references. Appendix A
# holds the known results in brief and the proofs of the claims; Appendix B the numerical
# study and the published tests; Appendix C ties every result to its Lean statements.
BODY = (
    front,
    opening,
    introduction,
    model,
    claims,
    closing,
    statement,
)
APPENDICES = (appendix_proofs, appendix_study, appendix_lean)


def build() -> tb.Report:
    loaded = sources.load()
    paper = Context(loaded, Numbered(loaded.statements))
    report = tb.Report(
        front.TITLE,
        subtitle=front.SUBTITLE,
        date=f"Draft, {front.DATE}",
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
    problems = build().save(sources.HERE / sources.PAPER_PDF, pages / "paper.png")
    if problems:
        raise SystemExit("the layout has problems:\n" + "\n".join(str(p) for p in problems))
    print(f"wrote {sources.HERE / sources.PAPER_PDF} and page images in {pages}")
