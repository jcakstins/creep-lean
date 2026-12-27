"""Put a paper together and write its PDF."""

from __future__ import annotations

import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType

import tabard as tb

from .numbered import Numbered
from .sources import Sources, load

KIT = Path(__file__).resolve().parent / "look"  # fonts, colours and page layouts
SERIES = "Machine-checked creep mechanics"


@dataclass(frozen=True)
class Context:
    """What every section of a paper is written from."""

    sources: Sources
    numbered: Numbered

    @property
    def results(self) -> dict:
        """The numerical results, as study.py wrote them."""
        return self.sources.results


def typeset(
    folder: Path,
    front: ModuleType,
    numbered: type[Numbered],
    body: Sequence[ModuleType],
    appendices: Sequence[ModuleType],
) -> None:
    """Typeset the paper in `folder` as `<folder name>.pdf`, with page images in paper/pages.
    A path given on the command line takes the PDF instead.

    `front` gives TITLE, SUBTITLE, DATE, AUTHORS and STATUS. Each module of `body` and
    `appendices` has a function `section(paper: Context) -> list` that returns the blocks to
    add. The references come between the two. The build stops if the layout has problems."""
    sources = load(folder)
    paper = Context(sources, numbered(sources.statements))
    report = tb.Report(
        front.TITLE,
        subtitle=front.SUBTITLE,
        date=f"Draft, {front.DATE}",
        brand=KIT,
        layout="paper",
        bibliography=folder / "paper" / "refs.bib",
        citation_style="ieee",
        section_numbers=True,
    )
    report.place(authors=front.AUTHORS, status=front.STATUS)
    for part in body:
        report.add(*part.section(paper))
    report.add(tb.references())
    for part in appendices:
        report.add(*part.section(paper))
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else folder / f"{folder.name}.pdf"
    save(report, target, folder / "paper" / "pages", "paper")


def save(report: tb.Report, pdf: Path, pages: Path, name: str) -> None:
    """Write the PDF and one image of each page, and stop if the layout has problems."""
    for stale in pages.glob(f"{name}-*.png"):  # a shorter paper must not keep old last pages
        stale.unlink()
    problems = report.save(pdf, pages / f"{name}.png")
    if problems:
        raise SystemExit("the layout has problems:\n" + "\n".join(str(p) for p in problems))
    print(f"wrote {pdf} and page images in {pages}")
