"""Put a paper together and write its PDF."""

from __future__ import annotations

import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType

import tabard as tb

from .numbered import Numbered
from .printed import printed
from .sources import Sources, load

KIT = Path(__file__).resolve().parent / "look"  # fonts, colours and page layouts


@dataclass(frozen=True)
class Context:
    """What every section of a paper is written from."""

    sources: Sources
    numbered: Numbered

    @property
    def results(self) -> dict:
        """The numerical results, as study.py wrote them."""
        return self.sources.results

    def claim(self, key: str, see: str = "") -> str:
        """A claim in the one wording that claims.toml gives it. `see` says where to read more:
        `paper.claim("bound", see="@eq:bound")` ends with "(@eq:bound)"."""
        claim = self.sources.claims[key]
        return f"{claim.removesuffix('.')} ({see})." if see else claim


def typeset(
    folder: Path,
    front: ModuleType,
    numbered: type[Numbered],
    body: Sequence[ModuleType],
    appendices: Sequence[ModuleType],
) -> None:
    """Typeset the paper in `folder` as `<folder name>.pdf`, with page images in paper/pages.
    A path given on the command line takes the PDF instead. With `--text` there, only the text is
    written, to printed.md.

    `front` gives TITLE, SUBTITLE, DATE, AUTHORS and STATUS. Each module of `body` and
    `appendices` has a function `section(paper: Context) -> list` that returns the blocks to
    add. The references come between the two. The build stops if the layout has problems."""
    only_text = sys.argv[1:] == ["--text"]
    sources = load(folder, checked=not only_text)
    paper = Context(sources, numbered(sources.statements))
    main = [block for part in body for block in part.section(paper)]
    after = [block for part in appendices for block in part.section(paper)]
    if only_text:
        number = sources.settings["number"]
        words = printed(front.TITLE, front.SUBTITLE, number, [*main, *after])
        (folder / "printed.md").write_text(words, encoding="utf-8")
        return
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
    report.add(*main, tb.references(), *after)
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
