"""The supplement of an article: chapters of the technical papers as they are, in one document."""

from __future__ import annotations

import re
import tempfile
from pathlib import Path

import tabard as tb
from paperkit import KIT, count, save, text
from tabard.blocks import Equation, FigureBlock

from .part import SERIES, Taken, reference_key

COMMON = SERIES / "journal" / "common"
LETTERED = re.compile(r"## Appendix [A-Z]\b")


def blocks(title: str, opening: str, taken: list[Taken], chapters: dict[int, str]) -> list:
    """The whole supplement in order. `chapters` gives the title of each paper's chapter."""
    single = len(taken) == 1
    content: list = [_opening(title, opening, taken)]
    for one in taken:
        if not single:
            content.append(f"## {chapters[one.part]} {{#sec:p{one.part}}}")
            content.append(
                text(
                    f"This section is taken from the technical paper [@{reference_key(one.part)}].",
                    "*This paper* and *the present work* mean that paper.",
                )
            )
        content += one.chapter
    after = [block for block in content if isinstance(block, str) and LETTERED.match(block)]
    cut = content.index(after[0]) if after else len(content)
    return [*content[:cut], *_verification(taken), tb.references(), *content[cut:]]


def _opening(title: str, opening: str, taken: list[Taken]) -> str:
    results = sum(len(one.results) for one in taken)
    return text(
        f"This document belongs to the article *{title}*. It gives the results of the article with",
        "all their conditions, their proofs, and the studies and data that the article summarises.",
        opening,
        f"It states {count(results)} results. Their numbers begin with S, and the digits after it",
        "are those of the technical papers, so that numbers can be missing. All other numbers, of",
        "sections, equations, tables, figures and references, are those of this document and not",
        "of the article.",
    )


def _verification(taken: list[Taken]) -> list:
    words = (COMMON / "verification.md").read_text(encoding="utf-8").strip()
    versions = taken[-1].versions
    rows = [
        (
            f"{one.title} [@{reference_key(one.part)}]",
            one.statements,
            one.steps,
            one.tests,
            _short(one),
        )
        for one in taken
    ]
    return [
        "## Verification and use of artificial intelligence {#sec:checks}",
        words.format(**versions),
        tb.table(
            [[str(cell) for cell in row] for row in rows],
            columns=[
                "Technical paper",
                "Statements proved in Lean",
                "Steps of computer algebra",
                "Unit tests",
                "Commit of the sources",
            ],
            caption="Checks behind the technical papers from which this document is taken.",
            markdown=True,
            label="tbl:checks",
        ),
    ]


def _short(one: Taken) -> str:
    return f"`{one.commit[:12]}`" if one.commit and " " not in one.commit else str(one.commit)


def write(title: str, date: str, content: list, bibliography: Path, target: Path) -> None:
    report = tb.Report(
        "Supplementary material",
        subtitle=title,
        date=f"Draft, {date}",
        brand=KIT,
        layout="paper",
        bibliography=bibliography,
        citation_style="ieee",
        section_numbers=True,
    )
    report.place(authors="**Janis Cakstins**", status=f"Draft of {date}. Not peer reviewed.")
    report.add(*content)
    with tempfile.TemporaryDirectory() as pages:
        save(report, target, Path(pages), "page")


def size(content: list) -> dict[str, int]:
    words = " ".join(block for block in content if isinstance(block, str))
    return {
        "words": len(words.split()),
        "figures": sum(isinstance(block, FigureBlock) for block in content),
        "equations": sum(
            isinstance(block, Equation) and block.label is not None for block in content
        ),
    }
