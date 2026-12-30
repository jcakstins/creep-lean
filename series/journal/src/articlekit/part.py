"""What an article takes from one technical paper, and the paper's chapter of the supplement.

The technical papers give their modules the same names (`figures`, `facts`, `sections`). So the
modules of one paper are forgotten before the next one is read.
"""

from __future__ import annotations

import importlib
import importlib.util
import re
import sys
from collections.abc import Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, replace
from pathlib import Path
from types import ModuleType

import tabard as tb
from paperkit import Context, Result, load
from tabard import blocks as tabard_blocks

from . import figures

SERIES = Path(__file__).resolve().parents[3]
HEADING = re.compile(r"(#+)\s+(.+?)\s*(?:\{#([\w:-]+)\})?\s*(?:\n|$)")
REFERENCE = re.compile(r"@((?:sec|eq|fig|tbl):\w(?:[\w-]*\w)?)")
APPENDIX = re.compile(r"Appendix ([A-Z])\b(?! of )")
IN_TEXT = {"sec": "Section {}", "eq": "Eq. ({})", "fig": "Fig. {}", "tbl": "Table {}"}


@dataclass(frozen=True)
class Chapter:
    """What the supplement takes from one technical paper."""

    part: int
    title: str
    sections: tuple[str, ...]  # modules of the paper's sections/, in the order wanted
    without: tuple[str, ...] = ()  # headings left out with all below them, and figures and tables


@dataclass(frozen=True)
class Taken:
    """What one technical paper gives to an article."""

    part: int
    title: str
    numbers: dict[str, str]
    tables: dict[str, str]
    formulas: dict[str, str]  # label: source, written for Typst
    restated: dict[str, str]  # label: TeX, for the equations that the article writes otherwise
    drawn: tuple[str, ...]
    chapter: list
    results: dict[str, str]  # key: name in the supplement, for the results that it states
    statements: int
    steps: int | str
    tests: int | str
    versions: dict[str, str]
    commit: str | None


@dataclass
class _Naming:
    """How a chapter calls the results of its paper, and which of them it states."""

    prefix: str
    stated: set[str] | None = None  # None until the chapter is put together


@contextmanager
def _modules_of(paper_folder: Path) -> Iterator[None]:
    """Import the modules of one technical paper by their names, and forget them at the end."""
    place = str(paper_folder / "paper")
    sys.path.insert(0, place)
    try:
        yield
    finally:
        sys.path.remove(place)
        for name, module in list(sys.modules.items()):
            if (getattr(module, "__file__", None) or "").startswith(place + "/"):
                del sys.modules[name]


def folder_of(part: int) -> Path:
    (found,) = (SERIES / "papers").glob(f"part-{part}-*")
    return found


def reference_key(part: int) -> str:
    """The name of a technical paper in the lists of references: cakstins2026, cakstins2026b, ..."""
    return "cakstins2026" + ("" if part == 1 else chr(ord("a") + part - 1))


def take(
    part: int, article: Path, chapter: Chapter | None, place: int | None, checked: bool
) -> Taken:
    """Read technical paper `part` for the article in the folder `article`.

    `place` is the number of its chapter in the supplement, or None if the supplement has only this
    one. `checked` runs the paper's derivations and tests, which takes minutes."""
    with _modules_of(folder_of(part)):
        return _take(folder_of(part), part, article, chapter, place, checked)


def _take(
    paper_folder: Path,
    part: int,
    article: Path,
    chapter: Chapter | None,
    place: int | None,
    checked: bool,
) -> Taken:
    numbered = importlib.import_module("numbered")
    whole = importlib.import_module("paper")
    front = importlib.import_module("sections.front")
    naming = _Naming(_prefix(place))
    sources = load(paper_folder, checked=checked)
    paper = Context(sources, _named(numbered.Numbered, naming)(sources.statements))
    sections = {
        module.__name__.split(".")[-1]: module for module in (*whole.BODY, *whole.APPENDICES)
    }
    made = {
        name: _pieces(m.section(paper)) for name, m in sections.items() if name != "appendix_lean"
    }
    results: dict[str, str] = {}
    if chapter:
        if unknown := set(chapter.sections) - set(sections):
            raise SystemExit(f"Part {part} has no section {unknown}. It has {', '.join(sections)}")
        text = _words(_kept(_chosen(made, chapter), (), part))
        names = {key: paper.numbered.name(key) for key in paper.numbered.originals()}
        results = {
            key: name
            for key, name in names.items()
            if re.search(rf"\*\*{re.escape(name)}(?:\*\*)? \(", text)
        }
        naming.stated = set(results)
    made["appendix_lean"] = _pieces(sections["appendix_lean"].section(paper))
    in_order = [block for name in sections for block in made[name]]
    own = _load_own(article, part)
    numbers = own.numbers(paper) if hasattr(own, "numbers") else {}
    _in_print(numbers, getattr(own, "NEW", {}), paper_folder, article)
    drawn = own.figures(paper) if hasattr(own, "figures") else {}
    for name, figure in drawn.items():
        figures.check_without_colour(figure[0] if isinstance(figure, tuple) else figure)
        figures.save(name, figure, article / "artwork")
    return Taken(
        part=part,
        title=front.TITLE,
        numbers=numbers,
        tables=own.tables(paper) if hasattr(own, "tables") else {},
        formulas={
            block.label: block.source
            for block in in_order
            if isinstance(block, tabard_blocks.Equation) and block.label
        },
        restated=dict(getattr(own, "EQUATIONS", {})),
        drawn=tuple(drawn),
        chapter=_chapter(paper, made, chapter, place, in_order, results) if chapter else [],
        results=results,
        statements=len(sources.statements),
        steps=sources.steps,
        tests=sources.tests,
        versions=sources.versions,
        commit=sources.repository.commit,
    )


def _load_own(article: Path, part: int) -> ModuleType:
    """The article's own module for this paper, part_N.py."""
    path = article / f"part_{part}.py"
    if not path.exists():
        raise SystemExit(f"{path} is missing. It may hold only a docstring")
    spec = importlib.util.spec_from_file_location(f"article_part_{part}", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _in_print(numbers: dict[str, str], new: dict[str, str], folder: Path, article: Path) -> None:
    """Stop if a number does not stand in the printed text of the technical paper and `NEW` does not
    say why, or if `NEW` names one that does not exist."""
    printed = (folder / "printed.md").read_text(encoding="utf-8")
    problems = [
        f"{name} = {value} is not in {folder.name}/printed.md, and NEW does not name it"
        for name, value in numbers.items()
        if name not in new and not re.search(rf"(?<![\d.]){re.escape(value)}(?![\d]|\.\d)", printed)
    ]
    problems += [
        f"NEW names {name}, which numbers() does not return" for name in new if name not in numbers
    ]
    if problems:
        raise SystemExit(f"{article.name}: " + "; ".join(problems))


# ------------------------------------------------------------------------- names of the results


def _named(base: type, naming: _Naming) -> type:
    """The numbered results of a paper under the names that they have in the supplement."""

    class Numbered(base):
        def name(self, key: str) -> str:
            kind, number = super().name(key).split()
            return f"{kind} {naming.prefix}{number}"

        def number(self, key: str) -> str:
            return f"{naming.prefix}{super().number(key)}"

        def originals(self) -> dict[str, str]:
            """Every result by its key, with its name in the technical paper."""
            return {result.key: super(Numbered, self).name(result.key) for result in self.declared}

        def __iter__(self) -> Iterator[Result]:
            every = super().__iter__()
            return (r for r in every if naming.stated is None or r.key in naming.stated)

    return Numbered


# ---------------------------------------------------------------------------------- the blocks


def _pieces(blocks: Sequence[object]) -> list:
    """The blocks, with every heading at the start of a string of its own."""
    return [
        piece
        for block in blocks
        for piece in (re.split(r"\n(?=#+ )", block) if isinstance(block, str) else [block])
    ]


def _chosen(made: dict[str, list], chapter: Chapter) -> list:
    return [block for name in chapter.sections for block in made.get(name, ())]


def _kept(blocks: list, without: tuple[str, ...], part: int) -> list:
    """The blocks without the headings, figures and tables that the supplement leaves out."""
    left, kept, dropping = set(without), [], None
    for block in blocks:
        head = HEADING.match(block) if isinstance(block, str) else None
        if head and dropping and len(head[1]) <= dropping:
            dropping = None
        if head and dropping is None and (head[2] in without or head[3] in without):
            dropping = len(head[1])
            left -= {head[2], head[3]}
        label = getattr(block, "label", None)
        if label in without:
            left.discard(label)
        elif dropping is None:
            kept.append(block)
    if left:
        raise SystemExit(f"Part {part} has nothing called {left} in these sections to leave out")
    return kept


def _words(blocks: Sequence[object]) -> str:
    return "\n\n".join(block for block in blocks if isinstance(block, str))


def places(blocks: Sequence[object]) -> dict[str, str]:
    """The number that each label gets when these blocks are typeset: "2.1" for a section, "5" for
    an equation, a figure or a table, "B" for an appendix."""
    found: dict[str, str] = {}
    counts = {"eq": 0, "fig": 0, "tbl": 0}
    depth = [0] * 6
    letters = False
    for block in blocks:
        if not isinstance(block, str):
            if label := getattr(block, "label", None):
                kind = label.partition(":")[0]
                counts[kind] += 1
                found[label] = str(counts[kind])
        elif head := HEADING.match(block):
            if letter := re.match(r"Appendix ([A-Z])\b", head[2]):
                letters = True
                if head[3]:
                    found[head[3]] = letter[1]
            elif not letters:
                level = len(head[1]) - 2
                depth[level] += 1
                depth[level + 1 :] = [0] * (5 - level)
                if head[3]:
                    found[head[3]] = ".".join(map(str, depth[: level + 1]))
    return found


def _chapter(
    paper: Context,
    made: dict[str, list],
    chapter: Chapter,
    place: int | None,
    in_order: list,
    results: dict[str, str],
) -> list:
    """The paper's chapter of the supplement. Where the supplement has several chapters, the
    headings go down by one level, the appendices become sections, and labels name their paper."""
    kept = _kept(_chosen(made, chapter), chapter.without, chapter.part)
    here = {getattr(block, "label", None) for block in kept}
    here |= {head[3] for block in kept if isinstance(block, str) and (head := HEADING.match(block))}
    technical = places(in_order)
    letters = {number: label for label, number in technical.items() if label.startswith("app:")}
    source = f"of the technical paper [@{reference_key(chapter.part)}]"
    unstated = {
        paper.numbered.name(key): original
        for key, original in paper.numbered.originals().items()
        if key not in results
    }

    def label(name: str) -> str:
        if place is None:
            return name
        kind, _, word = name.partition(":")
        return (
            f"sec:p{chapter.part}-app-{word}" if kind == "app" else f"{kind}:p{chapter.part}-{word}"
        )

    def refer(found: re.Match) -> str:
        name = found[1]
        if name in here:
            return f"@{label(name)}"
        if name not in technical:
            raise SystemExit(f"Part {chapter.part} refers to {name}, which it does not have")
        return f"{IN_TEXT[name.partition(':')[0]].format(technical[name])} {source}"

    def appendix(found: re.Match) -> str:
        name = letters[found[1]]
        if name not in here:
            return f"{found[0]} {source}"
        return found[0] if place is None else f"@{label(name)}"

    def elsewhere(found: re.Match) -> str:
        return f"{unstated[found[0]]} {source}"

    names = re.compile("|".join(rf"{re.escape(name)}(?!\d)" for name in unstated) or r"(?!)")

    def words(text: str) -> str:
        return names.sub(elsewhere, APPENDIX.sub(appendix, REFERENCE.sub(refer, text)))

    def heading(block: str) -> str:
        head = HEADING.match(block)
        rest = words(block[head.end() :])
        title, name = head[2], head[3]
        if place is not None:
            title = re.sub(r"^Appendix [A-Z]\. ", "", title)
        mark = f" {{#{label(name)}}}" if name else ""
        line = f"{head[1]}{'' if place is None else '#'} {title}{mark}"
        return f"{line}\n{rest}" if rest.strip() else line

    done = [
        (heading(block) if HEADING.match(block) else words(block))
        if isinstance(block, str)
        else _rewritten(block, label, words)
        for block in kept
    ]
    absent = {name.split()[1] for name in unstated}
    prefix = re.escape(_prefix(place))
    if lost := absent & set(re.findall(rf"\b{prefix}\d+\b", _words(done))):
        raise SystemExit(f"Part {chapter.part}: {lost} are mentioned and not in the supplement")
    return done


def _prefix(place: int | None) -> str:
    return "S" if place is None else f"S{place}."


def _rewritten(block: object, label, words):
    """A figure, a table or an equation with its label and the words of its caption and cells."""
    named = label(block.label) if getattr(block, "label", None) else None
    match block:
        case tabard_blocks.Equation():
            return replace(block, label=named)
        case tabard_blocks.FigureBlock():
            # The text around a figure is not that of the technical paper, so that a figure that
            # stands where it is written can leave a gap. A float leaves none.
            caption = words(str(block.caption))
            return tb.figure(
                block.source, caption=caption, label=named, wide=block.wide, place="auto"
            )
        case tabard_blocks.Table():
            rows = tuple(tuple(_rewritten_cell(cell, words) for cell in row) for row in block.rows)
            caption = tabard_blocks.captioned(words(str(block.caption)))
            return replace(block, rows=rows, caption=caption, label=named)
        case tabard_blocks.PageBreak():
            return block
    raise SystemExit(f"no rule takes a {type(block).__name__} into a supplement")


def _rewritten_cell(cell: str, words) -> str:
    runs = getattr(cell, "runs", None)
    if not runs:
        return words(cell) if type(cell) is str else cell
    done = []
    for run in runs:
        text = run.text if run.math else words(run.text)
        if text == run.text:
            done.append(run)
        else:
            (parsed,) = tb.table([[text]], columns=["x"], markdown=True).rows[0]
            done += [replace(each, strong=run.strong or each.strong) for each in parsed.runs]
    return tabard_blocks.Cell(
        "".join(r.text for r in done), cell.tone, strong=cell.strong, runs=tuple(done)
    )
