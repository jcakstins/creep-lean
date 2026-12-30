"""Build one article.

    cd series/journal
    uv run --locked article a-dwell            # about a minute
    uv run --locked article a-dwell --final    # also runs the checks that the supplement counts

It needs pandoc 3.1.3 or later. It writes draft.docx, draft.pdf, checklist.docx, the figures in
artwork/ and supplement.pdf, and says how long the article is. It stops at the first of these:
a name in the draft that nothing gives, a number that does not stand in the printed text of its
technical paper, a reference to something that does not exist, a break of the rules of style, and
two series of a graph that differ in colour only.
"""

from __future__ import annotations

import argparse
import re
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path

from . import check, pdf, supplement, word
from .part import SERIES, Chapter, Taken, folder_of, places, reference_key, take
from .tex import to_tex

JOURNAL = SERIES / "journal"
NAME = re.compile(r"\{\{([\w.:-]+)\}\}")
DISPLAYED = re.compile(r"^\{\{(\d\.eq:[\w-]+)\}\}$", re.M)
ENTRY = re.compile(r"^@\w+\{([^,]+),.*?^\}", re.M | re.S)


@dataclass(frozen=True)
class Article:
    """What article.toml says."""

    folder: Path
    title: str
    journal: str
    date: str
    parts: tuple[int, ...]
    opening: str
    chapters: tuple[Chapter, ...]

    @classmethod
    def read(cls, name: str) -> Article:
        folder = JOURNAL / name
        said = tomllib.loads((folder / "article.toml").read_text(encoding="utf-8"))
        chapters = tuple(
            Chapter(
                one["part"], one["title"], tuple(one["sections"]), tuple(one.get("without", ()))
            )
            for one in said["supplement"]
        )
        parts = tuple(sorted(int(path.stem[-1]) for path in folder.glob("part_[1-9].py")))
        if not {chapter.part for chapter in chapters} <= set(parts):
            raise SystemExit("every chapter of the supplement needs the part_N.py of its paper")
        return cls(
            folder,
            said["title"],
            said["journal"],
            said["date"],
            parts,
            said.get("opening", ""),
            chapters,
        )


def read_parts(article: Article, checked: bool) -> dict[int, Taken]:
    """What the article takes from each technical paper, one after the other."""
    order = [chapter.part for chapter in article.chapters]
    chapters = {chapter.part: chapter for chapter in article.chapters}
    return {
        part: take(
            part,
            article.folder,
            chapters.get(part),
            order.index(part) + 1 if part in chapters and len(order) > 1 else None,
            checked,
        )
        for part in article.parts
    }


def bibliography(folder: Path, parts: tuple[int, ...], target: Path) -> None:
    """One list of references for the article. Where two technical papers describe a source in
    different words, the later one counts. The technical papers themselves are in it, the sources
    that the article adds in a refs.bib of its own, and the articles of this folder, each under
    `companion-` and the name of its folder."""
    entries: dict[str, str] = {}
    lists = [folder_of(part) / "paper" / "refs.bib" for part in parts] + [folder / "refs.bib"]
    for listed in filter(Path.exists, lists):
        found = ENTRY.finditer(listed.read_text(encoding="utf-8"))
        entries |= {entry[1]: entry[0] for entry in found}
    for part in parts:
        front = tomllib.loads((folder_of(part) / "paper.toml").read_text(encoding="utf-8"))
        entries.setdefault(
            reference_key(part),
            f"@online{{{reference_key(part)},\n  author = {{Cakstins, Janis}},\n"
            f"  title = {{{front['title']}}},\n  date = {{2026}},\n"
            "  url = {https://github.com/jcakstins/creep-lean},\n"
            "  note = {Draft manuscript with machine-checked proofs},\n}",
        )
    for listed in JOURNAL.glob("*/article.toml"):
        key = f"companion-{listed.parent.name}"
        title = tomllib.loads(listed.read_text(encoding="utf-8"))["title"]
        entries[key] = (
            f"@unpublished{{{key},\n  author = {{Cakstins, Janis}},\n  title = {{{title}}},\n"
            "  type = {Companion article, in preparation},\n  date = {2026},\n}"
        )
    target.write_text("\n\n".join(entries[key] for key in sorted(entries)) + "\n", encoding="utf-8")


def values(taken: dict[int, Taken], order: list[str], numbered: dict[str, str]) -> dict[str, str]:
    """What stands for each name in the draft, without the displayed equations."""
    known: dict[str, str] = {}
    for part, one in taken.items():
        known |= {f"{part}.{name}": value for name, value in one.numbers.items()}
        known |= {f"{part}.table:{name}": value for name, value in one.tables.items()}
        known |= {f"{part}.result:{key}": name for key, name in one.results.items()}
    known |= numbered
    known |= {name.replace("eq:", "ref:"): str(at) for at, name in enumerate(order, 1)}
    return known


def equations(taken: dict[int, Taken], order: list[str]) -> dict[str, str]:
    """The TeX of each displayed equation, in the order of the draft."""
    if repeated := {name for name in order if order.count(name) > 1}:
        raise SystemExit(f"displayed twice: {repeated}")
    tex, wanted = {}, []
    for name in order:
        part, _, label = name.partition(".")
        one = taken[int(part)]
        if label in one.restated:
            tex[name] = one.restated[label]
        elif label in one.formulas:
            wanted.append((name, one.formulas[label]))
        else:
            raise SystemExit(f"{name}: the technical paper has {', '.join(sorted(one.formulas))}")
    made = to_tex(list(dict.fromkeys(source for _, source in wanted)))
    return tex | {name: made[source] for name, source in wanted}


def fill(text: str, known: dict[str, str]) -> str:
    """The text with what stands for each name."""
    if unknown := sorted(set(NAME.findall(text)) - set(known)):
        raise SystemExit(f"nothing gives {', '.join(unknown)}")
    filled = NAME.sub(lambda name: known[name[1]], text)
    # Some programs show a star alone in an exponent as an error. As text they all show it.
    return re.sub(r"\^(\{\\ast\}|\{\*\}|\\ast|\*)", r"^{\\text{*}}", filled)


def supplement_numbers(content: list, single: bool, parts: list[int]) -> dict[str, str]:
    """The sections, figures and tables of the supplement by the names they have in the draft:
    `3.sec:service` is the section `sec:service` of Part III."""
    known = {}
    for label, number in places(content).items():
        kind, _, name = label.partition(":")
        if single:
            known[f"{parts[0]}.{kind}:{name}"] = number
        elif found := re.fullmatch(r"p(\d)(?:-(.+))?", name):
            part, rest = found[1], found[2] or "all"
            known[f"{part}.{kind}:{rest}"] = number
            if rest.startswith("app-"):
                known[f"{part}.app:{rest.removeprefix('app-')}"] = number
    return {name: number for name, number in known.items() if ".eq:" not in name}


def build(name: str, final: bool) -> None:
    article = Article.read(name)
    folder = article.folder
    taken = read_parts(article, checked=final)
    chapters = [taken[chapter.part] for chapter in article.chapters]
    content = supplement.blocks(
        article.title,
        article.opening,
        chapters,
        {chapter.part: chapter.title for chapter in article.chapters},
    )
    draft = (folder / "draft.md").read_text(encoding="utf-8")
    closing = (JOURNAL / "common" / "closing.md").read_text(encoding="utf-8")
    order = DISPLAYED.findall(draft)
    known = values(
        taken, order, supplement_numbers(content, len(chapters) == 1, [c.part for c in chapters])
    )
    tex = equations(taken, order)
    if idle := sorted(
        f"{part}.{key}"
        for part, one in taken.items()
        for key in (*one.numbers, *(f"table:{t}" for t in one.tables))
        if f"{{{{{part}.{key}}}}}" not in draft + (folder / "checklist.md").read_text("utf-8")
    ):
        raise SystemExit(f"taken from a technical paper and not used: {', '.join(idle)}")
    head = (
        f'---\ntitle: "{article.title}"\n'
        f'subtitle: "Draft manuscript for the {article.journal}"\n---\n\n'
    )
    whole = f"{head}{draft.strip()}\n\n{closing.strip()}\n"
    checklist = (
        '---\ntitle: Conditions of each claim\nsubtitle: "Checklist for the author. It is not part '
        f'of the manuscript: {article.title}"\n---\n\n'
        + (folder / "checklist.md").read_text(encoding="utf-8")
    )

    def with_equations(shown) -> dict[str, str]:
        return known | {name: shown(tex[name], at) for at, name in enumerate(order, 1)}

    text = fill(whole, with_equations(pdf.displayed))
    results = [name for one in taken.values() for name in one.results.values()]
    if found := list(check.problems(whole, text, results)):
        raise SystemExit("\n".join([f"{len(found)} problems in {name}/draft.md:", *found]))
    with tempfile.TemporaryDirectory() as scratch:
        references = Path(scratch) / "refs.bib"
        bibliography(folder, article.parts, references)
        remarks = word.write(
            fill(whole, with_equations(word.beside_its_number)), references, folder / "draft.docx"
        )
        remarks += word.write(fill(checklist, known), references, folder / "checklist.docx")
        remarks += pdf.write(text, references, folder / "draft.pdf")
        supplement.write(
            article.title, article.date, content, references, folder / "supplement.pdf"
        )
    if remarks.strip():
        raise SystemExit(f"pandoc says:\n{remarks}")
    printed = "".join(
        (folder_of(part) / "printed.md").read_text(encoding="utf-8") for part in article.parts
    )
    print(f"{name}: " + ", ".join(f"{n} {what}" for what, n in check.counts(text).items()))
    print("supplement: " + ", ".join(f"{n} {what}" for what, n in supplement.size(content).items()))
    print("restated equations: " + (", ".join(n for n in order if _restated(taken, n)) or "none"))
    print(
        "typed numbers that stand in no technical paper of this article: "
        + (", ".join(check.typed_numbers(draft, printed)) or "none")
    )


def _restated(taken: dict[int, Taken], name: str) -> bool:
    part, _, label = name.partition(".")
    return label in taken[int(part)].restated


def main() -> None:
    parser = argparse.ArgumentParser(prog="article", description="Build one journal article.")
    parser.add_argument("name", help="the folder of the article, such as a-dwell")
    parser.add_argument("--final", action="store_true", help="run the checks that are counted")
    said = parser.parse_args()
    build(said.name, said.final)
