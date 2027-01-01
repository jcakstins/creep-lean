"""Manage the papers of the series.

    python3 tools/papers.py new 7 weld-relaxation "Title" --builds-on 1 2   # start a paper
    python3 tools/papers.py index                  # the README of each paper and the main table
    python3 tools/papers.py check                  # the rules below, and these pages
    python3 tools/papers.py verify [NUMBER ...]    # derivations, tests, checks, study results
    python3 tools/papers.py text [NUMBER ...]      # write printed.md: the text as it is printed
    python3 tools/papers.py text --check ...       # fail unless printed.md is what is printed now
    python3 tools/papers.py typeset NUMBER ...     # write the PDF of each paper named
    python3 tools/papers.py typeset --all          # every paper, into build/

`check` enforces the rule that keeps the papers independent: a paper may build on earlier
papers, never on later ones. There are no version numbers. A paper is corrected in place, and
git keeps what it said before. The README of a paper is written from its `paper.toml`. It says what
the paper is about and where to look, and states no result: a result stands in the paper, where it
is reviewed. Lean is separate: `lake build`, then tools/statements.py.

Standard library only, so it runs with any Python from 3.11.
"""

from __future__ import annotations

import argparse
import difflib
import re
import subprocess
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPERS = ROOT / "papers"
TEMPLATE = ROOT / "template"
REPOSITORY = ROOT.parent
DRAFTS = REPOSITORY / "drafts"
README = REPOSITORY / "README.md"  # the page a visitor sees first
PAGE = """\
# Part {part}: {title}

<!-- written by tools/papers.py from paper.toml -->

{about}

| | |
|---|---|
| The paper | [`{pdf}`]({pdf}), and as plain text [`printed.md`](printed.md) |
| Its numbered statements in Lean | [`statements.md`](statements.md) |
| What stands behind each result, equation and formula | [`links.md`](links.md) |
| Builds on | {earlier} |
| Status | {status} |

The [README of the series](../../README.md) explains the other files and gives the commands.
"""
BUILD = ROOT / "build"
LAKEFILE = ROOT / "lakefile.toml"
BEGIN, END = "<!-- index: written by tools/papers.py -->", "<!-- end of index -->"
STATUSES = ("in progress", "finished")
ROMAN = ("", "I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X", "XI", "XII", "XIII")


@dataclass(frozen=True)
class Paper:
    folder: Path
    number: int
    title: str
    subject: str
    about: str
    status: str

    @property
    def pdf(self) -> Path:
        return self.folder / f"{self.folder.name}.pdf"

    @property
    def library(self) -> str:
        """Its Lean library and namespace, and in lower case its Python package."""
        return f"Part{self.number}"


def lean_modules() -> dict[str, Path]:
    """The root modules of every Lean library of the project, each with the folder of its files."""
    return {
        root: (ROOT / library["srcDir"]).resolve()
        for library in tomllib.loads(LAKEFILE.read_text(encoding="utf-8"))["lean_lib"]
        for root in library.get("roots", [library["name"]])
    }


def papers() -> list[Paper]:
    found = []
    for path in PAPERS.glob("*/paper.toml"):
        entry = tomllib.loads(path.read_text(encoding="utf-8"))
        if entry["status"] not in STATUSES:
            sys.exit(f"{path}: status is one of {', '.join(STATUSES)}")
        found.append(
            Paper(
                path.parent,
                entry["number"],
                entry["title"],
                entry["subject"],
                entry["about"].strip(),
                entry["status"],
            )
        )
    return sorted(found, key=lambda paper: paper.number)


# ---------------------------------------------------------------------------------------- index


def _index() -> str:
    lines = ["| | Title | Subject | Builds on | Status |", "|---|---|---|---|---|"]
    for paper in papers():
        folder = paper.folder.relative_to(REPOSITORY)
        target = paper.pdf.relative_to(REPOSITORY) if paper.pdf.exists() else folder
        earlier = ", ".join(ROMAN[number] for number in sorted(_built_on(paper) - {paper.number}))
        lines.append(
            f"| [Part {ROMAN[paper.number]}]({folder}) | [{paper.title}]({target}) "
            f"| {paper.subject} | {earlier or 'None'} | {paper.status.capitalize()} |"
        )
    return "\n".join(lines)


def _readme() -> str:
    text = README.read_text(encoding="utf-8")
    before, rest = text.split(BEGIN)
    after = rest.split(END)[1]
    return f"{before}{BEGIN}\n{_index()}\n{END}{after}"


def _page(paper: Paper) -> str:
    """The README of one paper."""
    earlier = [other for other in papers() if other.number in _built_on(paper) - {paper.number}]
    links = [f"[Part {ROMAN[other.number]}](../{other.folder.name})" for other in earlier]
    return PAGE.format(
        part=ROMAN[paper.number],
        title=paper.title,
        about=paper.about,
        pdf=paper.pdf.name,
        earlier=", ".join(links) or "No other paper",
        status=paper.status.capitalize(),
    )


def pages() -> dict[Path, str]:
    """The pages that are written from the `paper.toml` files, each as it has to be."""
    return {README: _readme()} | {paper.folder / "README.md": _page(paper) for paper in papers()}


def index() -> None:
    for path, page in pages().items():
        path.write_text(page, encoding="utf-8")
    print("wrote the README of each paper and the index in the main README")


# ------------------------------------------------------------------------------------------ new


def new(number: int, slug: str, title: str, builds_on: list[int]) -> None:
    folder = PAPERS / f"part-{number}-{slug}"
    if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", slug):
        sys.exit("the slug is lower-case words joined by hyphens")
    if number in {paper.number for paper in papers()} or folder.exists():
        sys.exit(f"Part {number} already exists")
    earlier = [paper for paper in papers() if paper.number in builds_on]
    if len(earlier) != len(set(builds_on)) or any(p.number > number for p in earlier):
        sys.exit("a paper builds on earlier parts that exist")
    needs = "".join(f'    "part{p.number}",\n' for p in earlier)
    sources = "".join(
        f'part{p.number} = {{ path = "../../{p.folder.name}/numerics", editable = true }}\n'
        for p in earlier
    )
    for source in sorted(TEMPLATE.rglob("*")):
        if source.is_dir() or "__pycache__" in source.parts:
            continue
        target = folder / str(source.relative_to(TEMPLATE)).replace("__N__", str(number))
        target.parent.mkdir(parents=True, exist_ok=True)
        text = source.read_text(encoding="utf-8")
        text = text.replace("    # EARLIER\n", needs).replace("# EARLIER SOURCES\n", sources)
        text = text.replace("__N__", str(number)).replace("__ROMAN__", ROMAN[number])
        text = text.replace("__TITLE__", title).replace("__FOLDER__", folder.name)
        target.write_text(text, encoding="utf-8")
    lakefile = LAKEFILE.read_text(encoding="utf-8")
    targets = tomllib.loads(lakefile)["defaultTargets"] + [f"Part{number}"]
    quoted = ", ".join(f'"{target}"' for target in targets)
    lakefile = re.sub(
        r"^defaultTargets = .*$", f"defaultTargets = [{quoted}]", lakefile, flags=re.M
    )
    library = f'\n[[lean_lib]]\nname = "Part{number}"\nsrcDir = "papers/{folder.name}/lean"\n'
    LAKEFILE.write_text(lakefile + library, encoding="utf-8")
    index()
    print(f"wrote {folder.relative_to(ROOT)}")
    print("next: write subject and about in paper.toml and run the index command, then uv lock")
    print(f"in {folder.relative_to(ROOT)}/numerics")


# ---------------------------------------------------------------------------------------- check


def _built_on(paper: Paper) -> set[int]:
    """The parts that a paper's Lean files import and its Python project depends on."""
    used = set()
    for file in (paper.folder / "lean").rglob("*.lean"):
        for name in re.findall(r"^(?:public )?import Part(\d+)\b", file.read_text("utf-8"), re.M):
            used.add(int(name))
    project = paper.folder / "numerics" / "pyproject.toml"
    if project.exists():
        used |= {int(name) for name in re.findall(r"/part-(\d+)-", project.read_text("utf-8"))}
    return used


def check() -> None:
    problems = []
    for paper in papers():
        name = paper.folder.relative_to(ROOT)
        later = sorted(number for number in _built_on(paper) if number > paper.number)
        if later:
            problems.append(f"{name} builds on a later paper: {later}")
    for path, page in pages().items():
        if not path.exists() or path.read_text(encoding="utf-8") != page:
            name = path.relative_to(REPOSITORY)
            problems.append(f"{name} is not what paper.toml says: run tools/papers.py index")
    if problems:
        sys.exit("\n".join(problems))
    print(f"{len(papers())} papers follow the rule")


# ----------------------------------------------------------------------------- verify, typeset


def _chosen(numbers: list[int]) -> list[Paper]:
    chosen = [paper for paper in papers() if not numbers or paper.number in numbers]
    if numbers and len(chosen) != len(set(numbers)):
        sys.exit("no such paper")
    return chosen


def _uv(paper: Paper, *arguments: str) -> None:
    command = ["uv", "run", "--locked", *arguments]
    subprocess.run(command, cwd=paper.folder / "numerics", check=True)


def verify(numbers: list[int]) -> None:
    for paper in _chosen(numbers):
        numerics = paper.folder / "numerics"
        print(f"== {paper.folder.name}", flush=True)
        for script in sorted((*numerics.glob("symbolic/*.py"), *numerics.glob("checks/*.py"))):
            _uv(paper, "python", str(script))
        if any((numerics / "tests").glob("test_*.py")):
            _uv(paper, "pytest")
        _uv(paper, "python", "../paper/study.py", "--check")


def text(numbers: list[int], check: bool) -> None:
    """Write each paper's printed.md. With `check`, fail if one was old, and show how it differs."""
    old = {}
    for paper in _chosen(numbers):
        page = paper.folder / "printed.md"
        before = page.read_text(encoding="utf-8") if page.exists() else ""
        _uv(paper, "--group", "paper", "python", "../paper/paper.py", "--text")
        after = page.read_text(encoding="utf-8")
        if after != before:
            lines = difflib.unified_diff(before.splitlines(), after.splitlines(), n=0, lineterm="")
            old[paper.folder.name] = [line[:300] for line in lines][2:22]
    if check and old:
        shown = "\n".join("\n".join([name, *lines]) for name, lines in old.items())
        sys.exit(f"printed.md was not what is printed now. The first differences:\n{shown}")
    print(f"written anew: {', '.join(old) or 'none'}")


def raw_formula(text: str) -> str | None:
    """The first formula that was printed as its source, `$...$`, instead of being drawn."""
    found = re.search(r"\$[^$]{0,60}", text)
    return found and found.group(0).replace("\n", " ")


def _read(pdf: Path) -> str:
    program = (
        "import pypdf, sys; [print(p.extract_text()) for p in pypdf.PdfReader(sys.argv[1]).pages]"
    )
    command = ["uv", "run", "--no-project", "--with", "pypdf==7.4.2", "python", "-c", program]
    return subprocess.run(
        [*command, str(pdf)], cwd=ROOT, check=True, capture_output=True, text=True
    ).stdout


def typeset(numbers: list[int], everything: bool) -> None:
    if bool(numbers) == everything:
        sys.exit("name the papers to typeset, or give --all")
    for paper in _chosen(numbers):
        command = ["--group", "paper", "python", "../paper/paper.py"]
        if everything:
            BUILD.mkdir(exist_ok=True)
            command.append(str(BUILD / paper.pdf.name))
        _uv(paper, *command)
        pdf = BUILD / paper.pdf.name if everything else paper.pdf
        if raw := raw_formula(_read(pdf)):
            sys.exit(f"{pdf.name} prints the source of a formula: {raw}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    start = commands.add_parser("new", help="start a paper from the template")
    start.add_argument("number", type=int)
    start.add_argument("slug")
    start.add_argument("title")
    start.add_argument("--builds-on", type=int, nargs="*", default=[], metavar="NUMBER")
    commands.add_parser("index", help="rewrite the README of each paper and the main table")
    commands.add_parser("check", help="check the rules and the tables")
    run = commands.add_parser("verify", help="run the derivations, tests, checks and studies")
    run.add_argument("numbers", type=int, nargs="*")
    words = commands.add_parser("text", help="write the text of the papers as it is printed")
    words.add_argument("numbers", type=int, nargs="*")
    words.add_argument("--check", action="store_true", help="fail if a printed.md was old")
    pdf = commands.add_parser("typeset", help="write the PDFs")
    pdf.add_argument("numbers", type=int, nargs="*")
    pdf.add_argument("--all", action="store_true", help="every paper, into build/")
    options = parser.parse_args()
    match options.command:
        case "new":
            new(options.number, options.slug, options.title, options.builds_on)
        case "index":
            index()
        case "check":
            check()
        case "verify":
            verify(options.numbers)
        case "text":
            text(options.numbers, options.check)
        case "typeset":
            typeset(options.numbers, options.all)


if __name__ == "__main__":
    main()
