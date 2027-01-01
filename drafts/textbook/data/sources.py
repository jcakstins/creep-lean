"""Fills the tables of pages/sources.html: tests, proofs, programs.

python3 data/sources.py

Everything is read from the drafts: the tests from creep-data, the title of a proof or program from
the file itself, the places where a proof is shown from the pages. A report is cited by its key in
references.json. build.js writes the list of references.
"""

import ast
import csv
import html
import json
import re
from pathlib import Path

BOOK = Path(__file__).resolve().parents[1]
DRAFTS = BOOK.parent
PAGE = BOOK / "pages/sources.html"
PAGES = {p.stem: p.read_text() for p in (BOOK / "pages").glob("*.html") if p != PAGE}
STEELS = {"mod. 9Cr-1Mo": "Grade 91", "optimised Grade 92": "Grade 92, optimised"}


def file(path: Path) -> str:
    """Link to a file of the repository. build.js adds the address."""
    return f'<file path="{path.relative_to(DRAFTS.parent)}"></file>'


def table(head: list[str], rows: list[list[str]]) -> str:
    """A table that becomes a list on a phone."""
    top = "".join(f"<th>{h}</th>" for h in head)
    body = "\n".join("<tr>" + "".join(f"<td>{c}</td>" for c in row) + "</tr>" for row in rows)
    return (
        f'<div class="scroll"><table class="stack"><thead><tr>{top}</tr></thead>'
        f"<tbody>\n{body}\n</tbody></table></div>"
    )


def citations() -> dict[str, str]:
    """The citation of each work by its DOI and by its address, with the number of a report."""
    cite = {}
    for work in json.loads((BOOK / "data/references.json").read_text()):
        words = f"[[@{work['key']}]]" + (f", {work['number']}" if "number" in work else "")
        cite |= {work[at]: words for at in ("doi", "url") if at in work}
    return cite


def tests() -> str:
    """The reports of creep-data with the steels, the number and the temperatures of their tests."""
    with (DRAFTS / "creep-data/references.csv").open() as f:
        address = {r["key"]: r["doi"] or r["url"] for r in csv.DictReader(f)}
    with (DRAFTS / "creep-data/creep-tests.csv").open(encoding="utf-8") as f:
        found = {}
        for test in csv.DictReader(f):
            found.setdefault(test["source"], []).append(test)
    cite, rows = citations(), []
    for source, own in found.items():
        steels = dict.fromkeys(STEELS.get(test["steel"], test["steel"]) for test in own)
        celsius = [round(float(test["celsius"])) for test in own]
        between = f"{min(celsius)} to {max(celsius)}"
        rows.append([cite[address[source]], ", ".join(steels), str(len(own)), between])
    return table(["Report", "Steel", "Tests", "Temperature, °C"], rows)


def order() -> list[str]:
    """All pages in the order of the book."""
    parts = json.loads((BOOK / "book.json").read_text())["parts"]
    chapters = [c for part in parts for c in part["chapters"]]
    return [x["slug"] for c in chapters for x in [c, *c.get("pages", [])]]


def proofs() -> str:
    """The libraries of Lean with their titles and the pages that show their statements. A library
    is a root file and the files of the folder with its name."""
    said, rows = json.loads((BOOK / "data/lean.json").read_text()), []
    for lean in DRAFTS.glob("*/*.lean"):
        name = str(lean.relative_to(DRAFTS.parent))
        folder = name.removesuffix(".lean") + "/"
        own = {
            f'<lean name="{n}"'
            for n, entry in said.items()
            if entry["file"] == name or entry["file"].startswith(folder)
        }
        shown = [s for s in order() if any(tag in PAGES.get(s, "") for tag in own)]
        title = re.search(r"^/-!\s*# (.+)$", lean.read_text(), re.M)
        assert shown, f"no page shows {name}"
        assert title, f"no title in {name}"
        places = ", ".join(f"[[#{s}]]" for s in shown)
        rows.append((order().index(shown[0]), name, [file(lean), title[1].strip(), places]))
    return table(["File", "Content", "Shown in"], [row for *_, row in sorted(rows)])


def purpose(program: Path) -> str:
    """The first sentence of the description in a program."""
    text = program.read_text()
    if program.suffix == ".py":
        text = ast.get_docstring(ast.parse(text)) or ""
    else:
        text = re.search(r"/\*(.*?)\*/", text, re.S)[1]
    first = re.split(r"\n\s*\n|(?<=[a-z)])\.\s", text.strip())[0]
    return html.escape(" ".join(first.split()).rstrip("."), quote=False)


def programs() -> str:
    """The programs of each draft and of this book."""
    rows = []
    for folder in sorted({p.parent for p in DRAFTS.glob("*/*.py")} | {BOOK / "data"}):
        for program in sorted([*folder.glob("*.py"), *folder.glob("*.c")]):
            rows.append([str(folder.relative_to(DRAFTS)), file(program), purpose(program)])
    return table(["Folder", "Program", "Purpose"], rows)


def main() -> None:
    """Replaces the text between `<!-- name -->` and `<!-- /name -->`."""
    page = PAGE.read_text()
    for part in (tests, proofs, programs):
        mark, end = f"<!-- {part.__name__} -->\n", f"\n<!-- /{part.__name__} -->"
        assert page.count(mark) == page.count(end) == 1, part.__name__
        before, rest = page.split(mark)
        page = before + mark + part() + end + rest.split(end)[1]
    PAGE.write_text(page)


if __name__ == "__main__":
    main()
