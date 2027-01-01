"""Fills the tables of pages/sources.html: tests, proofs, programs, references.

python3 data/sources.py

Everything is read from the drafts: the tests from creep-data, the title of a proof or program from the
file itself, the places where a proof is shown from the pages. `references.json` holds the records of the
DOIs (Crossref) and the works without one.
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
    return f'<file path="{path.relative_to(DRAFTS)}"></file>'


def doi(number: str) -> str:
    """Link to a DOI."""
    return f'<a href="https://doi.org/{html.escape(number)}">doi:{html.escape(number)}</a>'


def together(names: list[str]) -> str:
    """A, B and C."""
    return " and ".join(filter(None, [", ".join(names[:-1]), names[-1]]))


def table(head: list[str], rows: list[list[str]]) -> str:
    """A table that becomes a list on a phone."""
    top = "".join(f"<th>{h}</th>" for h in head)
    body = "\n".join("<tr>" + "".join(f"<td>{c}</td>" for c in row) + "</tr>" for row in rows)
    return (
        f'<div class="scroll"><table class="stack"><thead><tr>{top}</tr></thead>'
        f"<tbody>\n{body}\n</tbody></table></div>"
    )


def tests() -> str:
    """The reports of creep-data with the number of their tests, from the counts in its README."""
    with (DRAFTS / "creep-data/references.csv").open() as f:
        works = {r["key"]: r for r in csv.DictReader(f)}
    counts = (DRAFTS / "creep-data/README.md").read_text().split("<!-- counts -->")[1]
    rows = []
    for line in counts.split("<!-- /counts -->")[0].splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.split("|")[1:-1]]
        work = works[cells[0].strip("`")]
        authors = together([a.split(",")[0] for a in work["author"].split(" and ")])
        pages = work["pages"].replace("--", "–")
        where = work["number"] or f"{work['journal']} {work['volume']}, {pages}"
        link = doi(work["doi"]) if work["doi"] else f'<a href="{work["url"]}">OSTI</a>'
        steel = cells[1]
        for printed, name in STEELS.items():
            steel = steel.replace(printed, name)
        report = f"{authors}, {work['title']}, {where}, {work['year']}, {link}"
        rows.append([report, steel, cells[2], cells[6]])
    return table(["Report", "Steel", "Tests", "Temperature, °C"], rows)


def order() -> list[str]:
    """All pages in the order of the book."""
    parts = json.loads((BOOK / "book.json").read_text())["parts"]
    chapters = [c for part in parts for c in part["chapters"]]
    return [x["slug"] for c in chapters for x in [c, *c.get("pages", [])]]


def proofs() -> str:
    """The Lean files with their titles and the pages that show their statements."""
    rows = []
    for lean in DRAFTS.glob("*/*.lean"):
        name = str(lean.relative_to(DRAFTS))
        shown = [s for s in order() if f'<lean file="{name}"' in PAGES.get(s, "")]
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


def reference(work: dict) -> str:
    """One entry of the list of references."""
    if "text" in work:
        return f"<li>{work['text']}</li>"
    journal = f", <i>{work['journal']}</i>" if work.get("journal") else ""
    title = html.escape(work["title"], quote=False)
    title = title if journal else f"<i>{title}</i>"
    numbers = "".join(
        f"{sign}{work[key]}" for sign, key in ((" ", "volume"), (", ", "pages")) if work.get(key)
    )
    authors = together(work["authors"])
    return f"<li>{authors}, {title}{journal}{numbers}, {work['year']}, {doi(work['doi'])}.</li>"


def references() -> str:
    """The works cited in the later chapters. A work that no page cites is reported."""
    works = json.loads((BOOK / "data/references.json").read_text())
    text = "".join(PAGES.values())
    for w in works:
        if not re.search(rf"{w['key']}\b[^<]{{0,120}}{w['year']}", text, re.I):
            print("not cited:", w["key"], w["year"])
    works.sort(key=lambda w: (w["key"].lower(), w["year"]))
    return "<ul>\n" + "\n".join(reference(w) for w in works) + "\n</ul>"


def main() -> None:
    """Replaces the text between `<!-- name -->` and `<!-- /name -->`."""
    page = PAGE.read_text()
    for part in (tests, proofs, programs, references):
        name = part.__name__
        pattern = rf"(<!-- {name} -->\n).*?(\n<!-- /{name} -->)"
        assert len(re.findall(pattern, page, re.S)) == 1, name
        page = re.sub(pattern, lambda m, t=part(): m[1] + t + m[2], page, flags=re.S)
    PAGE.write_text(page)


if __name__ == "__main__":
    main()
