"""Writes creep-data.xlsx: tests, heats, doubtful values, references and the meaning of columns."""

import csv
import re

import build
from openpyxl import Workbook
from openpyxl.styles import Font, PatternFill
from openpyxl.utils import get_column_letter


def cell(text):
    """Number if the cell holds one, otherwise the text."""
    return float(text) if re.fullmatch(r"-?\d*\.?\d+(e-?\d+)?", text or "") else text or None


def sheet(book, title, head, rows, keep=()):
    """One sheet with a fixed first row and a filter."""
    page = book.create_sheet(title)
    page.append(head)
    for row in rows:
        page.append([x if h in keep else cell(x) for h, x in zip(head, row, strict=True)])
    for i, name in enumerate(head, 1):
        page.cell(1, i).font = Font(bold=True)
        page.cell(1, i).fill = PatternFill("solid", fgColor="DDE6EE")
        longest = max([len(name), *(len(str(r[i - 1] or "")) for r in rows)])
        page.column_dimensions[get_column_letter(i)].width = min(60, longest + 2)
    page.freeze_panes = "A2"
    page.auto_filter.ref = page.dimensions


def references():
    """Key, authors, title, number, year, DOI and address of each source."""
    text = (build.HERE / "references.bib").read_text(encoding="utf-8")
    for entry in re.split(r"\n@", text)[1:]:
        fields = dict(re.findall(r"(\w+) = \{((?:[^{}]|\{[^{}]*\})*)\}", entry))
        key = re.match(r"\w+\{([^,]+),", entry).group(1)
        names = ("author", "title", "number", "journal", "volume", "pages", "year", "doi", "url")
        yield [key, *(fields.get(n, "").replace("\\_", "_").strip("{}") for n in names)]


def main():
    """Writes the workbook and references.csv."""
    book = Workbook()
    book.remove(book.active)
    head = ["key", "author", "title", "number", "journal", "volume", "pages", "year", "doi", "url"]
    refs = list(references())
    with open(build.HERE / "references.csv", "w", encoding="utf-8", newline="") as file:
        csv.writer(file, lineterminator="\n").writerows([head, *refs])
    text = {"id", "source", "table", "page", "test", "steel", "heat_id", "heat", "duplicate_of"}
    tests = build.build()
    sheet(book, "tests", build.COLUMNS, [list(r.values()) for r in tests], text)
    heats = build.read("heats.csv")
    sheet(book, "heats", list(heats[0]), [list(r.values()) for r in heats], text)
    doubt = build.read("doubtful.csv")
    sheet(book, "doubtful", list(doubt[0]), [list(r.values()) for r in doubt], {"test_or_heat"})
    sheet(book, "references", head, refs, set(head) - {"year"})
    readme = (build.HERE / "README.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| `([^`]+)` \| ([^|]*) \|$", readme, re.M)
    sheet(book, "columns", ["column", "meaning"], [list(r) for r in rows], {"column", "meaning"})
    book.save(build.HERE / "creep-data.xlsx")
    print(
        len(tests), "tests,", len(heats), "heats,", len(refs), "references,", len(rows), "columns"
    )


if __name__ == "__main__":
    main()
