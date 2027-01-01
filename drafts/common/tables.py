"""Tables that several programs of the drafts read: the creep tests, and tables in READMEs."""

import csv
from itertools import dropwhile, takewhile
from pathlib import Path

DRAFTS = Path(__file__).resolve().parents[1]


def read(path: str | Path) -> list[dict[str, str]]:
    """The rows of a CSV file. The path starts below drafts/."""
    with (DRAFTS / path).open(encoding="utf-8") as file:
        return list(csv.DictReader(file))


def creep_tests() -> list[dict[str, str]]:
    """The tests of creep-data, each once. A program leaves out the field that `exclude` names."""
    return [r for r in read("creep-data/creep-tests.csv") if not r["duplicate_of"]]


def marked(readme: str, name: str) -> str:
    """The text that a program has written between the marks `name` of a README. The path starts
    below drafts/."""
    text = (DRAFTS / readme).read_text(encoding="utf-8")
    return text.split(f"<!-- {name} -->\n", 1)[1].split(f"<!-- end of {name} -->", 1)[0]


def printed(readme: str, name: str, title: str = "") -> tuple[list[str], list[list[str]]]:
    """Head and rows of a table between the marks `name` of a README: the first one after
    `title`."""
    part = marked(readme, name)
    lines = dropwhile(lambda x: not x.startswith("|"), part[part.index(title) :].splitlines())
    head, _, *rows = (
        [cell.strip().replace("**", "").replace("\\", "") for cell in line.strip("|").split("|")]
        for line in takewhile(lambda x: x.startswith("|"), lines)
    )
    return head, rows
