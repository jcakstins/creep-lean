"""Tables that several programs of the drafts read: CSV files, and the creep tests."""

import csv
from pathlib import Path

DRAFTS = Path(__file__).resolve().parents[1]


def read(path: str | Path) -> list[dict[str, str]]:
    """The rows of a CSV file. The path starts below drafts/."""
    with (DRAFTS / path).open(encoding="utf-8") as file:
        return list(csv.DictReader(file))


def creep_tests() -> list[dict[str, str]]:
    """The tests of creep-data, each once. A program leaves out the field that `exclude` names."""
    return [r for r in read("creep-data/creep-tests.csv") if not r["duplicate_of"]]
