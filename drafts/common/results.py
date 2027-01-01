"""Result files: the numbers that the programs of the drafts compute and the textbook shows.

`<draft>/results/<name>.json` holds one table: its title, the program and the command that write it,
the columns with their units, and the rows with all digits. Who shows a number rounds it. A program
ends with

    keep(__file__, {"<name>": Table(title, columns, rows)}, "--write" in sys.argv)

which prints the tables and writes the files. Without --write the new numbers are compared with
those in the files, and the program stops if they differ.
"""

import json
import math
from dataclasses import dataclass
from pathlib import Path

from common.tables import DRAFTS

type Cell = str | float | int | bool | None


@dataclass(frozen=True)
class Table:
    """`columns` gives the unit of each column: "none" for a number without a unit, "" for words.
    A cell without a value is None."""

    title: str
    columns: dict[str, str]
    rows: list[list[Cell]]

    def __post_init__(self) -> None:
        for row in self.rows:
            if len(row) != len(self.columns):
                raise ValueError(f"{self.title}: {len(self.columns)} columns, but the row {row}")

    def __str__(self) -> str:
        """The table with four digits, for the screen."""
        lines = [self.columns, *([shown(cell) for cell in row] for row in self.rows)]
        return "\n".join([self.title, "", *(" | ".join(line) for line in lines)])

    def records(self) -> list[dict[str, Cell]]:
        """The rows, with the value of each column by its name."""
        return [dict(zip(self.columns, row, strict=True)) for row in self.rows]


def shown(cell: Cell) -> str:
    if cell is None:
        return "-"
    return f"{cell:.4g}" if isinstance(cell, float) else str(cell)


def place(name: str) -> Path:
    """The file of the result `<draft>/<name>`."""
    draft, table = name.split("/")
    return DRAFTS / draft / "results" / f"{table}.json"


def load(name: str) -> Table:
    """The result `<draft>/<name>`."""
    found = json.loads(place(name).read_text(encoding="utf-8"))
    return Table(found["title"], found["columns"], found["rows"])


def text(table: Table, program: str) -> str:
    """The result file, with one line for each row. `program` starts below drafts/."""
    head = {
        "title": table.title,
        "program": f"drafts/{program}",
        "command": f"uv run {program} --write",
        "columns": table.columns,
    }
    lines = [f"  {json.dumps(k)}: {json.dumps(v, ensure_ascii=False)}," for k, v in head.items()]
    rows = ",\n".join(f"    {json.dumps(r, ensure_ascii=False, default=plain)}" for r in table.rows)
    return "\n".join(["{", *lines, '  "rows": [', rows, "  ]", "}", ""])


def rounded(number: float, form: str) -> float:
    """The number that is printed in the format `form`, such as ".2f"."""
    return float(f"{number:{form}}")


def plain(number):
    """A number of numpy as one of Python."""
    return number.item()


def same(old: Cell, new: Cell, tolerance: float) -> bool:
    """Equal words, or numbers that differ by no more than the share `tolerance`."""
    if old is None or new is None or isinstance(old, str) or isinstance(new, str):
        return old == new
    return math.isclose(old, new, rel_tol=tolerance)


def differences(old: Table, new: Table, tolerance: float) -> list[str]:
    """What is not the same in two tables."""
    if (old.title, list(old.columns.items())) != (new.title, list(new.columns.items())):
        return ["the title or the columns differ"]
    if len(old.rows) != len(new.rows):
        return [f"{len(old.rows)} rows in the file, {len(new.rows)} now"]
    return [
        f"row {k}, {column}: {a} in the file, {b} now"
        for k, rows in enumerate(zip(old.rows, new.rows, strict=True), 1)
        for column, a, b in zip(new.columns, *rows, strict=True)
        if not same(a, b, tolerance)
    ]


def keep(program: str, tables: dict[str, Table], write: bool, tolerance: float = 1e-6) -> None:
    """Prints the tables of a program. Writes their files, or compares the numbers with them.

    `tolerance` is the relative difference that another processor can cause."""
    path = Path(program).resolve().relative_to(DRAFTS)
    wrong = []
    for name, table in tables.items():
        print(f"{table}\n")
        key = f"{path.parent}/{name}"
        if write:
            place(key).parent.mkdir(exist_ok=True)
            place(key).write_text(text(table, str(path)), encoding="utf-8")
        else:
            wrong += [f"{name}: {d}" for d in differences(load(key), table, tolerance)]
    if wrong:
        raise SystemExit("\n".join(["The numbers differ from those of the result files:", *wrong]))
