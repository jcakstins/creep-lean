"""Writes the numbers of results.json into record.md and assumptions.md.

Tables stand between <!-- name --> and <!-- /name -->, single numbers between <!-- =name --> and
<!-- = -->. The program ends with an error if a table has no place, or a place has no number.
"""

import json
import re
from pathlib import Path

import report_tables as tables
from report_numbers import numbers

HERE = Path(__file__).parent
TABLES = (
    tables.groups,
    tables.single,
    tables.descriptions,
    tables.freeforms,
    tables.freepower,
    tables.selected,
    tables.strict,
    tables.power,
    tables.temperatures,
    tables.conditions,
    tables.spreads,
    tables.false,
    tables.grades,
    tables.parameters,
    tables.onestep,
    tables.associations,
    tables.durations,
    tables.onegrade,
    tables.onegradefree,
    tables.onegradeexact,
    tables.onegradeselected,
    tables.onegradepredicted,
    tables.outcomes,
)


def main():
    """Fills both files."""
    data = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
    blocks = {f.__name__: f(data) for f in TABLES}
    single = numbers(data)
    missing = set(blocks)
    for name in ("record.md", "assumptions.md"):
        path = HERE / name
        text = path.read_text(encoding="utf-8")
        for key, block in blocks.items():
            text, count = re.subn(
                rf"(<!-- {key} -->\n).*?(<!-- /{key} -->)",
                lambda m, b=block: m[1] + b + "\n" + m[2],
                text,
                flags=re.S,
            )
            missing -= {key} if count else set()
        text = re.sub(
            r"(<!-- =(\w+) -->).*?(<!-- = -->)",
            lambda m: f"{m[1]}{single[m[2]]}{m[3]}",
            text,
            flags=re.S,
        )
        path.write_text(text, encoding="utf-8")
    if missing:
        raise SystemExit(f"no place for the tables {', '.join(sorted(missing))}")


if __name__ == "__main__":
    main()
