"""Puts the numbers of the result files into theory.html: the plate that the reader can change, and
the table of the pipe.

    uv run theory.py --write
"""

import html
import json
import sys
from pathlib import Path

from calculix_life import down
from common.results import load, rounded
from crack_life import growing_crack

HERE = Path(__file__).parent


def hours(time: float) -> str:
    """Two digits, never rounded up. Cracks that grow to the end in early creep have no life."""
    return f"{float(down(time, 2)):,.0f}" if time > 1 else "none"


def pipe_table() -> str:
    """The result `early-creep-pipe` in HTML."""
    table = load("crack-life-bound/early-creep-pipe")
    late = rounded(table.records()[0]["redistribution time"], ".3g")
    head = ["Growth law", "Steady creep", f"Early creep, τ = {late:,.0f} h", "twice this τ"]
    lines = ["<table><thead><tr>" + "".join(f"<th>{c}</th>" for c in head) + "</tr></thead><tbody>"]
    for law, _, _, _, *times in table.rows:
        name = html.escape(law).replace("^0.85", "<sup>0.85</sup>")
        name = name.replace("the long tests of Mehmanparast et al. (2016)", "long tests [1]")
        cells = "".join(f"<td>{c}</td>" for c in (name, *map(hours, times)))
        lines.append(f"<tr>{cells}</tr>")
    return "\n".join([*lines, "</tbody></table>"])


def main() -> None:
    parts = {"rings": pipe_table(), "data": json.dumps(growing_crack())}
    if "--write" not in sys.argv:
        print("\n".join(parts.values()))
        return
    page = (HERE / "theory.html").read_text(encoding="utf-8")
    for name, text in parts.items():
        ends = [
            (f"<!-- {name} -->", f"<!-- end of {name} -->"),
            (f"/* {name} */", f"/* end of {name} */"),
        ]
        start, end = next((p for p in ends if all(page.count(x) == 1 for x in p)), (None, None))
        if not start:
            raise SystemExit(f"theory.html has no place for {name}")
        page = page[: page.index(start)] + f"{start}\n{text}\n" + page[page.index(end) :]
    (HERE / "theory.html").write_text(page, encoding="utf-8")


if __name__ == "__main__":
    main()
