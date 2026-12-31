"""Puts the numbers into theory.html: the plate that the reader can change, and the pipe table.

The creep power and C* of the plate come from crack_life.py, as in the table of two tips that move
alike. The pipe table is copied from README.md, so run `python early_creep.py --write` first.

    python theory.py --write
"""

import html
import json
import re
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from crack_life import CUTS, Q, in_steps, symmetric
from scipy.interpolate import CubicSpline

HERE = Path(__file__).parent
EXPONENTS = (3, 10)


def plate() -> dict:
    """Creep power and C* per tip for a crack in the middle, on 101 lengths from 0.1 to 0.6."""
    fine = np.linspace(CUTS[0], CUTS[-1], 101)
    with Pool(4) as pool:
        values = pool.map(symmetric, [(False, float(n), 0.5, c) for n in EXPONENTS for c in CUTS])
    data = {"q": Q, "a": fine.round(4).tolist()}
    for i, n in enumerate(EXPONENTS):
        rows = np.log(values[i * len(CUTS) : (i + 1) * len(CUTS)])
        power, c_star = np.exp(CubicSpline(CUTS, rows)(fine)).T
        life = float(np.trapezoid(c_star**-Q, fine) / 2)
        shares = [
            in_steps(fine[at], power[at], 2) / life
            for at in (np.linspace(0, 100, k + 1).round().astype(int) for k in range(1, 11))
        ]
        data[str(n)] = {
            "omega": [float(f"{v:.5g}") for v in power],
            "c_star": [float(f"{v:.5g}") for v in c_star],
            "life": float(f"{life:.5g}"),
            "shares": [float(f"{s:.4g}") for s in shares],
        }
    return data


def pipe_table() -> str:
    """The table `rings` of README.md in HTML."""
    page = (HERE / "README.md").read_text(encoding="utf-8")
    lines = re.search(r"<!-- rings -->\n(.*?)\n<!--", page, re.DOTALL)[1].splitlines()
    rows = [
        [html.escape(c.strip().replace("\\", "")) for c in x.strip("|").split("|")] for x in lines
    ]
    for row in rows[2:]:
        row[0] = row[0].replace("^0.85", "<sup>0.85</sup>")
        row[1:] = ["none" if float(x.replace(",", "")) < 1 else x for x in row[1:]]
    text = (
        "<table><thead><tr>" + "".join(f"<th>{c}</th>" for c in rows[0]) + "</tr></thead><tbody>\n"
    )
    for row in rows[2:]:
        text += "<tr>" + "".join(f"<td>{c}</td>" for c in row) + "</tr>\n"
    return (text + "</tbody></table>").replace("[8]", "[1]")


def main() -> None:
    parts = {"rings": pipe_table(), "data": json.dumps(plate())}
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
