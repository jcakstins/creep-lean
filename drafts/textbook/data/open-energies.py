"""Data for the graphs of chapters 7 and 8. It writes data/open-energies.json and prints the table:
uv run --no-project --with numpy --with scipy python data/open-energies.py

Apparent activation energies of the minimum creep rate (Q) and of the reciprocal time to rupture (Q_t) at an equal ratio of
stress to shear modulus, for every heat of drafts/creep-data/creep-tests.csv with at least 15 tests at three temperatures or
more below 800 °C (criterion P18 of drafts/rupture-time-scale/plan.md). Shear modulus: Frost and Ashby 1982, Table 8.1.
Ordinary least squares, one standard error, scatter of the tests taken as independent.

Exponents after increments of stress in a T91 tube (data/exponent-data-changes.json): common slope of ln n_i against the
logarithm of the stress at 665 and 700 °C, with one constant for each temperature, weighted with the standard errors.
"""

import csv
import json
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import t as student

HERE = Path(__file__).parent
GAS = 8.314462618e-3  # kJ/(mol K)
START, SLOPE = 8.1e4, {"austenite": -0.85, "ferrite": -1.09}  # modulus at 300 K in MPa, slope over 1810 K
NAMES = {"304": "Type 304", "316": "Type 316", "mod. 9Cr-1Mo": "Grade 91", "2.25Cr-1Mo": "2.25Cr-1Mo"}


def modulus(kelvin, kind):
    return START * (1 + SLOPE[kind] * (kelvin - 300) / 1810)


def theta(kelvin, kind):
    return -GAS * kelvin**2 * START * SLOPE[kind] / 1810 / modulus(kelvin, kind)


def regression(terms, y):
    c, *_ = np.linalg.lstsq(terms, y, rcond=None)
    left = y - terms @ c
    free = len(y) - terms.shape[1]
    return c, np.sqrt(np.diag(np.linalg.inv(terms.T @ terms)) * (left @ left) / free), free


tests = defaultdict(list)
with (HERE.parents[1] / "creep-data/creep-tests.csv").open(encoding="utf-8") as file:
    for r in csv.DictReader(line for line in file if not line.startswith("#")):
        if r["rupture_h"] and r["rate_percent_per_h"] and not r["duplicate_of"] and not r["exclude"] and float(r["celsius"]) < 800:
            name = r["heat"] + (f", {r['condition']}" if r["condition"] not in ("", "annealed") else "")
            tests[r["source"], r["steel"], name, r["aged_h"]].append(
                (float(r["celsius"]), float(r["stress_MPa"]), float(r["rate_percent_per_h"]) / 100, float(r["rupture_h"]))
            )

found, points, growth = [], {}, []
for (source, steel, heat, _), rows in tests.items():
    if len(rows) < 15 or len({r[0] for r in rows}) < 3:
        continue
    kind = "austenite" if steel.startswith("3") else "ferrite"
    celsius, stress, rate, life = np.array(rows).T
    kelvin = celsius + 273.15
    ease = -1 / GAS * (1 / kelvin - 1 / kelvin.mean())
    at = [np.ones(len(rows)), np.log(stress / modulus(kelvin, kind)), ease]
    (cr, er, _), (cl, el, _), (cp, ep, free) = (regression(np.column_stack(at), y) for y in (np.log(rate), -np.log(life), np.log(rate * life)))
    limit = student.ppf(0.975, free)
    allowed = []  # theta with which one factor is not excluded at the level of 5 %, None if not bounded
    for value in np.arange(-100, 1001, 1.0):
        c, e, _ = regression(np.column_stack([at[0], np.log(stress) + value * ease, ease]), np.log(rate * life))
        if abs(c[2]) <= limit * e[2]:
            allowed.append(value)
    key = f"{NAMES[steel]}, {heat}"
    found.append(
        dict(name=key, steel=NAMES[steel], source=source, tests=len(rows), low=int(celsius.min()), high=int(celsius.max()),
             n=cr[1], n_error=er[1], q=cr[2], q_error=er[2], nt=cl[1], nt_error=el[1], qt=cl[2], qt_error=el[2],
             difference=cp[2], error=ep[2], dn=cp[1], dn_error=ep[1], theta=theta(kelvin.mean(), kind),
             allowed=[int(min(allowed)), int(max(allowed))] if allowed and min(allowed) > -100 and max(allowed) < 1000 else None,
             verdict="prediction" if cp[2] > 2 * ep[2] else "contradiction" if cp[2] < -2 * ep[2] or ep[2] < 30 else "undecided")
    )  # fmt: skip
    for p in (2 / 3, 1):  # energy of cavity growth if cavities form in proportion to the creep rate, OpenNotes.growthEnergy
        c, e, _ = regression(np.column_stack(at), -(1 + 1 / p) * np.log(life) - np.log(rate) / p)
        growth.append([key, NAMES[steel], round(p, 2), round(float(c[2]), 1), round(float(e[2]), 1)])
    if heat in ("796P", "HEDL-2990", "F6", "0.135 % C"):
        points[heat] = {
            "name": key, "slopes": [round(float(v), 4) for v in cp], "mean": float(kelvin.mean()), "kind": SLOPE[kind],
            "tests": [[int(a), round(float(b / modulus(a + 273.15, kind) * 1e3), 4), float(f"{c:.4g}"), float(f"{d:.5g}")] for a, b, c, d in rows],
        }  # fmt: skip
order = {n: i for i, n in enumerate(NAMES.values())}
found.sort(key=lambda f: (order[f["steel"]], -f["tests"]))
for f in found:
    for k, v in f.items():
        if isinstance(v, float):
            f[k] = round(v, 2)
    print(f"{f['name']:28} {f['source']:14} {f['tests']:3} {f['low']}-{f['high']}  n {f['n']:.1f}±{f['n_error']:.1f} Q {f['q']:.0f}±{f['q_error']:.0f}  nt {f['nt']:.1f}±{f['nt_error']:.1f} Qt {f['qt']:.0f}±{f['qt_error']:.0f}  dQ {f['difference']:.0f}±{f['error']:.0f}  dn {f['dn']:.2f}±{f['dn_error']:.2f}  theta {f['theta']:.1f} allowed {f['allowed']} {f['verdict']}")  # fmt: skip
verdicts = {v: sum(f["verdict"] == v for f in found) for v in ("prediction", "contradiction", "undecided")}
print(len(found), "heats:", verdicts)

top = bottom = 0.0
changes = json.loads((HERE / "exponent-data-changes.json").read_text(encoding="utf-8"))["specimens"]
for rows in (changes["665"], changes["700"]):
    x, y, e = np.array([[np.log(r[0]), np.log(r[2]), r[3]] for r in rows]).T
    w = e**-2
    x, y = x - np.average(x, weights=w), y - np.average(y, weights=w)
    top, bottom = top + np.sum(w * x * y), bottom + np.sum(w * x * x)
slope = [round(float(top / bottom), 2), round(float(bottom**-0.5), 2)]
print("d ln n_i / d ln stress in the T91 tube:", slope)
growth = [g for g in growth if g[1].startswith("Type")]
for g in growth:
    print("growth of cavities:", *g)
page = HERE.parent / "pages/rupture-time-scale.html"
if page.exists():
    head, rest = page.read_text(encoding="utf-8").split("<!-- heats -->")
    cells = []
    for f in found:
        allowed = "not limited" if f["allowed"] is None else "{} to {}".format(*f["allowed"])
        values = (f["tests"], f"{f['low']} to {f['high']}", f"{f['n']:.1f}", f"{f['nt']:.1f}", f"{f['q']:.0f} ± {f['q_error']:.0f}", f"{f['qt']:.0f} ± {f['qt_error']:.0f}", f"{f['difference']:.0f} ± {f['error']:.0f}", allowed)
        cells.append(f"<tr><td>{f['name']}</td>" + "".join(f'<td class="n">{v}</td>' for v in values) + "</tr>")
    page.write_text(head + "<!-- heats -->\n" + "\n".join(cells) + "\n<!-- end of heats -->" + rest.split("<!-- end of heats -->")[1], encoding="utf-8")
page = HERE.parent / "pages/open-questions.html"
if page.exists():
    head, rest = page.read_text(encoding="utf-8").split("<!-- growth -->")
    values = {}
    for name, _, p, q, e in growth:
        values.setdefault(name, []).append(f'<td class="n">{q:.0f} ± {e:.0f}</td>')
    cells = [f"<tr><td>{f['name']}</td>" + "".join(values[f["name"]]) + "</tr>" for f in found if f["name"] in values]
    page.write_text(head + "<!-- growth -->\n" + "\n".join(cells) + "\n<!-- end of growth -->" + rest.split("<!-- end of growth -->")[1], encoding="utf-8")
(HERE / "open-energies.json").write_text(json.dumps({"heats": found, "verdicts": verdicts, "slope": slope, "growth": growth, "points": points}, separators=(",", ":"), ensure_ascii=False) + "\n", encoding="utf-8")
