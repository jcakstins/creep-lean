"""Creep rate and rupture in individual tests, and exponents in one T91 tube. From drafts/textbook:
uv run --no-project --with numpy --with scipy python data/open-energies.py

It writes data/open-energies.json and the tables between the marks <!-- name --> and <!-- end of name --> of the pages in TABLES,
and it stops if a number in the text of a page (SAID) is not the calculated one.

Apparent activation energies of the minimum creep rate (Q) and of the reciprocal time to rupture (Q_t) at an equal ratio of stress to
shear modulus, for every heat of drafts/creep-data/creep-tests.csv with at least 15 tests of one source in one condition, at three
temperatures or more below 800 °C (criterion P18 of drafts/rupture-time-scale/plan.md, with G in the place of E). The products of a
heat are taken together. Shear modulus: Frost and Ashby 1982, Table 8.1. Ordinary least squares, one standard error, scatter of the
tests taken as independent and of equal size. Ranges of theta: Fieller's limits at the level of 95 %.

Exponents after increments of stress in a T91 tube (data/exponent-data-changes.json): common slope of ln n_i against the logarithm of
the stress at 665 and 700 °C, with one constant for each temperature, weighted with the standard errors.
"""

import csv
import json
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import chi2
from scipy.stats import f as fisher
from scipy.stats import t as student

HERE = Path(__file__).parent
GAS = 8.314462618e-3  # kJ/(mol K)
START, SLOPE = 8.1e4, {"austenite": -0.85, "ferrite": -1.09}  # modulus at 300 K in MPa, slope over 1810 K
STEELS = {"304": "Type 304", "316": "Type 316", "mod. 9Cr-1Mo": "Grade 91", "2.25Cr-1Mo": "2.25Cr-1Mo"}
LEAST, LEAST_TEMPERATURES, LIMIT, SMALL = 15, 3, 800, 30  # criterion P18: tests, temperatures, °C, and kJ/mol of a contradiction
KNOWN = {"HEDL-2990", "F2", "F4", "F6", "F9"}  # heats with results that were known in an earlier form when P18 was written
DRAWN = {"Type 304, 796", "Type 316, HEDL-2990", "Grade 91, F6", "2.25Cr-1Mo, 0.135 % C"}  # heats of the graph rupture-product
TABLES = {"heats": "rupture-data", "products": "rupture-data", "stability": "rupture-data", "growth": "open-rates"}


class Heat:
    """Tests with a minimum creep rate and a time to rupture, and the regressions of their logarithms."""

    def __init__(self, rows):
        self.rows = rows
        self.steel = STEELS[rows[0]["steel"]]
        self.kind = "austenite" if self.steel.startswith("Type") else "ferrite"
        marks = {r["heat"] for r in rows}
        self.mark = marks.pop() if len(marks) == 1 else rows[0]["heat_id"].split("-")[-1]
        self.name = f"{self.steel}, {self.mark}"
        columns = ("celsius", "stress_MPa", "rate_percent_per_h", "rupture_h")
        self.celsius, self.stress, self.rate, self.life = np.array([[float(r[c]) for c in columns] for r in rows]).T
        self.rate = self.rate / 100
        self.kelvin = self.celsius + 273.15
        self.load = np.log(self.stress / self.modulus(self.kelvin))
        self.centre = 1 / np.mean(1 / self.kelvin)
        self.ease = -1 / GAS * (1 / self.kelvin - 1 / self.centre)  # its coefficient is an activation energy
        self.product = np.log(self.rate * self.life)

    def modulus(self, kelvin):
        return START * (1 + SLOPE[self.kind] * (kelvin - 300) / 1810)

    def fit(self, y, *more, load=None):
        """Coefficients, standard errors, covariance and degrees of freedom of a constant, the load, the temperature and more."""
        terms = np.column_stack([np.ones(len(y)), self.load if load is None else load, self.ease, *more])
        c = np.linalg.lstsq(terms, y, rcond=None)[0]
        left, free = y - terms @ c, len(y) - terms.shape[1]
        cover = np.linalg.inv(terms.T @ terms) * (left @ left) / free
        return c, np.sqrt(np.diag(cover)), cover, free, left @ left

    def difference(self, *more):
        """Q - Q_t at constant ratio of stress to shear modulus, with its standard error."""
        c, e, *_ = self.fit(self.product, *more)
        return [float(c[2]), float(e[2])]

    def at_stress(self):
        """Differences of the exponents and of the energies at constant stress, covariance, degrees of freedom."""
        c, _, cover, free, _ = self.fit(self.product, load=np.log(self.stress))
        return c[1:], cover[1:, 1:], free

    def distance(self, theta):
        """Distance of Q - Q_t from theta (n - n_t) in standard errors."""
        c, cover, _ = self.at_stress()
        w = np.array([-theta, 1])
        return float(w @ c / np.sqrt(w @ cover @ w))

    def thetas(self):
        """Values of theta that one factor permits at 95 %: ["inside", a, b], ["outside", a, b] or ["all"]."""
        c, v, free = self.at_stress()
        k = student.ppf(0.975, free) ** 2
        p = [c[0] ** 2 - k * v[0, 0], -2 * (c[0] * c[1] - k * v[0, 1]), c[1] ** 2 - k * v[1, 1]]
        if p[1] ** 2 < 4 * p[0] * p[2]:
            return ["all"]
        return ["inside" if p[0] > 0 else "outside", *(float(x) for x in sorted(np.roots(p).real))]

    def only(self, keep):
        return Heat([r for r, k in zip(self.rows, keep, strict=True) if k])


def verdict(value, error):
    return "met" if value > 2 * error else "contradicted" if value < -2 * error or error < SMALL else "undecided"


def permitted(limits):
    """The permitted values of theta that are not below zero, in words."""
    if limits[0] == "all" or (limits[0] == "inside" and limits[2] < 0):
        return "not limited" if limits[0] == "all" else "none"
    low, high = limits[1:]
    if limits[0] == "inside":
        return f"{low:.0f} to {high:.0f}" if low > 0.5 else f"below {high:.0f}"
    return f"above {high:.0f}" if low < 0 else f"below {low:.0f} or above {high:.0f}"


def pm(pair):
    return f"{pair[0]:.0f} ± {pair[1]:.0f}".replace("-", "−")


def table(rows):
    lines = ("<tr><td>" + "".join([row[0], "</td>", *(f'<td class="n">{v}</td>' for v in row[1:])]) + "</tr>" for row in rows)
    return "\n".join(lines).replace(" ± ", "\u00a0±\u00a0")  # a value and its error stay on one line


# ------------------------------------------------------------------------------------------------ the tests
everything = defaultdict(list)
with (HERE.parents[1] / "creep-data/creep-tests.csv").open(encoding="utf-8") as file:
    for r in csv.DictReader(line for line in file if not line.startswith("#")):
        if not r["duplicate_of"] and r["steel"] in STEELS and float(r["celsius"]) < LIMIT:
            everything[r["source"], r["steel"], r["heat_id"] or r["heat"], r["condition"], r["aged_h"]].append(r)
heats, left = [], {"not ruptured": 0, "without rate": 0, "doubtful rate": 0}
for rows in everything.values():
    used = [r for r in rows if r["rupture_h"] and r["rate_percent_per_h"] and not r["exclude"]]
    if len(used) < LEAST or len({r["celsius"] for r in used}) < LEAST_TEMPERATURES:
        continue
    h = Heat(used)
    doubtful = [r for r in rows if r["rupture_h"] and r["exclude"]]
    h.withall = Heat(used + doubtful) if doubtful else None
    left["not ruptured"] += sum(not r["rupture_h"] for r in rows)
    left["without rate"] += sum(bool(r["rupture_h"]) and not r["rate_percent_per_h"] for r in rows)
    left["doubtful rate"] += len(doubtful)
    heats.append(h)
order = list(STEELS.values())
heats.sort(key=lambda h: (order.index(h.steel), -len(h.rows)))
by_name = {h.mark: h for h in heats}

# ------------------------------------------------------------------------------------------------ the heats
found = []
for h in heats:
    (cr, er, *_), (cl, el, *_) = h.fit(np.log(h.rate)), h.fit(-np.log(h.life))
    value = h.difference()
    shorter = []  # with the tests of one temperature left out
    for c in sorted(set(h.celsius)):
        part = h.only(h.celsius != c)
        if len(set(part.celsius)) > 1:
            shorter.append([int(c), *part.difference()])
    found.append(
        {
            "name": h.name, "steel": h.steel, "known": h.mark in KNOWN, "tests": len(h.rows), "low": int(h.celsius.min()), "high": int(h.celsius.max()),
            "n": [cr[1], er[1]], "q": [cr[2], er[2]], "nt": [cl[1], el[1]], "qt": [cl[2], el[2]], "difference": value, "verdict": verdict(*value),
            "thetas": h.thetas(), "shorter": shorter, "weakest": min(shorter, key=lambda s: s[1] / s[2]), "curved": h.difference(h.load**2),
            "doubtful": h.withall.difference() if h.withall else None,
        }
    )  # fmt: skip
    f = found[-1]
    print(f"{f['name']:24}{f['tests']:4} {f['low']}-{f['high']} n {pm(f['n'])} Q {pm(f['q'])} nt {pm(f['nt'])} Qt {pm(f['qt'])} dQ {pm(value)} {f['verdict']:12} theta {permitted(f['thetas'])} {[round(x, 1) for x in f['thetas'][1:]]} weakest {f['weakest'][0]}: {pm(f['weakest'][1:])} curved {pm(f['curved'])} doubtful {f['doubtful'] and pm(f['doubtful'])}")  # fmt: skip


def count(key, some):
    values = [verdict(*(f[key] or f["difference"])) for f in some]
    return {v: values.count(v) for v in ("met", "undecided", "contradicted")}


new = [f for f in found if not f["known"]]
outcome = {
    "heats": len(found), "new": len(new), "tests": sum(f["tests"] for f in found), "left": left,
    "all": count("difference", found), "fresh": count("difference", new), "curved": count("curved", found), "doubtful": count("doubtful", found),
    "positive": [sum(f["difference"][0] > 0 for f in some) for some in (found, new)],
    "mean": [[float(np.mean(v)), float(np.std(v, ddof=1) / len(v) ** 0.5)] for v in ([f["difference"][0] for f in some] for some in (found, new))],
    "fails": {f["name"]: [s for s in f["shorter"] if s[1] <= 2 * s[2]] for f in found if f["verdict"] == "met" and f["weakest"][1] <= 2 * f["weakest"][2]},
}  # fmt: skip
print(json.dumps(outcome, ensure_ascii=False, indent=1))

# ------------------------------------------------------------------------------------------------ the products of heat 796
whole = by_name["796"]
marks = np.array([r["heat"] for r in whole.rows])
plate, other = whole.only(marks == "796P"), whole.only(marks == "K796")
short = plate.only((plate.celsius >= other.celsius.min()) & (plate.celsius <= other.celsius.max()))
apart = [whole.difference(*[(marks == m).astype(float) for m in sorted(set(marks))[1:]])]


def gap(a, b):
    (x, e), (y, d) = a.difference(), b.difference()
    return [y - x, (y - x) / (e**2 + d**2) ** 0.5]


both = Heat(short.rows + other.rows)
parts = [s.fit(s.product) for s in (short, other)]
free = sum(p[3] for p in parts)
ratio = (both.fit(both.product)[4] - sum(p[4] for p in parts)) / 3 / (sum(p[4] for p in parts) / free)
products = {
    "rows": [["Product 796P", plate], ["Product 796P, temperatures of K796", short], ["Product K796", other]],
    "gap": gap(plate, other), "gap_short": gap(short, other), "fisher": [float(ratio), float(fisher.sf(ratio, 3, free))], "apart": apart[0],
}  # fmt: skip
sets = [["All products", whole], *products.pop("rows")]
print({**products, "sets": [(n, len(s.rows), pm(s.difference()), s.thetas()) for n, s in sets]})
products["sets"] = [
    {"name": n, "tests": len(s.rows), "low": int(s.celsius.min()), "high": int(s.celsius.max()), "difference": s.difference(), "thetas": s.thetas()} for n, s in sets
]  # fmt: skip

# ------------------------------------------------------------------------------------------------ one theta for Grade 91
grade = [h for h in heats if h.steel == "Grade 91"]
grid = np.arange(0, 200, 0.1)
sums = [sum(h.distance(t) ** 2 for h in grade) for t in grid]
joint = {"theta": float(grid[np.argmin(sums)]), "sum": min(sums), "p": float(chi2.sf(min(sums), len(grade) - 1))}
print("Grade 91, one theta:", joint)
# heats of two sources taken together
together = defaultdict(list)
for (_, steel, key, condition, aged), rows in everything.items():
    together[steel, key, condition, aged] += [r for r in rows if r["rupture_h"] and r["rate_percent_per_h"] and not r["exclude"]]
names = {(r["source"], r["id"]) for h in heats for r in h.rows}
sources = {}
for rows in together.values():
    if len(rows) >= LEAST and len({r["celsius"] for r in rows}) >= LEAST_TEMPERATURES and any((r["source"], r["id"]) not in names for r in rows):
        h = Heat(rows)
        sources[h.name] = [len(rows), *h.difference()]
print("heats of more than one source:", sources)

# ------------------------------------------------------------------------------------------------ cavities, and the exponent in a T91 tube
growth = []
for h in heats:
    if h.kind == "austenite":  # energy of cavity growth if cavities form in proportion to the creep rate, OpenNotes.growthEnergy
        row = [h.name]
        for p in (2 / 3, 1):
            c, e, *_ = h.fit(-(1 + 1 / p) * np.log(h.life) - np.log(h.rate) / p)
            row.append([float(c[2]), float(e[2])])
        growth.append(row)
        print("growth of cavities:", row[0], *map(pm, row[1:]))
top = bottom = 0.0
changes = json.loads((HERE / "exponent-data-changes.json").read_text(encoding="utf-8"))["specimens"]
for rows in (changes["665"], changes["700"]):
    x, y, e = np.array([[np.log(r[0]), np.log(r[2]), r[3]] for r in rows]).T
    w = e**-2
    x, y = x - np.average(x, weights=w), y - np.average(y, weights=w)
    top, bottom = top + np.sum(w * x * y), bottom + np.sum(w * x * x)
slope = [float(top / bottom), float(bottom**-0.5)]
print("d ln n_i / d ln stress in the T91 tube:", slope)

# ------------------------------------------------------------------------------------------------ results, tables and the numbers in the text
lives = np.concatenate([h.life for h in heats])
print(f"lives in h: median {np.median(lives):.0f}, above 10,000: {np.sum(lives > 1e4)}, longest {lives.max():.0f}")


def row(f):
    exponents, energies = ([f"{f[k][0]:.1f}" for k in ("n", "nt")], [pm(f[k]) for k in ("q", "qt", "difference")])
    return [f["name"], f["tests"], f"{f['low']}–{f['high']}", *exponents, *energies, f["verdict"], permitted(f["thetas"])]


def weak(f):
    c, *pair = f["weakest"]
    return f"{pm(pair)} (without {c} °C)"


tables = {
    "heats": table(map(row, found)),
    "products": table([s["name"], s["tests"], f"{s['low']}–{s['high']}", pm(s["difference"]), permitted(s["thetas"])] for s in products["sets"]),
    "stability": table([f["name"], pm(f["difference"]), weak(f), pm(f["curved"]), pm(f["doubtful"]) if f["doubtful"] else ""] for f in found),
    "growth": table([name, *map(pm, pairs)] for name, *pairs in growth),
}
pages = {name: (HERE.parent / f"pages/{name}.html") for name in set(TABLES.values())}
for name, page in TABLES.items():
    text, mark, end = pages[page].read_text(encoding="utf-8"), f"<!-- {name} -->", f"<!-- end of {name} -->"
    before, after = text.split(mark)[0], text.split(end)[1]
    pages[page].write_text(f"{before}{mark}\n{tables[name]}\n{end}{after}", encoding="utf-8")
by = {f["name"].split(", ", 1)[1]: f for f in found}
both, fresh, seen = outcome["all"], outcome["fresh"], by["796"]
plain = [plate.fit(y)[0][2] for y in (np.log(plate.rate), -np.log(plate.life))]
slopes = [-GAS * k**2 * SLOPE[h.kind] / 1810 / (1 + SLOPE[h.kind] * (k - 300) / 1810) for h in heats for k in h.kelvin]  # theta of the modulus
SAID = {
    "rupture-data": [
        f"individual creep tests on {len(found)} heats",
        f"The {len(found)} heats have {outcome['tests']} tests",
        f"{left['not ruptured']} tests without rupture, {left['without rate']} tests without a creep rate and {left['doubtful rate']} tests with a doubtful",
        f"The prediction is met by {both['met']} of {len(found)} heats",
        f"heat 72768, with {pm(by['72768']['difference'])} kJ/mol",
        f"Of the {len(new)} heats whose results were not known before, {fresh['met']} meet the prediction, {fresh['undecided']} are undecided and {fresh['contradicted']}",
        f"The mean over the heats is {pm(outcome['mean'][0])} kJ/mol, and {pm(outcome['mean'][1])} kJ/mol for the {len(new)} heats",
        f"differ by {products['gap'][1]:.1f} standard errors, and by {products['gap_short'][1]:.1f} standard errors",
        f"Equal planes (1) for both products in this range have the probability $p={products['fisher'][1] * 1e6:.0f}\\cdot10^{{-6}}$",
        f"for which $\\theta$ is {min(slopes):.0f} to {max(slopes):.0f} kJ/mol",
        f"then has {sources['Type 316, 8092297'][0]} tests and {pm(sources['Type 316, 8092297'][1:])} kJ/mol",
        f"the count is {outcome['doubtful']['met']} of {len(found)}",
        f"The count remains {outcome['curved']['met']} of {len(found)}",
        f"F4 permits {by['F4']['thetas'][1]:.1f} to {by['F4']['thetas'][2]:.1f} and F2 {by['F2']['thetas'][1]:.1f} to {by['F2']['thetas'][2]:.0f} kJ/mol",
        f"at best {joint['theta']:.1f} kJ/mol, has the probability $p={joint['p']:.2f}$", f"fall to two standard errors or below when one temperature is left out: {', '.join(f.split(', ')[1] for f in outcome['fails'] if '91' in f)}",
        f"Heat 813 permits {permitted(by['813']['thetas'])} kJ/mol, heat 796 {permitted(seen['thetas'])} and heat 697 {permitted(by['697']['thetas'])}",
        f"n/n={seen['nt'][0] / seen['n'][0]:.2f}$".replace("n/n", "n_{\\mathrm t}/n"),
        f"Q_{{\\mathrm t}}/Q={seen['qt'][0] / seen['q'][0]:.2f}$",
    ],
    "common-factor": [f"if {plain[0]:.0f} kJ/mol, the energy of the creep rate of product 796P", f"is used in place of {plain[1]:.0f} kJ/mol"],
    "rupture-time-scale": [
        f"{np.sum(lives > 1e4)} of the {outcome['tests']} tests", f"longer than 10,000 h, and the median of the lives is {np.median(lives):.0f} h",
        f"individual creep tests on {len(found)} heats", f"in {both['met']} of {len(found)} heats", f"positive in all {outcome['positive'][0]} heats",
        f"Its mean over the heats is {pm(outcome['mean'][0])} kJ/mol",
    ],
    "open-rates": [
        f"in all {outcome['positive'][0]} heats evaluated, and by more than two standard errors in {both['met']} of them",
        f"{products['sets'][1]['difference'][0]:.0f} kJ/mol for one and {products['sets'][3]['difference'][0]:.0f} kJ/mol for the other, which is {products['gap'][1]:.1f} standard errors apart",
    ],
    "open-exponent": [f"= {slope[0]:.2f}\\pm{slope[1]:.2f}$"],
}  # fmt: skip
missing = [(page, t) for page, texts in SAID.items() for t in texts if t not in (HERE.parent / f"pages/{page}.html").read_text(encoding="utf-8")]
assert outcome["positive"] == [len(found), len(new)] and len(outcome["fails"]) == 5 and not missing, missing


def brief(x):
    return round(x, 2) if isinstance(x, float) else [brief(v) for v in x] if isinstance(x, list | tuple) else {k: brief(v) for k, v in x.items()} if isinstance(x, dict) else x


points = {}
for h in heats:
    if h.name in DRAWN:
        c = h.fit(h.product)[0]
        tests = [[int(a), round(float(np.exp(b) * 1e3), 4), float(f"{r:.4g}"), float(f"{t:.5g}")] for a, b, r, t in zip(h.celsius, h.load, h.rate, h.life, strict=True)]
        points[h.name] = {"slopes": [round(float(v), 4) for v in c], "mean": float(h.centre), "tests": tests}
result = {"heats": [{k: f[k] for k in ("name", "steel", "known", "tests", "difference", "thetas", "verdict")} for f in found], "products": products["sets"][1::2], "slope": slope}
(HERE / "open-energies.json").write_text(json.dumps({**brief(result), "points": points}, separators=(",", ":"), ensure_ascii=False) + "\n", encoding="utf-8")
