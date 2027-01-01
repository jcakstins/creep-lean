"""Creep rate and rupture in individual tests, and exponents in one T91 tube. From drafts/textbook:
uv run data/open-energies.py

It writes data/open-energies.json and the tables between the marks <!-- name --> and <!-- end of
name --> of the pages in TABLES, and it stops if a number in the text of a page (`said`) is not the
calculated one.

Apparent activation energies of the minimum creep rate (Q) and of the reciprocal time to rupture
(Q_t) at an equal ratio of stress to shear modulus, for every heat of
drafts/creep-data/creep-tests.csv with at least 15 tests of one source in one condition, at three
temperatures or more below 800 °C (criterion P18 of drafts/rupture-time-scale/plan.md, with G in the
place of E). The products of a heat are taken together. Shear modulus: Frost and Ashby 1982, Table
8.1. Ordinary least squares, one standard error, scatter of the tests taken as independent and of
equal size. Ranges of theta: Fieller's limits at the level of 95 %.

Exponents after increments of stress in a T91 tube (data/exponent-data-changes.json): common slope
of ln n_i against the logarithm of the stress at 665 and 700 °C, with one constant for each
temperature, weighted with the standard errors.
"""

import json
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
from common.constants import GAS, KELVIN, modulus, theta_modulus
from common.tables import creep_tests
from scipy.stats import chi2
from scipy.stats import f as fisher
from scipy.stats import t as student

HERE = Path(__file__).parent
PAGES = HERE.parent / "pages"
STEELS = {
    "304": "Type 304",
    "316": "Type 316",
    "mod. 9Cr-1Mo": "Grade 91",
    "2.25Cr-1Mo": "2.25Cr-1Mo",
}
# criterion P18: tests, temperatures, °C, and the error in kJ/mol that makes a value a contradiction
LEAST, LEAST_TEMPERATURES, LIMIT, SMALL = 15, 3, 800, 30
# heats with results that were known in an earlier form when P18 was written
KNOWN = {"HEDL-2990", "F2", "F4", "F6", "F9"}
# heats of the graph rupture-product
DRAWN = {"Type 304, 796", "Type 316, HEDL-2990", "Grade 91, F6", "2.25Cr-1Mo, 0.135 % C"}
TABLES = {
    "heats": "rupture-data",
    "products": "rupture-data",
    "stability": "rupture-data",
    "growth": "open-rates",
}


class Heat:
    """Tests with a minimum creep rate and a time to rupture, and the regressions of their
    logarithms."""

    def __init__(self, rows, doubtful=()):
        self.rows = rows
        self.withall = Heat([*rows, *doubtful]) if doubtful else None
        self.steel = STEELS[rows[0]["steel"]]
        self.kind = "austenite" if self.steel.startswith("Type") else "ferrite"
        marks = {r["heat"] for r in rows}
        self.mark = marks.pop() if len(marks) == 1 else rows[0]["heat_id"].split("-")[-1]
        self.name = f"{self.steel}, {self.mark}"
        columns = ("celsius", "stress_MPa", "rate_percent_per_h", "rupture_h")
        table = np.array([[float(r[c]) for c in columns] for r in rows])
        self.celsius, self.stress, percent, self.life = table.T
        self.rate = percent / 100
        self.kelvin = self.celsius + KELVIN
        self.load = np.log(self.stress / modulus(self.kelvin, self.kind))
        self.centre = 1 / np.mean(1 / self.kelvin)
        # the coefficient of this term is an activation energy
        self.ease = -1 / GAS * (1 / self.kelvin - 1 / self.centre)
        self.product = np.log(self.rate * self.life)

    def fit(self, y, *more, load=None):
        """Coefficients, standard errors, covariance, degrees of freedom and sum of squares of a
        constant, the load, the temperature and more."""
        load = self.load if load is None else load
        terms = np.column_stack([np.ones(len(y)), load, self.ease, *more])
        c = np.linalg.lstsq(terms, y, rcond=None)[0]
        left, free = y - terms @ c, len(y) - terms.shape[1]
        cover = np.linalg.inv(terms.T @ terms) * (left @ left) / free
        return c, np.sqrt(np.diag(cover)), cover, free, left @ left

    def difference(self, *more):
        """Q - Q_t at constant ratio of stress to shear modulus, with its standard error."""
        c, e, *_ = self.fit(self.product, *more)
        return [float(c[2]), float(e[2])]

    def at_stress(self):
        """Differences of the exponents and of the energies at constant stress, covariance, degrees
        of freedom."""
        c, _, cover, free, _ = self.fit(self.product, load=np.log(self.stress))
        return c[1:], cover[1:, 1:], free

    def distance(self, theta):
        """Distance of Q - Q_t from theta (n - n_t) in standard errors."""
        c, cover, _ = self.at_stress()
        w = np.array([-theta, 1])
        return float(w @ c / np.sqrt(w @ cover @ w))

    def thetas(self):
        """Values of theta that one factor permits at 95 %: ["inside", a, b], ["outside", a, b] or
        ["all"]."""
        c, v, free = self.at_stress()
        k = student.ppf(0.975, free) ** 2
        p = [c[0] ** 2 - k * v[0, 0], -2 * (c[0] * c[1] - k * v[0, 1]), c[1] ** 2 - k * v[1, 1]]
        if p[1] ** 2 < 4 * p[0] * p[2]:
            return ["all"]
        return ["inside" if p[0] > 0 else "outside", *(float(x) for x in sorted(np.roots(p).real))]

    def only(self, keep):
        return Heat([r for r, k in zip(self.rows, keep, strict=True) if k])

    def span(self):
        """Number of tests, lowest and highest temperature in °C."""
        low, high = int(self.celsius.min()), int(self.celsius.max())
        return {"tests": len(self.rows), "low": low, "high": high}


def verdict(value, error):
    if value > 2 * error:
        return "met"
    return "contradicted" if value < -2 * error or error < SMALL else "undecided"


def permitted(limits):
    """The permitted values of theta that are not below zero, in words."""
    kind, *ends = limits
    if kind == "all":
        return "not limited"
    low, high = ends
    if kind == "inside":
        if high < 0:
            return "none"
        return f"{low:.0f} to {high:.0f}" if low > 0.5 else f"below {high:.0f}"
    return f"above {high:.0f}" if low < 0 else f"below {low:.0f} or above {high:.0f}"


def pm(pair):
    return f"{pair[0]:.0f} ± {pair[1]:.0f}".replace("-", "−")


def heading(text):
    print(f"--- {text}")


# --- the tests


def complete(r):
    """The test has a rupture and a creep rate without doubt."""
    return bool(r["rupture_h"] and r["rate_percent_per_h"] and not r["exclude"])


def enough(rows):
    return len(rows) >= LEAST and len({r["celsius"] for r in rows}) >= LEAST_TEMPERATURES


def groups():
    """The tests of each source, steel, heat and condition below 800 °C."""
    found = defaultdict(list)
    for r in creep_tests():
        if r["steel"] in STEELS and float(r["celsius"]) < LIMIT:
            heat = r["heat_id"] or r["heat"]
            found[r["source"], r["steel"], heat, r["condition"], r["aged_h"]].append(r)
    return found


def all_heats(everything):
    """The heats of criterion P18, and the numbers of their tests that are left out."""
    heats, left = [], Counter()
    for rows in everything.values():
        used = [r for r in rows if complete(r)]
        if not enough(used):
            continue
        doubtful = [r for r in rows if r["rupture_h"] and r["exclude"]]
        ruptured = [r for r in rows if r["rupture_h"]]
        left["not ruptured"] += len(rows) - len(ruptured)
        left["without rate"] += sum(not r["rate_percent_per_h"] for r in ruptured)
        left["doubtful rate"] += len(doubtful)
        heats.append(Heat(used, doubtful))
    order = list(STEELS.values())
    return sorted(heats, key=lambda h: (order.index(h.steel), -len(h.rows))), left


def several_sources(everything, heats):
    """Heats with the tests of more than one source: number of tests, Q - Q_t and its error."""
    together = defaultdict(list)
    for (_, *key), rows in everything.items():
        together[tuple(key)] += [r for r in rows if complete(r)]
    used = {r["id"] for h in heats for r in h.rows}
    found = {}
    for rows in together.values():
        if enough(rows) and any(r["id"] not in used for r in rows):
            h = Heat(rows)
            found[h.name] = [len(rows), *h.difference()]
    return found


# --- the evaluation


def result(h):
    """Exponents, activation energies and the difference Q - Q_t of a heat, with its stability."""
    (cr, er, *_), (cl, el, *_) = h.fit(np.log(h.rate)), h.fit(-np.log(h.life))
    value = h.difference()
    shorter = []  # with the tests of one temperature left out
    for c in sorted(set(h.celsius)):
        part = h.only(h.celsius != c)
        if len(set(part.celsius)) > 1:
            shorter.append([int(c), *part.difference()])
    return {
        "name": h.name,
        "steel": h.steel,
        "known": h.mark in KNOWN,
        **h.span(),
        "n": [cr[1], er[1]],
        "q": [cr[2], er[2]],
        "nt": [cl[1], el[1]],
        "qt": [cl[2], el[2]],
        "difference": value,
        "verdict": verdict(*value),
        "thetas": h.thetas(),
        "shorter": shorter,
        "weakest": min(shorter, key=lambda s: s[1] / s[2]),
        "curved": h.difference(h.load**2),
        "doubtful": h.withall.difference() if h.withall else None,
    }


def count(key, some):
    values = Counter(verdict(*(f[key] or f["difference"])) for f in some)
    return {v: values[v] for v in ("met", "undecided", "contradicted")}


def mean(some):
    """Mean of Q - Q_t over the heats and its standard error."""
    values = [f["difference"][0] for f in some]
    return [float(np.mean(values)), float(np.std(values, ddof=1) / len(values) ** 0.5)]


def summary(found, left):
    new = [f for f in found if not f["known"]]
    return {
        "heats": len(found),
        "new": len(new),
        "tests": sum(f["tests"] for f in found),
        "left": dict(left),
        "all": count("difference", found),
        "fresh": count("difference", new),
        "curved": count("curved", found),
        "doubtful": count("doubtful", found),
        "positive": [sum(f["difference"][0] > 0 for f in some) for some in (found, new)],
        "mean": [mean(found), mean(new)],
        "fails": {
            f["name"]: [s for s in f["shorter"] if s[1] <= 2 * s[2]]
            for f in found
            if f["verdict"] == "met" and f["weakest"][1] <= 2 * f["weakest"][2]
        },
    }


def gap(a, b):
    """Difference between two sets of tests in Q - Q_t, and the same in standard errors."""
    (x, e), (y, d) = a.difference(), b.difference()
    return [y - x, (y - x) / (e**2 + d**2) ** 0.5]


def equal_planes(a, b):
    """F test of one plane for two sets of tests: ratio and probability."""
    both = Heat(a.rows + b.rows)
    parts = [s.fit(s.product) for s in (a, b)]
    free, squares = sum(p[3] for p in parts), sum(p[4] for p in parts)
    ratio = (both.fit(both.product)[4] - squares) / 3 / (squares / free)
    return [float(ratio), float(fisher.sf(ratio, 3, free))]


def two_products(whole):
    """The two products of heat 796, also at the temperatures that both have: the tests of each, and
    the comparison."""
    marks = np.array([r["heat"] for r in whole.rows])
    plate, other = whole.only(marks == "796P"), whole.only(marks == "K796")
    low, high = other.celsius.min(), other.celsius.max()
    short = plate.only((plate.celsius >= low) & (plate.celsius <= high))
    sets = {
        "All products": whole,
        "Product 796P": plate,
        "Product 796P, temperatures of K796": short,
        "Product K796": other,
    }
    compared = {
        "gap": gap(plate, other),
        "gap_short": gap(short, other),
        "fisher": equal_planes(short, other),
        "sets": [
            {"name": n, **s.span(), "difference": s.difference(), "thetas": s.thetas()}
            for n, s in sets.items()
        ],
    }
    return plate, other, compared


def one_theta(heats):
    """The theta with which one factor describes all heats best, and the probability of the sum."""
    grid = np.arange(0, 200, 0.1)
    sums = [sum(h.distance(t) ** 2 for h in heats) for t in grid]
    return {
        "theta": float(grid[np.argmin(sums)]),
        "sum": min(sums),
        "p": float(chi2.sf(min(sums), len(heats) - 1)),
    }


def cavity_growth(h):
    """Energy of cavity growth if cavities form in proportion to the creep rate, for p = 2/3 and 1:
    OpenNotes.growthEnergy."""
    found = []
    for p in (2 / 3, 1):
        c, e, *_ = h.fit(-(1 + 1 / p) * np.log(h.life) - np.log(h.rate) / p)
        found.append([float(c[2]), float(e[2])])
    return found


def below_diffusion(h):
    """By how much the energy of a rate of diffusion, which goes as D stress/T, lies below that of
    the coefficient D at a constant stress/G and the mean temperature of the tests, in kJ/mol."""
    return round(float(GAS * h.centre + theta_modulus(h.centre, h.kind)), 2)


def tube_slope():
    """d ln n_i / d ln stress in the T91 tube, with its standard error."""
    path = HERE / "exponent-data-changes.json"
    specimens = json.loads(path.read_text(encoding="utf-8"))["specimens"]
    top = bottom = 0.0
    for rows in (specimens["665"], specimens["700"]):
        x, y, e = np.array([[np.log(r[0]), np.log(r[2]), r[3]] for r in rows]).T
        w = e**-2
        x, y = x - np.average(x, weights=w), y - np.average(y, weights=w)
        top, bottom = top + np.sum(w * x * y), bottom + np.sum(w * x * x)
    return [float(top / bottom), float(bottom**-0.5)]


# --- the pages


def table(rows):
    lines = []
    for first, *values in rows:
        cells = "".join(f'<td class="n">{v}</td>' for v in values)
        lines.append(f"<tr><td>{first}</td>{cells}</tr>")
    # a value and its error stay on one line
    return "\n".join(lines).replace(" ± ", "\u00a0±\u00a0")


def heat_row(f):
    return [
        f["name"],
        f["tests"],
        f"{f['low']}–{f['high']}",
        *(f"{f[k][0]:.1f}" for k in ("n", "nt")),
        *(pm(f[k]) for k in ("q", "qt", "difference")),
        f["verdict"],
        permitted(f["thetas"]),
    ]


def product_row(s):
    celsius = f"{s['low']}–{s['high']}"
    return [s["name"], s["tests"], celsius, pm(s["difference"]), permitted(s["thetas"])]


def stability_row(f):
    celsius, *pair = f["weakest"]
    return [
        f["name"],
        pm(f["difference"]),
        f"{pm(pair)} (without {celsius} °C)",
        pm(f["curved"]),
        pm(f["doubtful"]) if f["doubtful"] else "",
    ]


def write_tables(tables):
    for name, page in TABLES.items():
        path = PAGES / f"{page}.html"
        text, mark, end = path.read_text("utf-8"), f"<!-- {name} -->", f"<!-- end of {name} -->"
        before, after = text.split(mark)[0], text.split(end)[1]
        path.write_text(f"{before}{mark}\n{tables[name]}\n{end}{after}", encoding="utf-8")


def said_on_rupture_data(heats, found, outcome, products, joint, sources):
    """Parts of sentences of the page rupture-data with calculated numbers."""
    by = {f["name"].split(", ", 1)[1]: f for f in found}
    both, fresh, left = outcome["all"], outcome["fresh"], outcome["left"]
    everyone, unknown = (pm(pair) for pair in outcome["mean"])
    falls = [theta_modulus(k, h.kind) for h in heats for k in h.kelvin]
    tests, *pair = sources["Type 316, 8092297"]
    f2, f4 = by["F2"]["thetas"], by["F4"]["thetas"]
    fails = ", ".join(f.split(", ")[1] for f in outcome["fails"] if "91" in f)
    allowed = {k: permitted(by[k]["thetas"]) for k in ("813", "796", "697")}
    seen = by["796"]
    exponents, energies = (seen[a][0] / seen[b][0] for a, b in (("nt", "n"), ("qt", "q")))
    return [
        f"individual creep tests on {len(found)} heats",
        f"The {len(found)} heats have {outcome['tests']} tests",
        f"{left['not ruptured']} tests without rupture, {left['without rate']} tests without a "
        f"creep rate and {left['doubtful rate']} tests with a doubtful",
        f"The prediction is met by {both['met']} of {len(found)} heats",
        f"heat 72768, with {pm(by['72768']['difference'])} kJ/mol",
        f"Of the {outcome['new']} heats whose results were not known before, {fresh['met']} meet "
        f"the prediction, {fresh['undecided']} are undecided and {fresh['contradicted']}",
        f"The mean over the heats is {everyone} kJ/mol, and {unknown} kJ/mol for the "
        f"{outcome['new']} heats",
        f"differ by {products['gap'][1]:.1f} standard errors, and by "
        f"{products['gap_short'][1]:.1f} standard errors",
        f"Equal planes [[:e1]] for both products in this range have the probability "
        f"$p={products['fisher'][1] * 1e6:.0f}\\cdot10^{{-6}}$",
        f"for which $\\strengthdrop$ is {min(falls):.0f} to {max(falls):.0f} kJ/mol",
        f"then has {tests} tests and {pm(pair)} kJ/mol",
        f"the count is {outcome['doubtful']['met']} of {len(found)}",
        f"The count remains {outcome['curved']['met']} of {len(found)}",
        f"F4 permits {f4[1]:.1f} to {f4[2]:.1f} and F2 {f2[1]:.1f} to {f2[2]:.0f} kJ/mol",
        f"at best {joint['theta']:.1f} kJ/mol, has the probability $p={joint['p']:.2f}$",
        f"fall to two standard errors or below when one temperature is left out: {fails}",
        f"Heat 813 permits {allowed['813']} kJ/mol, heat 796 {allowed['796']} and heat 697 "
        f"{allowed['697']}",
        f"\\ruptureexponent/n={exponents:.2f}$",
        f"\\ruptureenergy/Q={energies:.2f}$",
    ]


def said_elsewhere(lives, plate, outcome, products, slope):
    """Page -> parts of sentences with calculated numbers."""
    count, met = outcome["heats"], outcome["all"]["met"]
    rate, life = (plate.fit(y)[0][2] for y in (np.log(plate.rate), -np.log(plate.life)))
    _, first, _, second = (s["difference"][0] for s in products["sets"])
    return {
        "common-factor": [
            f"if {rate:.0f} kJ/mol, the energy of the creep rate of product 796P",
            f"is used in place of {life:.0f} kJ/mol",
        ],
        "rupture-time-scale": [
            f"{np.sum(lives > 1e4)} of the {outcome['tests']} tests",
            f"longer than 10,000 h, and the median of the lives is {np.median(lives):.0f} h",
            f"individual creep tests on {count} heats",
            f"in {met} of {count} heats",
            f"positive in all {outcome['positive'][0]} heats",
            f"Its mean over the heats is {pm(outcome['mean'][0])} kJ/mol",
        ],
        "open-rates": [
            f"in all {outcome['positive'][0]} heats evaluated, and by more than two standard "
            f"errors in {met} of them",
            f"{first:.0f} kJ/mol for one and {second:.0f} kJ/mol for the other, which is "
            f"{products['gap'][1]:.1f} standard errors apart",
        ],
        "open-exponent": [f"= {slope[0]:.2f}\\pm{slope[1]:.2f}$"],
    }


def check(said):
    """Every calculated number of `said` stands in the text of its page."""
    pages = {page: (PAGES / f"{page}.html").read_text(encoding="utf-8") for page in said}
    missing = [(page, t) for page, parts in said.items() for t in parts if t not in pages[page]]
    assert not missing, missing


# --- the data of the graphs


def brief(x):
    """Two decimals."""
    if isinstance(x, float):
        return round(x, 2)
    if isinstance(x, list | tuple):
        return [brief(v) for v in x]
    return {k: brief(v) for k, v in x.items()} if isinstance(x, dict) else x


def points(h):
    """The tests of a heat and the plane through them: temperature in °C, 1000 times stress over
    modulus, creep rate, time to rupture."""
    tests = zip(h.celsius, h.load, h.rate, h.life, strict=True)
    return {
        "slopes": [round(float(v), 4) for v in h.fit(h.product)[0]],
        "mean": float(h.centre),
        "tests": [
            [int(c), round(float(np.exp(s) * 1e3), 4), float(f"{r:.4g}"), float(f"{t:.5g}")]
            for c, s, r, t in tests
        ],
    }


def main():
    everything = groups()
    heats, left = all_heats(everything)

    heading("the heats")
    found = [result(h) for h in heats]
    for f in found:
        exponents = " ".join(f"{k} {pm(f[k])}" for k in ("n", "q", "nt", "qt", "difference"))
        print(f"{f['name']:24}{f['tests']:4} {f['low']}-{f['high']} {exponents} {f['verdict']}")
        limits = [round(x, 1) for x in f["thetas"][1:]]
        doubtful = f["doubtful"] and pm(f["doubtful"])
        print(
            f"{'':28} theta {permitted(f['thetas'])} {limits} weakest {f['weakest'][0]}: "
            f"{pm(f['weakest'][1:])} curved {pm(f['curved'])} doubtful {doubtful}"
        )
    outcome = summary(found, left)
    print(json.dumps(outcome, ensure_ascii=False, indent=1))
    lives = np.concatenate([h.life for h in heats])
    print(
        f"lives in h: median {np.median(lives):.0f}, above 10,000: {np.sum(lives > 1e4)}, "
        f"longest {lives.max():.0f}"
    )

    heading("the products of heat 796")
    plate, other, products = two_products(next(h for h in heats if h.mark == "796"))
    print(json.dumps(products, ensure_ascii=False, indent=1))

    heading("one theta for Grade 91, and heats of more than one source")
    joint = one_theta([h for h in heats if h.steel == "Grade 91"])
    sources = several_sources(everything, heats)
    print(joint, sources)

    heading("growth of cavities, and the exponent in a T91 tube")
    growth = [(h.name, *map(pm, cavity_growth(h))) for h in heats if h.kind == "austenite"]
    slope = tube_slope()
    print(growth, slope)

    write_tables(
        {
            "heats": table(map(heat_row, found)),
            "products": table(map(product_row, products["sets"])),
            "stability": table(map(stability_row, found)),
            "growth": table(growth),
        }
    )
    assert outcome["positive"] == [outcome["heats"], outcome["new"]]
    assert len(outcome["fails"]) == 5
    page = said_on_rupture_data(heats, found, outcome, products, joint, sources)
    check({"rupture-data": page, **said_elsewhere(lives, plate, outcome, products, slope)})

    keys = ("name", "steel", "known", "tests", "difference", "thetas", "verdict")
    data = {
        "heats": [{k: f[k] for k in keys} for f in found],
        "cavities": [
            {
                "name": h.name,
                "q": f["q"],
                "qt": f["qt"],
                "growth": cavity_growth(h),
                "below diffusion": below_diffusion(h),
            }
            for h, f in zip(heats, found, strict=True)
            if h.kind == "austenite"
        ],
        "products": products["sets"][1::2],
        "slope": slope,
    }
    data = brief(data) | {"points": {h.name: points(h) for h in heats if h.name in DRAWN}}
    data["pair"] = {f"Product {h.mark}": points(h) for h in (plate, other)}
    text = json.dumps(data, separators=(",", ":"), ensure_ascii=False)
    (HERE / "open-energies.json").write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
