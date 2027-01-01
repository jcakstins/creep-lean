# ruff: noqa: E501
"""Tests with rapid changes of stress and with previous exposure: P10 and P11 of plan.md, and Tables 11 to 14 of record.md.

`uv run changes.py` prints the tables and compares the one that the textbook shows with results/, in half a
minute. `--write` writes it."""

import math
import sys
from collections import defaultdict

import numpy as np
from common.constants import GAS, KELVIN, modulus
from common.results import Table, keep
from common.tables import read
from compare import DATA, grade91
from scipy.optimize import least_squares

HOURS = (
    0.65,
    2.3,
)  # product of the minimum creep rate in %/h and the time to the minimum or to rupture


class Softening:
    """Description (v) of one product, with a previous exposure."""

    def __init__(self, t, s, y):
        self.low, self.high = (t.min(), s.min()), (t.max(), s.max())
        self.u, self.inverse = np.mean(self.ratio(t, s)), np.mean(1 / t)
        limits = [-60, 0, 1, 0, -40, 0], [30, 20, 60, 40, 20, 15]
        fits = (
            least_squares(
                lambda c: self.rate(t, s, c=c) - y,
                [-9.5, q, 14, 2, k, e],
                bounds=limits,
                max_nfev=200,
            )
            for q in (5, 7.5)
            for k in (-11, -8)
            for e in (2, 4)
        )
        best = min(fits, key=lambda r: r.cost)
        self.c, rest = best.x, len(y) - 6
        self.scatter = math.sqrt(2 * best.cost / rest)
        self.error = self.scatter * math.sqrt(np.linalg.inv(best.jac.T @ best.jac)[2, 2])

    @staticmethod
    def ratio(t, s):
        return np.log(s) - np.log(modulus(t, "ferrite"))

    def rate(self, t, s, aged=None, c=None):
        """ln of the rate in %/h. `aged`: temperature in K, hours and the product of rate and duration."""
        c = self.c if c is None else c
        at = (1 / t - self.inverse) / GAS * 100
        start, held = c[0] - c[1] * at + c[2] * (self.ratio(t, s) - self.u), c[4] - c[5] * at
        before = 0.0
        if aged:
            before = (
                math.exp(c[4] - c[5] * (1 / aged[0] - self.inverse) / GAS * 100) * aged[1] / aged[2]
            )
        z = np.array(start, dtype=float)
        for _ in range(60):  # Newton
            e = np.exp(np.clip(held - z, -50, 50))
            z = z - (z - start - c[3] * np.log(1 + before + e)) / (1 + c[3] * e / (1 + before + e))
        return z

    def factor(self, t, s, aged, hours) -> float:
        """Rate with previous exposure, divided by that without."""
        return math.exp(float(self.rate(t, s, (*aged, hours)) - self.rate(t, s)))

    def covers(self, t, s) -> bool:
        return self.low[0] - 1 <= t <= self.high[0] + 1 and self.low[1] <= s <= self.high[1]


def specimens() -> dict[tuple, dict]:
    """Hayakawa et al.: for each specimen the exponent after increments of stress, 1/(1 - internal stress/stress), its
    relative standard error, and the lowest creep rate in 1/h, from equation (2) of the source."""
    groups = defaultdict(list)
    for r in read(DATA / "increments.csv"):
        key = float(r["celsius"]), float(r["stress"])
        groups[key].append([float(r[k]) for k in ("strain", "internal", "density", "mobility")])
    found = {}
    for (t, s), rows in groups.items():
        strain, internal, density, mobility = np.array(rows).T
        n = np.log(1 / (1 - internal))
        rate = 2 / 2.9**2 * density * 2.49e-10 * mobility.mean() * s * 1e6 * (1 - internal) * 3600
        found[t, s] = {
            "n": math.exp(n.mean()),
            "error": n.std(ddof=1) / math.sqrt(len(n)),
            "count": len(n),
            "rate": rate.min(),
            "mobile": density[rate.argmin()],
            "internal": internal.mean(),
            "rates": rate,
            "strains": strain,
            "values": n,
        }
    return found


def slope(x, y) -> float:
    return float(np.polyfit(x, y, 1)[0])


def changes(scatter: float) -> tuple[str, list]:
    """The exponent after a rapid change and that of the minimum creep rate."""
    lines = [
        "| T, °C | σ, MPa | Increments at | n_i (relative standard error) | Lowest creep rate, 1/h | n_i, mean | n_m | Difference in standard errors |",
        "|---|---|---|---|---|---|---|---|",
    ]
    groups, found = defaultdict(list), []
    for (t, s), r in specimens().items():
        groups[t].append((s, r))
    for t, rows in sorted(groups.items()):
        last = "- | - | -"
        if len(rows) > 2:
            x = np.log([s for s, _ in rows])
            n = np.log([r["n"] for _, r in rows])
            held, held_error = (
                math.exp(n.mean()),
                math.exp(n.mean()) * math.hypot(*(r["error"] for _, r in rows)) / len(n),
            )
            creep = slope(x, np.log([r["rate"] for _, r in rows]))
            creep_error = scatter / math.sqrt(np.sum((x - x.mean()) ** 2))
            apart = (held - creep) / math.hypot(held_error, creep_error)
            last = f"{held:.1f} ± {held_error:.1f} | {creep:.1f} ± {creep_error:.1f} | {apart:.1f}"
            found.append((t, held, creep, apart))
        for i, (s, r) in enumerate(rows):
            lines.append(
                f"| {t:.0f} | {s:.0f} | {r['count']} strains | {r['n']:.1f} ({100 * r['error']:.0f} %) | {r['rate']:.1e} | {last if i == 0 else '- | - | -'} |"
            )
    return "\n".join(lines), found


CHOICES = {  # increments of a specimen that enter n_i; `at` is the number of the one at the lowest creep rate
    "all strains": lambda strain, at: strain > 0,
    "lowest creep rate only": lambda strain, at: np.arange(len(strain)) == at,
    "lowest creep rate and the strains next to it": lambda strain, at: (
        np.abs(np.arange(len(strain)) - at) < 2
    ),
    "from the lowest creep rate on": lambda strain, at: np.arange(len(strain)) >= at,
    "strains of 2 % and more": lambda strain, at: strain >= 0.02,
}


def choices(scatter: float) -> tuple[Table, str]:
    """n_i against n_m, if other strains of the specimens are used for n_i. The standard error of one value of
    ln n_i is the standard deviation within the specimens, from all seven."""
    found = specimens()
    rest = [r["values"] - r["values"].mean() for r in found.values()]
    single = math.sqrt(sum(np.sum(v**2) for v in rest) / sum(len(v) - 1 for v in rest))
    temperatures = [t for t, *_ in changes(scatter)[1]]
    rows = []
    for name, choose in CHOICES.items():
        cells = []
        for t in temperatures:
            group = [(s, r) for (v, s), r in found.items() if v == t]
            x = np.log([s for s, _ in group])
            used = [r["values"][choose(r["strains"], r["rates"].argmin())] for _, r in group]
            held = math.exp(np.mean([v.mean() for v in used]))
            held_error = held * single * math.hypot(*(len(v) ** -0.5 for v in used)) / len(used)
            creep = slope(x, np.log([r["rate"] for _, r in group]))
            creep_error = scatter / math.sqrt(np.sum((x - x.mean()) ** 2))
            cells += [held, held_error, (held - creep) / math.hypot(held_error, creep_error)]
        rows.append([name, *cells, sum(cells[2::3]) / math.sqrt(len(temperatures))])
    apart = differences(rows)
    text = (
        f"The differences are given in standard errors. One value of ln n_i has the standard deviation {single:.2f} within the specimens. "
        f"Over the {len(rows)} choices the difference lies between {min(apart):.1f} and {max(apart):.1f} standard errors at one temperature, and is at least {min(r[-1] for r in rows):.1f} for both temperatures together (sum of the two values divided by √2, independent specimens)."
    )
    columns = {"strains used": ""}
    for t in temperatures:
        columns[f"n_i at {t:.0f} °C"] = columns[f"standard error at {t:.0f} °C"] = "none"
        columns[f"n_i minus n_m at {t:.0f} °C"] = "standard errors"
    title = "Exponent n_i after increments of stress in one T91 tube, if other strains are used for it, and its "
    title += "difference from the exponent n_m of the lowest creep rate"
    return Table(title, {**columns, "n_i minus n_m, both": "standard errors"}, rows), text


def differences(rows: list) -> list[float]:
    """n_i - n_m in standard errors, for every choice of the strains and every temperature."""
    return [v for row in rows for v in row[3:-1:3]]


def series() -> dict[tuple, list]:
    """Heat, ageing and test temperature -> tests: ln stress, ln rate."""
    found = defaultdict(list)
    for r in read(DATA / "aged.csv"):
        key = r["heat"], float(r["aged_celsius"]), float(r["aged_hours"]), float(r["celsius"])
        found[key].append((math.log(float(r["stress"])), math.log(float(r["rate"]))))
    return found


def at(tests: list, stress: float) -> tuple[float, bool]:
    """ln rate at a stress: the mean of the tests there, or a power law between the two neighbours."""
    x = math.log(stress)
    same = [y for v, y in tests if abs(v - x) < 0.003]
    if same:
        return float(np.mean(same)), True
    low, high = max(p for p in tests if p[0] < x), min(p for p in tests if p[0] > x)
    return low[1] + (high[1] - low[1]) * (x - low[0]) / (high[0] - low[0]), False


CASES = [  # heat, ageing temperature and hours, test temperature, stress, temperature of the reference (0: no exposure)
    ("30394", 482, 5000, 593, 158.6, 0),
    ("30394", 538, 5000, 593, 158.6, 0),
    ("30394", 593, 5000, 593, 158.6, 0),
    ("30394", 649, 5000, 593, 158.6, 0),
    ("30394", 593, 5000, 593, 193.1, 482),
    ("30394", 593, 5000, 593, 193.1, 538),
    ("30394", 649, 5000, 593, 193.1, 482),
    ("30394", 649, 5000, 593, 193.1, 538),
    ("30394", 593, 25000, 593, 110.3, 0),
    ("30394", 593, 25000, 593, 124.1, 0),
    ("30394", 593, 25000, 593, 144.8, 0),
    ("30394", 593, 25000, 593, 158.6, 0),
    ("30394", 649, 25000, 649, 75.8, 0),
    ("30394", 649, 25000, 649, 89.6, 0),
    ("30394", 649, 25000, 649, 103.4, 0),
    ("30176", 593, 25000, 593, 124.1, 0),
    ("30176", 649, 25000, 649, 103.4, 0),
]
OTHER = 9.67e-4  # test 24299 (649 °C, 76 MPa): Table 10 of [10] and Table 5 of [11]; Table 13 of [10] has 5.8e-4


def short(x: float) -> str:
    return f"{x:.1f}" if x < 10 else f"{x:.0f}"


def with_other(tests: dict) -> dict:
    """The tests with the second published rate of test 24299."""
    key = "30394", 649, 25000, 649
    return {**tests, key: [(x, math.log(OTHER) if x < math.log(80) else y) for x, y in tests[key]]}


def exposures(fits: dict) -> tuple[str, list]:
    """Ratio of the minimum creep rates with and without previous exposure."""
    tests = series()
    lines = [
        "| Heat | Exposure | Test | Ratio of the rates, measured | (v), pipe | (v), tubes | (v), plates |",
        "|---|---|---|---|---|---|---|",
    ]
    found = []
    for heat, aged, hours, celsius, stress, reference in CASES:
        without = tests[heat, reference, 5000 if reference else 0, celsius]
        key = heat, aged, hours, celsius
        (a, one), (b, two) = at(tests[key], stress), at(without, stress)
        second = math.exp(at(with_other(tests)[key], stress)[0] - b)
        ratio, kelvin = math.exp(a - b), celsius + KELVIN
        cells = [
            [f.factor(kelvin, stress, (aged + KELVIN, hours), h) for h in HOURS]
            if f.covers(kelvin, stress) and f.covers(aged + KELVIN, stress)
            else None
            for f in fits.values()
        ]
        bound = hours == 25000 and celsius == 593 and stress < 125
        found.append((heat, aged, hours, celsius, stress, ratio, cells, second, reference, bound))
        words = " | ".join(f"{short(c[0])} ({short(c[1])})" if c else "-" for c in cells)
        mark = f" (to {reference} °C)" if reference else "" if one and two else " *"
        value = f"{'≤ ' if bound else ''}{short(ratio)}"
        if abs(second / ratio - 1) > 0.01:
            value += f" or {short(second)}"
        lines.append(
            f"| {heat} | {hours:,} h at {aged} °C | {celsius} °C, {stress:.0f} MPa{mark} | {value} | {words} |"
        )
    return "\n".join(lines), found


def consistent(fits: dict, found: list) -> str:
    """The smallest possible largest deviation of the ratios from description (v), if C is free."""
    error = math.sqrt(2) * fits["tube"].scatter
    own = [float(r["rate"]) * float(r["rupture"]) for r in read(DATA / "aged.csv") if r["rupture"]]
    words = []
    for i, product in ((0, "pipe"), (1, "tubes")):
        f, values = list(fits.values())[i], []
        for reference in (482, 538, None):  # None: without the tests at 193 MPa
            cases = [c for c in found if c[6][i] and not c[9] and c[8] in (0, reference)]
            best = math.inf
            for hours in np.geomspace(0.05, 300, 200):
                calculated = [
                    math.log(f.factor(c[3] + KELVIN, c[4], (c[1] + KELVIN, c[2]), hours))
                    for c in cases
                ]
                for k in (5, 7):
                    apart = [
                        abs(math.log(c[k]) - v) / error
                        for c, v in zip(cases, calculated, strict=True)
                    ]
                    best = min(best, max(apart))
            values.append(best)
        words.append(
            f"{values[0]:.1f} (reference 482 °C), {values[1]:.1f} (538 °C) and {values[2]:.1f} (without 193 MPa) for the constants of the {product}"
        )
    return (
        f"The product of the minimum creep rate and the time to rupture of the exposed specimens is {min(own):.1f} to {max(own):.1f} %, so that C of these heats can exceed the values of P11. "
        f"With C as a free constant between 0.05 and 300 %, the largest deviation of the ratios from description (v), in standard errors, is at least {'; '.join(words)}. "
        f"The standard error of ln(R_a/R) is {error:.2f}, from the scatter of single tests of the tubes. It does not include the uncertainty of the constants. Upper bounds are not used."
    )


def flexible() -> tuple[str, list]:
    """Class (e) with an exponent at constant microstructure that depends on the stress: fit to heat 30394 alone."""
    rows = [r for r in read(DATA / "aged.csv") if r["heat"] == "30394"]
    s, y, hours = (np.array([float(r[k]) for r in rows]) for k in ("stress", "rate", "aged_hours"))
    t = np.array([float(r["celsius"]) for r in rows]) + KELVIN
    aged = np.where(hours > 0, [float(r["aged_celsius"]) + KELVIN for r in rows], 900)
    y, u = np.log(y), np.log(s) - np.log(modulus(t, "ferrite"))
    u, inverse = u - u.mean(), np.mean(1 / t)

    def ease(v):
        return (1 / v - inverse) / GAS * 100

    def rate(c):
        before = np.where(hours > 0, np.exp(c[4] - c[5] * ease(aged)) * hours / HOURS[1], 0)
        low, high = np.full(len(t), -60.0), np.full(len(t), 40.0)
        for _ in range(45):  # bisection
            z = (low + high) / 2
            held = np.exp(np.clip(c[4] - c[5] * ease(t) - z, -50, 50))
            x = u + c[3] * np.log(1 + before + held)
            value = (
                c[0] - c[1] * ease(t) + c[2] * x + c[6] * np.logaddexp(0, c[7] * (x - c[8])) / c[7]
            )
            low, high = np.where(value < z, low, z), np.where(value < z, z, high)
        return (low + high) / 2

    found = []
    for top, size in ((1e-6, 6), (40, 9)):
        limits = [-60, 0, 0, 0, -20, 0, 0, 1, -2], [30, 25, 20, 8, 20, 30, top, 20, 2]
        best = min(
            (
                least_squares(
                    lambda c: rate(c) - y,
                    [-10, q, n, a, k, e, min(top / 2, 8), 5, 0.3],
                    bounds=limits,
                    max_nfev=150,
                    diff_step=1e-4,
                )
                for q in (5, 7)
                for n in (5, 9)
                for a in (0.05, 0.3)
                for k, e in ((-8, 4), (0, 4))
            ),
            key=lambda r: r.cost,
        )
        found.append((math.sqrt(2 * best.cost / (len(y) - size)), best.x))
    n = found[1][1]
    text = (
        f"The {len(y)} tests of heat 30394 with and without exposure were also fitted alone by class (e) of Theorem 7, with a strength proportional to the modulus that depends on temperature and duration only. "
        f"With a constant exponent at constant microstructure the standard deviation of ln R is {found[0][0]:.2f} (6 constants). If this exponent increases with the ratio of stress and strength, from {n[2]:.0f} to {n[2] + n[6]:.0f}, it is {found[1][0]:.2f} (9 constants), compared with 0.29 for single tests of the tubes."
    )
    return text, [f[0] for f in found]


def exposed(scatter: float) -> str:
    """Exponent of the steel after 25,000 h at the test temperature, and the bound of Theorem 13 (c)."""
    tests = series()
    lines = [
        "| Heat | T, °C | Stresses, MPa | Exponent after exposure | With the second value of test 24299 |",
        "|---|---|---|---|---|",
    ]
    for heat in ("30394", "30176"):
        for celsius in (593, 649):
            key, values = (heat, celsius, 25000, celsius), []
            for group in (tests, with_other(tests)):
                x, y = np.array(
                    [p for p in sorted(group[key]) if celsius == 649 or p[0] > math.log(125)]
                ).T
                values.append((slope(x, y), scatter / math.sqrt(np.sum((x - x.mean()) ** 2))))
            second = f"{values[1][0]:.1f}" if abs(values[1][0] - values[0][0]) > 0.05 else "-"
            lines.append(
                f"| {heat} | {celsius} | {', '.join(f'{math.exp(v):.0f}' for v in x)} | {values[0][0]:.1f} ± {values[0][1]:.1f} | {second} |"
            )
    return "\n".join(lines)


def bounded(scatter: float) -> str:
    tests = series()
    (a, b), (c, d) = min(tests["30394", 0, 0, 649]), max(tests["30394", 649, 25000, 649])
    value, error = (d - b) / (c - a), scatter * math.sqrt(2) / (c - a)
    return (
        f"For heat 30394 at 649 °C, the test without exposure at {math.exp(a):.0f} MPa reached rupture after about 19,000 h [10, Fig. 42], so that its exposure at the minimum creep rate is below 25,000 h. "
        f"With the exposed specimen at {math.exp(c):.0f} MPa, Theorem 13 (c) gives an exponent at constant exposure of at most {value:.1f} ± {error:.1f} at a stress between the two."
    )


def followed(pairs: list) -> str:
    """Where the stress dependence of the lowest creep rate lies in the equation of [9]."""
    groups = defaultdict(list)
    for (t, s), r in specimens().items():
        groups[t].append([math.log(s), math.log(r["mobile"]), math.log(r["internal"] * s)])
    words = []
    for t, *_ in pairs:
        x, mobile, internal = np.array(groups[t]).T
        words.append(
            f"{slope(x, mobile):.1f} for the density and {slope(x, internal):.2f} for the internal stress at {t:.0f} °C"
        )
    ratios = " and ".join(f"{p[1] / p[2]:.2f} at {p[0]:.0f} °C" for p in pairs)
    return (
        f"The ratio of the mean values n_i/n_m is {ratios}. In the equation of [9] the creep rate is proportional to the mobile dislocation density and to the difference of the stress and the internal stress. The exponents of these quantities in the stress are {' and '.join(words)}. "
        "The internal stress is thus proportional to the stress within the scatter, and the stress dependence of the lowest creep rate lies in the mobile density, which is also the interpretation of the authors."
    )


def interrupted(fits: dict) -> str:
    """Sawada et al.: 24 h at a lower stress after every 6 days at 120 MPa, 600 °C."""
    hours = (
        HOURS[0] / 1.48e-4 / 6
    )  # at the lower stress, until the minimum creep rate of the pipe at 120 MPa
    values = [f.factor(600 + KELVIN, 120, (600 + KELVIN, hours), HOURS[0]) for f in fits.values()]
    return (
        f"In [13] the pipe was unloaded to 36, 60 or 84 MPa for 24 h after every six days at 120 MPa and 600 °C. If the duration at the lower stress counts fully, description (v) gives an increase of the minimum creep rate by {100 * (min(values) - 1):.0f} to {100 * (max(values) - 1):.0f} %. "
        "This is below the scatter of single tests, and the series is not used."
    )


FIG9 = (
    1.7e-4,
    1.0e-4,
    9.6e-5,
    1.4e-4,
    2.4e-4,
    4.2e-4,
    6.7e-4,
)  # 1/h, 700 °C and 59 MPa, Fig. 9 of Hayakawa et al.


def check() -> str:
    """The rates recovered from Figs. 7 and 8, against those of Fig. 9."""
    ratio = specimens()[700, 59]["rates"] / np.array(FIG9)
    rest = np.sort(np.abs(np.log(ratio)))
    return (
        f"The recovered rates of the specimen at 700 °C and 59 MPa differ from those plotted in Fig. 9 of the source by a factor of {math.exp(rest[-2]):.2f} at most for "
        f"{len(rest) - 1} of {len(rest)} strains, and by {math.exp(rest[-1]):.1f} for the remaining one."
    )


def prediction(tube: Softening) -> tuple[str, float, float]:
    """n₀ of description (v) for tubes, against n_i inside the range of this fit."""
    inside = {k: r for k, r in specimens().items() if tube.covers(k[0] + KELVIN, k[1])}
    n = np.log([r["n"] for r in inside.values()])
    mean, error = math.exp(n.mean()), math.exp(n.mean()) * n.std(ddof=1) / math.sqrt(len(n))
    rates = [
        100 * r["rate"] / math.exp(float(tube.rate(t + KELVIN, s))) for (t, s), r in inside.items()
    ]
    return (
        (
            f"Description (v) of the tubes requires n_i = n₀ = {tube.c[2]:.1f} ± {tube.error:.1f} at all stresses. The mean of the {len(inside)} specimens inside the range of this "
            f"description is {mean:.1f} ± {error:.1f}. The lowest creep rates of these specimens are {min(rates):.1f} to {max(rates):.1f} times the values of the description."
        ),
        mean,
        error,
    )


def criteria(fits: dict, pairs: list, cases: list, rows: list, own: float) -> str:
    tube = fits["tube"]
    _, mean, error = prediction(tube)
    apart = " and ".join(f"{p[3]:.1f} standard errors at {p[0]:.0f} °C" for p in pairs)
    groups = {p[0]: p[2] for p in pairs}
    other_choices = differences(rows)
    factors = [r["n"] / groups[t] for (t, _), r in specimens().items() if t in groups]

    def ratio(heat, aged, hours, stress, reference=0):
        for c in cases:
            if c[:3] == (heat, aged, hours) and round(c[4]) == stress and c[8] == reference:
                return c
        raise KeyError

    low, other = ratio("30394", 593, 25000, 124), ratio("30176", 593, 25000, 124)
    brief, long = ratio("30394", 593, 5000, 159), ratio("30394", 593, 25000, 159)
    hot = ratio("30394", 649, 5000, 159)
    return "\n".join(
        [
            "| Rule | Criterion | Result | Verdict |",
            "|---|---|---|---|",
            f"| **P10a** | n_i = n_m within two standard errors; without errors in the source, factor above 1.5 at every stress | n_i is larger, by {apart}; by factors of {min(factors):.1f} to {max(factors):.1f} at the single stresses. With other strains for n_i (Table 11a) the difference is {min(other_choices):.1f} to {max(other_choices):.1f} standard errors | larger in every choice of the strains, but not by two standard errors at each temperature in every choice. The verdict on the criterion depends on a choice that was made after the values had been read. The criterion concerns a constant microstructure, and not the classes (a) to (d), contrary to the wording of the plan |",
            f"| **P10a**, class (e) | n_i = n₀ | {mean:.1f} ± {error:.1f} measured; {tube.c[2]:.1f} ± {tube.error:.1f} from the minimum creep rates of other tubes if the factor σ^k responds without delay, and {tube.c[2] - 2:.1f} if only the velocity of the dislocations does | no decision between the two |",
            "| **P10b** | ΔQ_i/Δn_i = θ_μ | No test with a rapid change of temperature was found | not evaluated |",
            f"| **P10c** | Higher rate after a longer exposure at the same stress and temperature | At 593 °C and 159 MPa after 5,000 h: {brief[5]:.1f}; after 25,000 h: {long[5]:.1f}, relative to no exposure | satisfied against no exposure, not between 5,000 and 25,000 h |",
            f"| **P11**, classes (a) to (d) | Excluded if the factor exceeds 1.5 at every stress from 120 MPa | At 124 MPa at most {low[5]:.2f} (heat 30394) and {other[5]:.2f} (heat 30176) | not excluded by the criterion. At 159 MPa the factors {brief[5]:.1f} and {hot[5]:.1f} exceed 1 by {math.log(brief[5]) / tube.scatter / 2**0.5:.1f} and {math.log(hot[5]) / tube.scatter / 2**0.5:.1f} standard errors with the scatter of the tubes, and by {math.log(brief[5]) / own / 2**0.5:.1f} and {math.log(hot[5]) / own / 2**0.5:.1f} with that of the fit to this heat, so that the minimum creep rate of heat 30394 depends on the exposure there |",
            f"| **P11**, description (v) | Excluded for a product if the factor from 120 MPa is below the value for C = 2.3 % | At 124 MPa at most {low[5]:.2f} and {other[5]:.2f}, against {low[6][0][1]:.2f} (pipe), {low[6][1][1]:.2f} (tubes) and {low[6][2][1]:.2f} (plates) | excluded for the constants of pipe and tubes; for those of the plates only by heat 30176 and by less than one standard error |",
        ]
    )


def tables() -> tuple[dict[str, str], dict[str, Table]]:
    """The tables and sentences of record.md, and the table that the textbook shows."""
    fits = {p: Softening(*v) for p, v in grade91().items()}
    table, pairs = changes(fits["tube"].scatter)
    factors, cases = exposures(fits)
    strains, other = choices(fits["tube"].scatter)
    alone, own = flexible()
    texts = {
        "changes": table,
        "strains": other,
        "check": check(),
        "prediction": prediction(fits["tube"])[0],
        "followed": followed(pairs),
        "exposures": factors,
        "consistent": consistent(fits, cases),
        "flexible": alone,
        "exposed": exposed(fits["tube"].scatter),
        "bounded": bounded(fits["tube"].scatter),
        "interrupted": interrupted(fits),
        "criteria": criteria(fits, pairs, cases, strains.rows, own[1]),
    }
    return texts, {"strain-choices": strains}


def main() -> None:
    texts, results = tables()
    for name, text in texts.items():
        print(f"{name}\n{text}\n")
    keep(__file__, results, "--write" in sys.argv)


if __name__ == "__main__":
    main()
