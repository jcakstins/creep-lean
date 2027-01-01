# ruff: noqa: E501
"""Tests with rapid changes of stress and with previous exposure: P10 and P11 of plan.md, and Tables 11 to 14.
Run: python3 changes.py [--write]"""

import math
import re
import sys
from collections import defaultdict

import numpy as np
from compare import DATA, GAS, HERE, KELVIN, grade91, modulus, read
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
        groups[key].append([float(r[k]) for k in ("internal", "density", "mobility")])
    found = {}
    for (t, s), rows in groups.items():
        internal, density, mobility = np.array(rows).T
        n = np.log(1 / (1 - internal))
        rate = 2 / 2.9**2 * density * 2.49e-10 * mobility.mean() * s * 1e6 * (1 - internal) * 3600
        found[t, s] = {
            "n": math.exp(n.mean()),
            "error": n.std(ddof=1) / math.sqrt(len(n)),
            "count": len(n),
            "rate": rate.min(),
            "rates": rate,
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
                math.exp(n.mean()) * n.std(ddof=1) / math.sqrt(len(n)),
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


CASES = [  # heat, ageing temperature and hours, test temperature, stress
    ("30394", 482, 5000, 593, 158.6),
    ("30394", 538, 5000, 593, 158.6),
    ("30394", 593, 5000, 593, 158.6),
    ("30394", 649, 5000, 593, 158.6),
    ("30394", 593, 5000, 593, 193.1),
    ("30394", 649, 5000, 593, 193.1),
    ("30394", 593, 25000, 593, 110.3),
    ("30394", 593, 25000, 593, 124.1),
    ("30176", 593, 25000, 593, 124.1),
    ("30394", 649, 25000, 649, 75.8),
    ("30394", 649, 25000, 649, 89.6),
    ("30394", 649, 25000, 649, 103.4),
]


def short(x: float) -> str:
    return f"{x:.1f}" if x < 10 else f"{x:.0f}"


def exposures(fits: dict) -> tuple[str, list]:
    """Ratio of the minimum creep rates with and without previous exposure."""
    tests = series()
    lines = [
        "| Heat | Exposure | Test | Ratio of the rates, measured | (v), pipe | (v), tubes | (v), plates |",
        "|---|---|---|---|---|---|---|",
    ]
    found = []
    for heat, aged, hours, celsius, stress in CASES:
        mark = ""
        without = tests[heat, 0, 0, celsius]
        if stress > 190:  # no test without exposure at this stress
            without, mark = tests[heat, 482, 5000, celsius], " †"
        (a, one), (b, two) = (
            at(tests[heat, aged, hours, celsius], stress),
            at(without, stress),
        )
        ratio, kelvin = math.exp(a - b), celsius + KELVIN
        cells = [
            [f.factor(kelvin, stress, (aged + KELVIN, hours), h) for h in HOURS]
            if f.covers(kelvin, stress) and f.covers(aged + KELVIN, stress)
            else None
            for f in fits.values()
        ]
        found.append((heat, aged, hours, celsius, stress, ratio, cells))
        words = " | ".join(f"{short(c[0])} ({short(c[1])})" if c else "-" for c in cells)
        lines.append(
            f"| {heat} | {hours:,} h at {aged} °C | {celsius} °C, {stress:.0f} MPa{mark if one and two else ' *'} | {short(ratio)} | {words} |"
        )
    return "\n".join(lines), found


OTHER = (
    9.67e-4 / 5.8e-4
)  # test 24299 (649 °C, 76 MPa): rate in Table 5 of [11] over that in Table 13 of [10]


def consistent(fits: dict, found: list) -> str:
    """The smallest possible largest deviation of the ratios from description (v), if C is free."""
    error = math.sqrt(2) * fits["tube"].scatter
    own = [float(r["rate"]) * float(r["rupture"]) for r in read(DATA / "aged.csv") if r["rupture"]]
    words, counts = [], set()
    for i, (product, f) in enumerate(fits.items()):
        cases = [c for c in found if c[6][i]]
        if not any(c[3] == 649 for c in cases):
            continue
        counts.add(str(len(cases)))
        values = []
        for change in (1, OTHER):
            best = (math.inf, 0.0)
            for hours in np.geomspace(0.05, 300, 300):
                apart = [
                    abs(
                        math.log(c[5] * (change if c[3] == 649 and c[4] < 80 else 1))
                        - math.log(f.factor(c[3] + KELVIN, c[4], (c[1] + KELVIN, c[2]), hours))
                    )
                    / error
                    for c in cases
                ]
                best = min(best, (max(apart), hours))
            values.append(best)
        words.append(
            f"{min(v[0] for v in values):.1f} standard errors for the constants of the {product}{'' if product == 'pipe' else 's'}"
        )
    return (
        f"The product of the minimum creep rate and the rupture time of the exposed specimens is {min(own):.1f} to {max(own):.1f} %, so that C of these heats can exceed the values of P11. "
        f"With C as a free constant between 0.05 and 300 %, the largest deviation of the {' or '.join(sorted(counts))} ratios from description (v) is at least {' and '.join(words)}. "
        f"The standard error of ln(R_a/R) is {error:.2f}, from the scatter of single tests of the tubes."
    )


def bounds(scatter: float) -> tuple[str, list]:
    """Theorem 13 (c): upper bounds of the exponent at constant exposure, heat 30394."""
    tests, found = series(), []
    lines = [
        "| T, °C | Without exposure | With exposure of 25,000 h at T | Time to the minimum without exposure, h | Upper bound of n at constant exposure |",
        "|---|---|---|---|---|",
    ]
    for celsius in (593, 649):
        first = min(tests["30394", 0, 0, celsius])
        for x, y in sorted(tests["30394", celsius, 25000, celsius]):
            if x - first[0] < 0.1:
                continue
            hours = [h / math.exp(first[1]) for h in HOURS]
            value, error = (y - first[1]) / (x - first[0]), scatter * math.sqrt(2) / (x - first[0])
            found.append((celsius, math.exp(first[0]), math.exp(x), value, error, hours))
            lines.append(
                f"| {celsius} | {math.exp(first[0]):.0f} MPa, {math.exp(first[1]):.1e} %/h | {math.exp(x):.0f} MPa, {math.exp(y):.1e} %/h | {hours[0]:,.0f} ({hours[1]:,.0f}) | {value:.1f} ± {error:.1f} |"
            )
    return "\n".join(lines), found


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


def criteria(fits: dict, pairs: list, cases: list) -> str:
    tube = fits["tube"]
    _, mean, error = prediction(tube)
    high = [c for c in cases if c[4] > 119]
    aged, idle = [c for c in high if c[1] >= 593], [c[5] for c in high if c[1] < 593]
    apart = " and ".join(f"{p[3]:.1f} standard errors at {p[0]:.0f} °C" for p in pairs)
    ratios = [c[5] for c in aged]
    low = next(c[5] for c in cases if c[3] == 649)
    below = [
        product
        for i, product in enumerate(fits)
        if any(c[6][i] and c[5] < c[6][i][1] for c in aged)
    ]
    hot = next(c for c in aged if c[1] == 649)
    return "\n".join(
        [
            "| Rule | Criterion | Result | Verdict |",
            "|---|---|---|---|",
            f"| **P10a**, classes (a) to (d) | n_i = n_m within two standard errors | n_i is larger, by {apart} | excluded for the T91 tube of [9]. The criterion was written before [9] was found, the method of averaging afterwards |",
            f"| **P10a**, class (e) | n_i = n₀ | {mean:.1f} ± {error:.1f} measured; {tube.c[2]:.1f} ± {tube.error:.1f} from the minimum creep rates of other tubes, recorded as 12 before [9] was read | satisfied |",
            "| **P10b** | ΔQ_i/Δn_i = θ_μ | No test with a rapid change of temperature was found | not evaluated |",
            f"| **P10c** | Higher rate after a longer exposure at the same stress and temperature | At 593 °C and 124 to 193 MPa after exposure at 593 or 649 °C: factors {min(ratios):.1f} to {max(ratios):.0f}. At 649 °C and 76 MPa: {low:.2f} | satisfied at 593 °C and the higher stresses; not satisfied at 649 °C and 76 MPa |",
            f"| **P11**, classes (a) to (d) | Excluded if the factor exceeds 1.5 at every stress from 120 MPa | {min(ratios):.1f} to {max(ratios):.0f} after exposure at 593 or 649 °C; {min(idle):.1f} to {max(idle):.1f} after 5,000 h at 482 or 538 °C | excluded for heat 30394 |",
            f"| **P11**, description (v) | Excluded for a product if the factor from 120 MPa is below the value for C = 2.3 % | Below this value for the constants of the {' and '.join(below)} only: {hot[5]:.1f} instead of {hot[6][0][1]:.0f} after 5,000 h at 649 °C | excluded for the pipe; not excluded by the criterion for tubes and plates. With C as a free constant it is excluded for pipe and tubes by all measured ratios together, an evaluation that was chosen after the data had been read |",
        ]
    )


def followed(pairs: list) -> str:
    """Theorem 14: the part of a change of stress that the strength follows, and the response to an increase of 10 %."""
    part = " and ".join(f"{(p[1] - p[2]) / (p[1] - 3):.2f} at {p[0]:.0f} °C" for p in pairs)
    rise = " and ".join(
        f"{1.1 ** p[1]:.1f} instead of {1.1 ** p[2]:.1f} at {p[0]:.0f} °C" for p in pairs
    )
    return (
        f"With k = 3, which is assumed here and not measured, Theorem 14 gives γ = {part}. "
        f"An increase of stress by 10 % multiplies the creep rate immediately by {rise}, if the exponent of the minimum creep rate is replaced by n_i."
    )


def other_heat(scatter: float) -> str:
    """The bound of Theorem 13 (c) for heat 30176, with the mean of all heats without exposure as reference."""
    low, high = 62.1, 110.3
    mean = 27.3 + 0.025265 * low + 3.2172 * math.log10(low) - 35594 / (649 + KELVIN)
    rate = dict(series()["30176", 649, 25000, 649])[math.log(high)]
    value = (rate - mean * math.log(10)) / math.log(high / low)
    return (
        f"For heat 30176 no test without exposure is available in this range. With the mean of all heats without exposure as the reference, equation (5) of [10], the same two stresses give a bound of {value:.1f}, "
        f"with an error of at least {scatter * math.sqrt(2) / math.log(high / low):.1f}."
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


def main() -> None:
    fits = {p: Softening(*v) for p, v in grade91().items()}
    table, pairs = changes(fits["tube"].scatter)
    factors, cases = exposures(fits)
    limits, _ = bounds(fits["tube"].scatter)
    found = {
        "changes": table,
        "check": check(),
        "prediction": prediction(fits["tube"])[0],
        "followed": followed(pairs),
        "exposures": factors,
        "consistent": consistent(fits, cases),
        "bounds": limits,
        "other heat": other_heat(fits["tube"].scatter),
        "interrupted": interrupted(fits),
        "criteria": criteria(fits, pairs, cases),
    }
    print("\n\n".join(f"{k}\n{v}" for k, v in found.items()))
    if "--write" in sys.argv:
        page = (HERE / "README.md").read_text(encoding="utf-8")
        for key, text in found.items():
            pattern = rf"(<!-- {key} -->\n).*?(<!-- end of {key} -->)"
            page, count = re.subn(
                pattern, lambda m, t=text: f"{m[1]}{t}\n{m[2]}", page, flags=re.DOTALL
            )
            if count != 1:
                raise SystemExit(f"README.md has no place for the table {key}")
        (HERE / "README.md").write_text(page, encoding="utf-8")


if __name__ == "__main__":
    main()
