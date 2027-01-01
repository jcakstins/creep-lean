# ruff: noqa: E501
"""Exponent and activation energy of stress relaxation in 9 to 12 % Cr steels, criteria P12 to P15.

`python3 evaluate.py` prints the tables, `--write` puts them into README.md between their marks.
"""

import csv
import json
import math
import re
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

HERE = Path(__file__).parent
GAS, KELVIN = 8.314, 273.15
WIDTH = 1.3  # a local value uses the points within this factor of the stress
ENOUGH = 5  # points of a relaxation test in this range, and of a creep curve on either side
LATER = 0.95  # part of the initial stress from which on a relaxation test is used (criterion P12)
TESTS = {"T2": 120, "T3": 100, "T4": 80, "T5": 60, "T6": 40}
DRIFT = 3.0  # deviation of the temperature of a test in K, given in [3]


def read(name: str) -> list[dict]:
    with open(HERE / "data" / name, encoding="utf-8") as file:
        return list(csv.DictReader(file))


def series(name: str, *keys: str) -> dict[str, np.ndarray]:
    found = defaultdict(list)
    for row in read(name):
        found[row["test"]].append([float(row[k]) for k in keys])
    return {k: np.array(v) for k, v in found.items()}


def young(celsius: float) -> float:
    """Ratio of the elastic modulus to that at 300 K, as for ferrite in the draft on the exponent."""
    return 1 - 1.09 * (celsius + KELVIN - 300) / 1810


def relaxing(curve: np.ndarray) -> np.ndarray:
    return curve[curve[:, 1] < LATER * curve[:, 1].max()]


def local(curve: np.ndarray, stress: float, width: float = WIDTH) -> dict | None:
    """Time, rate of decrease and exponent n_r at a stress, from ds/dt = -a s^n fitted to s(t) nearby."""
    near = curve[(curve[:, 1] > stress / width) & (curve[:, 1] < stress * width)]
    if len(near) < ENOUGH or not near[-1, 1] < stress < near[0, 1]:
        return None
    t, s = near.T
    first = t[0]

    def decay(p):  # p: ln rate at the stress, n, ln of the first stress; x = ln(s/stress)
        x0, n = p[2], p[1]
        grown = np.exp((1 - n) * x0) + (n - 1) * np.exp(p[0]) / stress * (t - first)
        return stress * np.maximum(grown, 1e-12) ** (1 / (1 - n))

    guess = math.log((s[0] - s[-1]) / (t[-1] - first))
    fits = [
        least_squares(
            lambda p: decay(p) - s, [guess, n, math.log(s[0] / stress)], x_scale=[1, 1, 0.01]
        )
        for n in (4, 9, 15)
    ]
    best = min(fits, key=lambda r: r.cost)
    spread = 2 * best.cost / max(len(t) - 3, 1)
    error = np.sqrt(np.diag(np.linalg.inv(best.jac.T @ best.jac)) * spread)
    when = float(np.interp(-stress, -np.maximum.accumulate(s[::-1])[::-1], t))
    return {
        "rate": math.exp(best.x[0]),
        "rate error": error[0],
        "n": best.x[1],
        "error": error[1],
        "hours": when,
        "count": len(t),
        "scatter": math.sqrt(spread),
    }


class Creep:
    """Creep curve at constant load: strain = a t^m + b t + c, fitted to ln(strain)."""

    def __init__(self, curve: np.ndarray, rate: float):
        self.t, self.e = curve.T
        self.fit = min(
            (
                least_squares(
                    lambda p: np.log(np.maximum(self.strain(self.t, p), 1e-12) / self.e),
                    [math.log(self.e[0]), m, math.log(rate), 0],
                    bounds=([-40, 0.01, -40, -2e-3], [0, 0.98, 0, 2e-3]),
                    x_scale=[1, 0.1, 1, 1e-4],
                )
                for m in (0.2, 0.4, 0.6, 0.8)
            ),
            key=lambda r: r.cost,
        )
        self.p = self.fit.x
        self.spread = math.sqrt(2 * self.fit.cost / (len(self.t) - 4))

    def strain(self, t, p=None):
        p = self.p if p is None else p
        return np.exp(p[0]) * t ** p[1] + np.exp(p[2]) * t + p[3]

    def rate(self, t):
        p = self.p
        return np.exp(p[0]) * p[1] * t ** (p[1] - 1) + np.exp(p[2])

    def slope(self, t):
        """d ln R / d strain."""
        p = self.p
        return np.exp(p[0]) * p[1] * (p[1] - 1) * t ** (p[1] - 2) / self.rate(t) ** 2

    def second(self, t):
        """The slope from a polynomial through the points within a factor of 4 in time."""
        m = (self.t > t / 4) & (self.t < t * 4)
        x = np.log(self.t[m] / t)
        c = np.polyfit(x, self.e[m], 3)
        rate, bend = c[2] / t, (2 * c[1] - c[2]) / t**2
        return bend / rate**2

    def when(self, rate: float) -> float | None:
        grid = np.geomspace(self.t[0], self.t[-1], 4000)
        values = self.rate(grid)
        if not values.min() < rate < values.max():
            return None
        return float(grid[np.abs(np.log(values / rate)).argmin()])

    def at_strain(self, strain: float) -> float | None:
        grid = np.geomspace(self.t[0], self.t[-1], 4000)
        values = self.strain(grid)
        return float(np.interp(strain, values, grid)) if values[0] < strain < values[-1] else None


class Pipe:
    """The P92 pipe of [1] at 650 °C."""

    def __init__(self):
        everything = series("relaxation.csv", "hours", "stress")
        self.relaxation = {k: v for k, v in everything.items() if k.startswith("EFU")}
        self.minimum = {
            float(r["stress"]): float(r["rate"])
            for r in read("minimum.csv")
            if r["source"] == "[1]"
        }
        creep = series("creep.csv", "hours", "strain")
        self.creep = {s: Creep(creep[t], self.minimum[s]) for t, s in TESTS.items()}
        factor = {r["test"]: float(r["follow_up"]) for r in read("relaxation.csv")}
        self.stiffness, self.young = {}, []
        for test, curve in series("follow-up.csv", "hours", "creep_strain").items():
            t, e = curve[curve[:, 0] > 1].T
            s = np.interp(
                np.log(t),
                *np.column_stack(
                    [np.log(self.relaxation[test][:, 0]), self.relaxation[test][:, 1]]
                ).T,
            )
            self.stiffness[test] = -1 / np.polyfit(s, e, 1)[0]
            self.young.append(self.stiffness[test] * factor[test])
        for test in self.relaxation:
            self.stiffness.setdefault(test, float(np.mean(self.young)) / factor[test])


def two(x: float) -> str:
    """Two significant digits without an exponent."""
    return f"{x:.0f}" if x >= 99.5 else f"{x:.2g}" if x < 9.95 else f"{x:.0f}"


def power(x: float) -> str:
    a, b = f"{x:.1e}".split("e")
    return f"{a}·10^{int(b)}"


def exponents(pipe: Pipe) -> str:
    rows = sorted(pipe.minimum.items())
    lines = [
        "| Stress, MPa | Minimum creep rate, 1/h | Exponent to the next stress |",
        "|---|---|---|",
    ]
    for i, (s, r) in enumerate(rows):
        n = (
            f"{math.log(rows[i + 1][1] / r) / math.log(rows[i + 1][0] / s):.1f}"
            if i + 1 < len(rows)
            else "-"
        )
        lines.append(f"| {s:.0f} | {power(r)} | {n} |")
    return "\n".join(lines)


def states(pipe: Pipe) -> tuple[str, list]:
    """Method of equal state."""
    lines = [
        "| Stress, MPa | Relaxation test | n_r | Creep rate, 1/h | Relative to the minimum | Time in the relaxation test and in the creep test, h | d ln R/dε of the creep curve | n_i | Used |",
        "|---|---|---|---|---|---|---|---|---|",
    ]
    found = []
    for stress, creep in sorted(pipe.creep.items(), reverse=True):
        for test, curve in pipe.relaxation.items():
            here = local(relaxing(curve), stress)
            if here is None:
                continue
            stiff = pipe.stiffness[test]
            rate = here["rate"] / stiff
            when = creep.when(rate)
            row = f"| {stress} | {test} | {here['n']:.1f} ± {here['error']:.1f} | {power(rate)} | {two(rate / pipe.minimum[stress])} |"
            if when is None:
                lines.append(
                    f"{row} {two(here['hours'])}, - | - | - | no, rate outside the creep curve |"
                )
                found.append((stress, test, here, rate, None, None, None, False))
                continue
            slopes = [creep.slope(when), creep.second(when)]
            values = [here["n"] + stress / stiff * g for g in slopes]
            sides = min((creep.t < when).sum(), (creep.t > when).sum())
            error = math.hypot(here["error"], (values[0] - values[1]) / math.sqrt(2))
            good = sides >= ENOUGH and error < np.mean(values)
            why = "yes" if good else "no, not determined"
            if sides < ENOUGH:
                why = f"no, {sides} point of the creep curve at shorter times"
            lines.append(
                f"{row} {two(here['hours'])}, {two(when)} | {slopes[0]:.0f} or {slopes[1]:.0f} | {np.mean(values):.1f} ± {error:.1f} | {why} |"
            )
            found.append((stress, test, here, rate, when, np.mean(values), error, good))
    return "\n".join(lines), found


WIDTHS = (1.1, 1.15, 1.2, 1.3, 1.4, 1.5)
SCALE = (0.65, 1, 1.5)  # the rate from the stress over that from the measured strain is up to 1.5


def ranges(pipe: Pipe, found: list) -> tuple[str, dict]:
    """Dependence of the results on the range of stress and on the source of the rate."""
    values = {}
    for stress, test, *_, good in found:
        if not good:
            continue
        for width in WIDTHS:
            here = local(relaxing(pipe.relaxation[test]), stress, width)
            for scale in SCALE if here else ():
                creep = pipe.creep[stress]
                when = creep.when(scale * here["rate"] / pipe.stiffness[test])
                if when:
                    n = here["n"] + stress / pipe.stiffness[test] * creep.slope(when)
                    values.setdefault((stress, test), []).append(n)
    words = "; ".join(
        f"{t} at {s} MPa, {min(v):.1f} to {max(v):.1f}" for (s, t), v in values.items()
    )
    data, apart = others(), []
    for width in WIDTHS[1:]:
        a, b = (local(data[k][data[k][:, 0] > 10], 72, width) for k in CROSS)
        if a and b:
            apart.append((a["n"], b["n"], b["rate"] / a["rate"]))
    one, other, rate = zip(*apart, strict=True)
    return (
        f"The errors in the table contain the scatter of the points only. If the local values are formed from points within a factor of {WIDTHS[0]} to {WIDTHS[-1]} of the stress, and the creep rate is varied by factors of {SCALE[0]} and {SCALE[-1]}, n_i is: {words}.",
        {"n_i": values, "crossing": (one, other, rate)},
    )


def laws(pipe: Pipe) -> tuple[str, list]:
    """Creep rate of the relaxation tests, relative to that of a creep test at the same stress."""
    lines = [
        "| Stress, MPa | Relaxation test | Time, h | Creep strain, % | at the same strain | at the same time | at the minimum creep rate |",
        "|---|---|---|---|---|---|---|",
    ]
    ratios = []
    for stress, creep in sorted(pipe.creep.items(), reverse=True):
        for test, curve in pipe.relaxation.items():
            here = local(relaxing(curve), stress)
            if here is None:
                continue
            rate = here["rate"] / pipe.stiffness[test]
            strain = (curve[0, 1] - stress) / pipe.stiffness[test]
            same = creep.at_strain(strain)
            t = here["hours"]
            cells = [
                f"{rate / creep.rate(same):.2f}" if same else "-",
                f"{rate / creep.rate(t):.2f}" if creep.t[0] < t < creep.t[-1] else "-",
                two(rate / pipe.minimum[stress]),
            ]
            lines.append(
                f"| {stress} | {test} | {two(t)} | {100 * strain:.3f} | {' | '.join(cells)} |"
            )
            ratios += [float(c) for c in cells[:2] if c != "-"]
    return "\n".join(lines), ratios


def others() -> dict[str, np.ndarray]:
    return {
        k: v
        for k, v in series("relaxation.csv", "hours", "stress").items()
        if not k.startswith("EFU")
    }


def grade91() -> str:
    lines = [
        "| Test | T, °C | Strain, % | Range used, MPa | Duration, h | n_r at the stress in brackets, MPa |",
        "|---|---|---|---|---|---|",
    ]
    about = {r["test"]: r for r in read("relaxation.csv")}
    for test, curve in others().items():
        used = relaxing(curve)
        used = used[used[:, 0] >= 0.3]
        if len(used) < ENOUGH:
            continue
        top, low = used[0, 1], used[-1, 1]
        cells = []
        for s in np.geomspace(top * 0.93, low * 1.07, 3):
            here = local(used, s)
            if here and here["error"] < 3:
                cells.append(f"{here['n']:.1f} ± {here['error']:.1f} ({s:.0f})")
        r = about[test]
        lines.append(
            f"| {test.split()[0]} {test.split()[-1] if test.split()[-1] in ['a', 'b', 'cyclic'] else ''} {r['source']} | {r['celsius']} | {r['strain_percent']} | {top:.0f} to {low:.0f} | {used[-1, 0]:,.0f} | {', '.join(cells) or '-'} |"
        )
    return "\n".join(lines).replace("  ", " ")


CROSS = ("JAEA 550 0.1", "JAEA 550 0.2")


def crossing() -> tuple[str, list]:
    """Two relaxation tests at one temperature with the same stress and rate."""
    data = others()
    lines = [
        "| Stress, MPa | Time, h | Ratio of the rates, 0.2 % to 0.1 % | n_r, 0.1 % | n_r, 0.2 % | Difference in standard errors |",
        "|---|---|---|---|---|---|",
    ]
    found = []
    for s in (84, 80, 76, 72, 70):
        a, b = (local(data[k][data[k][:, 0] > 10], s, 1.2) for k in CROSS)
        if not a or not b:
            continue
        apart = (a["n"] - b["n"]) / math.hypot(a["error"], b["error"])
        found.append((s, b["rate"] / a["rate"], a, b, apart))
        lines.append(
            f"| {s} | {a['hours']:,.0f} and {b['hours']:,.0f} | {b['rate'] / a['rate']:.2f} | {a['n']:.1f} ± {a['error']:.1f} | {b['n']:.1f} ± {b['error']:.1f} | {apart:.0f} |"
        )
    return "\n".join(lines), found


def steady(spread: dict) -> str:
    one, other, rate = spread["crossing"]
    return f"At 72 MPa, with points within a factor of {WIDTHS[1]} to {WIDTHS[-1]} of the stress, n_r is {min(one):.1f} to {max(one):.1f} in the test at 0.1 % and {min(other):.1f} to {max(other):.1f} in that at 0.2 %, and the ratio of the rates is {min(rate):.2f} to {max(rate):.2f}."


def faster(found: list) -> str:
    """Difference of the slopes of two creep curves that would start from the states at the crossing."""
    s, _, a, b, _ = min(found, key=lambda c: abs(math.log(c[1])))
    value = (a["n"] - b["n"]) * (a["rate"] + b["rate"]) / 2 / s
    return f"At {s} MPa the two rates differ by {100 * abs(b['rate'] / a['rate'] - 1):.0f} %. If n_i is the same in both states, Theorem 2 gives a difference of (d ln R/dt)_c of {1000 * value:.1f}·10⁻³ per hour: at constant stress, the creep rate of the specimen with 0.2 % would increase relative to that of the other by a factor of e in about {round(1 / value, -1):.0f} h."


PAIRS = [
    ("JAEA 500 0.2", "JAEA 550 0.2"),
    ("JAEA 500 0.3", "JAEA 550 0.3"),
    ("JRC 550 0.35 a", "JRC 600 0.35 a"),
    ("JRC 550 0.35 b", "JRC 600 0.35 b"),
    ("NML 550 1.8", "NML 600 1.8"),
    ("NML 600 1.8", "NML 625 1.8"),
]


def energies() -> tuple[str, list]:
    """Activation energy of relaxation at equal total strain and stress."""
    data = others()
    about = {r["test"]: r for r in read("relaxation.csv")}
    lines = [
        "| Source | Total strain, % | Temperatures, °C | Stress, MPa | Q_r, kJ/mol | n_r at the two temperatures |",
        "|---|---|---|---|---|---|",
    ]
    found = []
    for cold, hot in PAIRS:
        one, two = data[cold], data[hot]
        t1, t2 = (float(about[k]["celsius"]) for k in (cold, hot))
        one, two = (c[c[:, 0] >= 0.09] if "JRC" in cold else c[c[:, 0] >= 0.3] for c in (one, two))
        low, high = one[:, 1].min() * 1.01, two[:, 1].max() * 0.99
        for s in (high * 0.98, low * 1.02) if high > 1.15 * low else ((low * high) ** 0.5,):
            a, b = local(one, s, 1.35), local(two, s, 1.35)
            if not a or not b:
                continue
            ease = (1 / (t1 + KELVIN) - 1 / (t2 + KELVIN)) / GAS * 1000
            value = math.log(b["rate"] / young(t2) / (a["rate"] / young(t1))) / ease
            error = value * math.sqrt(2) * DRIFT / (t2 - t1)
            error = math.hypot(error, math.hypot(a["rate error"], b["rate error"]) / ease)
            found.append((cold, t1, t2, s, value, error, a, b))
            lines.append(
                f"| {about[cold]['source']} | {about[cold]['strain_percent']} | {t1:.0f} and {t2:.0f} | {s:.0f} | {value:.0f} ± {error:.0f} | {a['n']:.1f} ± {a['error']:.1f}, {b['n']:.1f} ± {b['error']:.1f} |"
            )
    return "\n".join(lines), found


DIFFUSION = 251  # kJ/mol, self-diffusion in ferrite


def proportional(pairs: list) -> tuple[float, float, float]:
    """Theorem 7 (a) of the draft on the exponent, for a strength proportional to the modulus."""
    top, kelvin = max(n["n"] for p in pairs for n in p[6:8]), max(p[2] for p in pairs) + KELVIN
    theta = GAS * kelvin**2 * 1.09 / 1810 / (1 - 1.09 * (kelvin - 300) / 1810) / 1000
    return DIFFUSION + theta * (top - 3), theta, top


def limit(pairs: list) -> str:
    value, theta, _ = proportional(pairs)
    low = min(pairs, key=lambda p: p[4])
    return f"For comparison, let the strength be proportional to the modulus, with θ of at most {theta:.1f} kJ/mol, and let the creep rate be proportional to the coefficient of self-diffusion of ferrite with {DIFFUSION} kJ/mol and to σ³ F(σ/s). Then Q = Q_D + θ(n − 3). With the largest n_r of Table 6, this is {value:.0f} kJ/mol. The lowest value of Table 6, {low[4]:.0f} ± {low[5]:.0f} kJ/mol, is higher by {(low[4] - value) / low[5]:.1f} standard errors."


def common() -> str:
    """Criterion P14: activation energies of the minimum creep rate and the time to rupture, plate of [3]."""
    rows = [r for r in read("minimum.csv") if r["source"] == "[3]"]
    t, s, rate, life = (
        np.array([float(r[k]) for r in rows]) for k in ("celsius", "stress", "rate", "rupture")
    )
    ease = -1000 / GAS * (1 / (t + KELVIN) - np.mean(1 / (t + KELVIN)))
    terms = np.column_stack([np.ones(len(t)), np.log(s / s.mean()), ease])
    found = []
    for y in (np.log(rate), -np.log(life), np.log(rate * life)):
        c, *_ = np.linalg.lstsq(terms, y, rcond=None)
        spread = np.sum((y - terms @ c) ** 2) / (len(y) - 3)
        found.append((c, np.sqrt(np.diag(np.linalg.inv(terms.T @ terms)) * spread)))
    (a, da), (b, db), (c, dc) = found
    return (
        f"For the {len(rows)} creep tests of [3], the exponent and the activation energy at equal stress are {a[1]:.1f} ± {da[1]:.1f} and {a[2]:.0f} ± {da[2]:.0f} kJ/mol for the minimum creep rate, and {b[1]:.1f} ± {db[1]:.1f} and {b[2]:.0f} ± {db[2]:.0f} kJ/mol for the reciprocal of the time to rupture. "
        f"The difference of the activation energies, from the product of the two quantities, is {c[2]:.0f} ± {dc[2]:.0f} kJ/mol."
    )


def criteria(pipe: Pipe, found: list, cross: list, pairs: list, spread: dict) -> str:
    used = [f for f in found if f[7]]
    everything = [n for v in spread["n_i"].values() for n in v]
    above = [f for f in found if f[3] > pipe.minimum[f[0]]]
    below = [f for f in found if f[3] < pipe.minimum[f[0]]]
    sixty = [f for f in used if f[0] == 60]
    apart = abs(sixty[0][5] - sixty[1][5]) / math.hypot(sixty[0][6], sixty[1][6])
    values = ", ".join(f"{p[4]:.0f} ± {p[5]:.0f}" for p in pairs)
    under = [p for p in pairs if p[4] + 2 * p[5] < 669]
    return "\n".join(
        [
            "| Rule | Criterion | Result | Verdict |",
            "|---|---|---|---|",
            f"| **P12a** | P92 below 120 MPa, where the exponent of the minimum creep rate is below 8: n_r ≥ 10, or a creep curve with an increasing rate | n_r is {min(f[2]['n'] for f in above):.1f} to {max(f[2]['n'] for f in above):.1f} while the rate is above the minimum creep rate, and {min(f[2]['n'] for f in below):.1f} to {max(f[2]['n'] for f in below):.1f} below it | n_r differs from the exponent of the minimum creep rate, 3.1 to 5.9, at every stress. n_r ≥ 10 is satisfied except for EFU-4 at 40 MPa as long as the rate exceeds the minimum. Below it the slope of the creep curve is not measured |",
            "| **P12b** | No trend of n_r with stress | Decrease in P92 and in the test at 550 °C and 0.2 % | not satisfied |",
            f"| **P13** | Description (v) requires Q_i of 669 to 819 kJ/mol, and is excluded by a value more than two standard errors below 669 | {values} kJ/mol | {len(under)} of {len(pairs)} values is below the limit. No uniform result |",
            "| **P14** | A common factor of all rates is excluded if the activation energies of minimum creep rate and time to rupture differ by more than two standard errors | see the text above | not excluded |",
            f"| **P15a** | n_i from 8 to 16 | {', '.join(f'{f[5]:.1f}' for f in used)} in P92, and {min(everything):.1f} to {max(everything):.1f} if the evaluation is varied | satisfied, not a blind test. No further steel with suitable tests was found |",
            f"| **P15b** | Same n_i at the same stress from different relaxation tests | The values at 60 MPa differ by {apart:.1f} standard errors | satisfied in P92 |",
            f"| **P15b**, Grade 91 at 550 °C | Theorem 9 | At {cross[3][0]} MPa the exponents differ by {cross[3][4]:.0f} standard errors at nearly equal rates | one state variable is not sufficient |",
        ]
    )


def tables() -> dict[str, str]:
    pipe = Pipe()
    state, found = states(pipe)
    cross, points = crossing()
    energy, pairs = energies()
    words, spread = ranges(pipe, found)
    return {
        "minimum": exponents(pipe),
        "states": state,
        "ranges": words,
        "laws": laws(pipe)[0],
        "grade 91": grade91(),
        "crossing": cross,
        "steady": steady(spread),
        "faster": faster(points),
        "energies": energy,
        "limit": limit(pairs),
        "common": common(),
        "criteria": criteria(pipe, found, points, pairs, spread),
    }


def rates(curve: np.ndarray, stiffness: float, width: float = WIDTH) -> list:
    """Creep rate along a relaxation test at stresses in steps of 2 %."""
    top, low = curve[0, 1], curve[-1, 1]
    found = []
    for s in np.geomspace(top, low, max(int(math.log(top / low) / 0.02), 2)):
        here = local(curve, s, width)
        if here and here["rate error"] < 0.3:
            found.append([s, here["rate"] / stiffness])
    return found


def figures() -> dict:
    """Numbers of the graphs in theory.html."""
    pipe = Pipe()
    _, found = states(pipe)
    _, points = crossing()
    _, pairs = energies()
    _, spread = ranges(pipe, found)
    _, ratios = laws(pipe)
    everything = [n for v in spread["n_i"].values() for n in v]
    lower = [1 / v for v in ratios if v < 1]
    value, _, top = proportional(pairs)
    lowest = sorted(pipe.minimum.items())
    data = others()
    about = {r["test"]: r for r in read("relaxation.csv")}
    creep = {}
    for stress, c in pipe.creep.items():
        high = c.rate(c.t[ENOUGH // 2]) if len(c.t) > ENOUGH else c.rate(c.t[0])
        creep[stress] = [high, pipe.minimum[stress]]
    return {
        "minimum": lowest,
        "creep": creep,
        "relaxation": {
            k: rates(relaxing(v), pipe.stiffness[k]) for k, v in pipe.relaxation.items()
        },
        "states": [
            {
                "stress": f[0],
                "test": f[1],
                "rate": f[3],
                "nr": f[2]["n"],
                "ni": f[5],
                "error": f[6],
                "hours": [f[2]["hours"], f[4]],
                "modulus": pipe.stiffness[f[1]],
            }
            for f in found
            if f[7]
        ],
        "cross": [
            {
                "strain": about[k]["strain_percent"],
                "points": data[k].tolist(),
                "rates": rates(data[k][data[k][:, 0] > 10], 1, 1.2),
            }
            for k in CROSS
        ],
        "local": [
            [s, *[[o["n"], o["error"], o["rate"], o["hours"]] for o in (a, b)]]
            for s, _, a, b, _ in points
        ],
        "spread": [min(everything), max(everything)],
        "factors": [min(lower), max(lower)],
        "limit": [DIFFUSION, value, top],
        "energies": [[about[p[0]]["source"], p[1], p[2], p[3], p[4], p[5]] for p in pairs],
    }


def brief(x):
    """Four significant digits."""
    if isinstance(x, dict):
        return {str(k): brief(v) for k, v in x.items()}
    if isinstance(x, list | tuple):
        return [brief(v) for v in x]
    return float(f"{x:.4g}") if isinstance(x, float) else x


def main() -> None:
    parts = tables()
    if "--write" not in sys.argv:
        for name, text in parts.items():
            print(f"{name}\n{text}\n")
        return
    page = HERE / "README.md"
    text = page.read_text(encoding="utf-8")
    for name, part in parts.items():
        pattern = rf"(<!-- {re.escape(name)} -->\n).*?(<!-- end of {re.escape(name)} -->)"
        text, count = re.subn(
            pattern, lambda m, part=part: f"{m[1]}{part}\n{m[2]}", text, flags=re.S
        )
        if count != 1:
            raise SystemExit(f"README.md: {count} places for {name}")
    page.write_text(text, encoding="utf-8")
    page = HERE / "theory.html"
    if page.exists():
        block = f"/* data */\n{json.dumps(brief(figures()), ensure_ascii=False)}\n/* end of data */"
        text = page.read_text(encoding="utf-8")
        text, count = re.subn(
            r"/\* data \*/\n.*?/\* end of data \*/", lambda m: block, text, flags=re.S
        )
        if count != 1:
            raise SystemExit("theory.html: no place for the data")
        page.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
