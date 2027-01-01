# ruff: noqa: E501
"""Exponent and activation energy of stress relaxation in 9 to 12 % Cr steels, criteria P12 to P15.

`uv run evaluate.py` prints the tables and compares those that the textbook shows with results/. `--write`
writes them. `--page` puts the data of the figures into theory.html. The present theory.html has the text before the
corrections and needs the former keys `local`, `energies` and `limit`, so that it has to be rewritten first.
"""

import csv
import json
import math
import re
import sys
from collections import defaultdict
from itertools import pairwise
from pathlib import Path

import numpy as np
import timescales
from common.constants import GAS, KELVIN, modulus
from common.results import Table, keep
from scipy.optimize import least_squares

HERE = Path(__file__).parent
WIDTH = 1.3  # a local value uses the points within this factor of the stress
ENOUGH = 5  # points of a relaxation test in this range, and of a creep curve on either side
KNOWN = 0.3  # largest standard error of the logarithm of a rate that is compared with another rate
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
        "stress": stress,
        "shared": np.linalg.inv(best.jac.T @ best.jac)[:2, :2] * spread,  # of ln rate and n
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


def other_products() -> Table:
    """Exponents of the minimum creep rate of P92 at 650 °C up to 125 MPa from other authors."""
    groups = defaultdict(list)
    for row in read("p92-minimum.csv"):
        groups[row["reference"]].append([float(row["stress"]), float(row["rate"])])
    found = []
    for k in sorted(groups, key=int):
        x, y = np.log(np.array(sorted(groups[k]))).T
        n, c = np.polyfit(x, y, 1)
        error = math.sqrt(np.sum((y - n * x - c) ** 2) / (len(x) - 2) / np.sum((x - x.mean()) ** 2))
        found.append([k, len(x), min(groups[k])[0], max(groups[k])[0], n, error])
    return Table(
        "Exponent of the minimum creep rate of other P92 products at 650 °C up to 125 MPa, from the tests "
        "that are plotted in Fig. 7 of Khayatzadeh et al. (2017)",
        {
            "reference in the source": "",
            "tests": "none",
            "lowest stress": "MPa",
            "highest stress": "MPa",
            "exponent": "none",
            "standard error": "none",
        },
        found,
    )


def published() -> str:
    words = [
        f"{n:.1f} ± {error:.1f} (Ref. {k} of [1], {tests} tests, {low:.0f} to {high:.0f} MPa)"
        for k, tests, low, high, n, error in other_products().rows
    ]
    words = [w.replace("-", "−") for w in words]
    return f"Minimum creep rates of other authors on other P92 products at 650 °C, plotted in Fig. 7 of [1], give the exponents {', '.join(words)}. The errors contain the scatter of these few tests. The fits of [1] to all sources have exponents of 3.3 from 40 to 85 MPa, 5.8 from 85 to 140 MPa and 22 above."


def states(pipe: Pipe) -> tuple[list[list], list]:
    """Method of equal state: the rows of the table, and the points with their local values."""
    rows, found = [], []
    for stress, creep in sorted(pipe.creep.items(), reverse=True):
        for test, curve in pipe.relaxation.items():
            here = local(relaxing(curve), stress)
            if here is None:
                continue
            stiff = pipe.stiffness[test]
            rate = here["rate"] / stiff
            when = creep.when(rate)
            start = [stress, test, here["n"], here["error"], rate, rate / pipe.minimum[stress]]
            start += [here["hours"], when]
            if when is None:
                rows.append([*start, *[None] * 4, "no, rate outside the creep curve"])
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
            rows.append([*start, *slopes, np.mean(values), error, why])
            found.append((stress, test, here, rate, when, np.mean(values), error, good))
    return rows, found


def equal_state(rows: list[list], spread: dict) -> Table:
    """The table of `states`, with the lowest and the highest n_i of `ranges`."""
    limits = {k: [min(v), max(v)] for k, v in spread["n_i"].items()}
    return Table(
        "Method of equal state for the P92 pipe at 650 °C: exponent n_r along the relaxation curve, and n_i "
        "at constant state from a relaxation test and a creep test with the same stress and creep rate",
        {
            "stress": "MPa",
            "relaxation test": "",
            "n_r": "none",
            "standard error of n_r": "none",
            "creep rate": "1/h",
            "creep rate over the minimum creep rate": "none",
            "time in the relaxation test": "h",
            "time in the creep test": "h",
            "d ln R/dε of the creep curve, from the fit": "none",
            "d ln R/dε of the creep curve, from the points nearby": "none",
            "n_i": "none",
            "standard error of n_i": "none",
            "used": "",
            "lowest n_i, other ranges and rates": "none",
            "highest n_i, other ranges and rates": "none",
        },
        [[*row, *limits.get((row[0], row[1]), [None, None])] for row in rows],
    )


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
    return (
        f"The errors in the table contain the scatter of the points only. If the local values are formed from points within a factor of {WIDTHS[0]} to {WIDTHS[-1]} of the stress, and the creep rate is varied by factors of {SCALE[0]} and {SCALE[-1]}, n_i is: {words}.",
        {"n_i": values},
    )


def laws(pipe: Pipe) -> Table:
    """Creep rate of the relaxation tests, relative to that of a creep test at the same stress."""
    rows = []
    for stress, creep in sorted(pipe.creep.items(), reverse=True):
        for test, curve in pipe.relaxation.items():
            here = local(relaxing(curve), stress)
            if here is None:
                continue
            rate, t = here["rate"] / pipe.stiffness[test], here["hours"]
            strain = (curve[0, 1] - stress) / pipe.stiffness[test]
            same = creep.at_strain(strain)
            ratios = [
                rate / creep.rate(same) if same else None,
                rate / creep.rate(t) if creep.t[0] < t < creep.t[-1] else None,
                rate / pipe.minimum[stress],
            ]
            rows.append([stress, test, t, 100 * strain, *ratios])
    return Table(
        "Creep rate in the relaxation tests on the P92 pipe at 650 °C, relative to that of the creep test at the "
        "same stress",
        {
            "stress": "MPa",
            "relaxation test": "",
            "time": "h",
            "creep strain": "%",
            "ratio at the same creep strain": "none",
            "ratio at the same time": "none",
            "ratio to the minimum creep rate": "none",
        },
        rows,
    )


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
CROSSINGS = (
    (*CROSS, 72),
    ("JAEA 550 0.3", "JAEA 550 0.4535", 160),
    ("JAEA 550 0.2", "JAEA 550 0.4535", 120),
)


def crossing() -> tuple[str, list]:
    """Points at which two relaxation tests at 550 °C have nearly the same stress and rate."""
    whole = others()
    lines = [
        "| Total strain, % | Stress, MPa | Time, h | Ratio of the rates | n_r, first test | n_r, second test |",
        "|---|---|---|---|---|---|",
    ]
    found = []
    for first, second, s in CROSSINGS:
        start = 10 if s == 72 else 0.3
        data = {k: whole[k][whole[k][:, 0] > start] for k in (first, second)}
        pairs = [(local(data[first], s, w), local(data[second], s, w)) for w in WIDTHS[1:]]
        pairs = [(a, b) for a, b in pairs if a and b]
        ratio = [b["rate"] / a["rate"] for a, b in pairs]
        one, two_ = [a["n"] for a, _ in pairs], [b["n"] for _, b in pairs]
        a, b = pairs[len(pairs) // 2]
        found.append((first, second, s, ratio, one, two_, a, b))
        lines.append(
            f"| {first.split()[-1]} and {second.split()[-1]} | {s} | {two(a['hours'])} and {b['hours']:,.0f} | {min(ratio):.2f} to {max(ratio):.2f} | {min(one):.1f} to {max(one):.1f} | {min(two_):.1f} to {max(two_):.1f} |"
        )
    return "\n".join(lines), found


STARTS = (0.3, 1, 10)  # h: points of a relaxation test before this time are not used


def span(values, digits: int = 1) -> str:
    """Lowest and highest value, or one of them if both are printed alike."""
    low, high = (f"{f(values):.{digits}f}".replace("-", "−") for f in (min, max))
    return low if low == high else f"{low} to {high}"


def moved(here: dict, stress: float) -> tuple[float, float]:
    """ln rate and its standard error at another stress, from the same points."""
    x, table = math.log(stress / here["stress"]), here["shared"]
    error = math.sqrt(table[0, 0] + 2 * x * table[0, 1] + x * x * table[1, 1])
    return math.log(here["rate"]) + here["n"] * x, error


def scan(
    first: str,
    second: str,
    start: float,
    width: float,
    whole: dict,
    fits: dict,
    limit: float = KNOWN,
):
    """Stresses at which two relaxation tests have the same rate. `whole` holds the curves, `fits` keeps the
    local fits. Between two stresses at which a point enters or leaves a fit, both fits are fixed power laws,
    so that the equal rates follow without a grid. The sign can also change where a point enters or leaves.
    Rates are used if the standard error of ln rate is below `limit`."""
    names = first, second
    data = [whole[k][whole[k][:, 0] > start] for k in names]

    def fixed(s):
        found = []
        for name, curve in zip(names, data, strict=True):
            inside = (curve[:, 1] > s / width) & (curve[:, 1] < s * width)
            key = name, tuple(curve[inside, 0])
            if key not in fits:
                fits[key] = local(curve, s, width)
            if fits[key] is None or not curve[inside][-1, 1] < s < curve[inside][0, 1]:
                return None
            found.append(fits[key])
        return found

    def state(
        pair, s
    ):  # logarithm of the ratio of the rates, its standard error, and whether it is used
        (a, da), (b, db) = (moved(t, s) for t in pair)
        return b - a, math.hypot(da, db), max(da, db) < limit

    ends = np.unique(np.concatenate([c[:, 1] * f for c in data for f in (1, width, 1 / width)]))
    found, before, seen = [], None, []
    for low, high in pairwise(ends):
        pair = fixed((low * high) ** 0.5) if high / low > 1 + 1e-9 else None
        if pair is None:
            continue
        one, other = state(pair, low), state(pair, high)
        if before and before[0] == low and before[1][0] * one[0] < 0 and before[1][2] and one[2]:
            found.append((low, [local(c, low * (1 - 1e-9), width) for c in data]))
        if one[0] * other[0] < 0:
            s = low * (high / low) ** (one[0] / (one[0] - other[0]))
            if state(pair, s)[2]:
                found.append((s, [local(c, s, width) for c in data]))
        before = high, other
        seen += [(s, *v[:2]) for s, v in ((low, one), (high, other)) if v[2]]
    if not seen:
        return None
    out = {"ratio": [math.exp(f(v for _, v, _ in seen)) for f in (min, max)], "points": found}
    if found:
        below = [abs(v / e) for s, v, e in seen if s < found[0][0]]
        above = [abs(v / e) for s, v, e in seen if s > found[-1][0]]
        out["sides"] = [max(below, default=0), max(above, default=0)]
    return out


def apart(tests: list) -> float:
    """Difference of the two exponents at the common point in standard errors."""
    one, other = tests
    return (one["n"] - other["n"]) / math.hypot(one["error"], other["error"])


def groups(stresses: list[float]) -> list[list[float]]:
    """Stresses in groups. Neighbours that differ by less than 2 % belong to one group."""
    found = []
    for v in sorted(stresses):
        if found and v < found[-1][-1] * 1.02:
            found[-1].append(v)
        else:
            found.append([v])
    return found


def meetings() -> tuple[Table, str]:
    """All pairs of relaxation tests of [2] at one temperature, with other first times and widths of the fit:
    the pairs with a common point, and what is said about the others."""
    about = {r["test"]: r for r in read("relaxation.csv") if r["source"] == "[2]"}
    names, lines, never, vague, sides, whole, fits = list(about), [], [], [], [], others(), {}
    for i, first in enumerate(names):
        for second in names[i + 1 :]:
            if about[first]["celsius"] != about[second]["celsius"]:
                continue

            def every(start, limit=KNOWN, pair=(first, second)):
                rows = [scan(*pair, start, w, whole, fits, limit) for w in WIDTHS[1:]]
                return [r for r in rows if r]

            sets = [every(t) for t in STARTS]
            strain = " and ".join(about[k]["strain_percent"] for k in (first, second))
            celsius = about[first]["celsius"]
            if not any(r["points"] for rows in sets for r in rows):
                values = [v for rows in sets for r in rows for v in r["ratio"]]
                never.append((celsius, strain, values))
                free = [p for t in STARTS for r in every(t, math.inf) for p in r["points"]]
                if free:
                    where = " and ".join(span(g, 0) for g in groups([p[0] for p in free]))
                    errors = [max(t["rate error"] for t in p[1]) for p in free]
                    vague.append(
                        f"{strain} % at {celsius} °C at {where} MPa, where the larger of the two standard errors is {span(errors, 2)}"
                    )
                continue
            for start, rows in zip(STARTS, sets, strict=True):
                met = [r for r in rows if r["points"]]
                points = [p for r in met for p in r["points"]]
                if len(met) == len(WIDTHS[1:]):
                    low, high = (min(r["sides"][j] for r in met) for j in (0, 1))
                    sides.append(f"{low:.1f} and {high:.1f} ({strain} %, points after {start} h)")
                known = int(celsius), *(float(about[k]["strain_percent"]) for k in (first, second))
                lines += [
                    [*known, start, len(met), len(WIDTHS[1:]), *place] for place in places(points)
                ]
    words = "; ".join(
        f"{strain} % at {celsius} °C ({span(values, 2) if values else 'no common range of stress'})"
        for celsius, strain, values in never
    )
    rule = f"A rate is used if the standard error of its logarithm is below {KNOWN}. Common points that differ by less than 2 % in stress are counted as one. If the evaluations give several common points, the slopes are not given."
    reach = f"The change of the order of the rates is significant if their ratio differs from 1 on both sides of the common point. Where a common point is found with every width, the logarithm of the ratio reaches at least these numbers of standard errors below and above it: {'; '.join(sides)}."
    text = f"No common point was found for the other pairs. In brackets, the ratio of the rates, second to first test: {words}."
    if vague:
        text += f" This result depends on the limit of {KNOWN}. Without it, the order of the rates changes for the pair {'; '.join(vague)}. The rates are not known well enough there for a conclusion."
    limits = {
        f"{end} {quantity}": unit
        for quantity, unit in (
            *(("stress of the common point", "MPa"), ("n_r, first test", "none")),
            *(("n_r, second test", "none"), ("difference of the two", "standard errors")),
        )
        for end in ("lowest", "highest")
    }
    table = Table(
        "Pairs of relaxation tests on Grade 91 (JAEA) that have the same stress and rate at a common point. A pair "
        "with two groups of common points has two rows, and its slopes are not given",
        {
            "temperature": "°C",
            "total strain, first test": "%",
            "total strain, second test": "%",
            "points used after": "h",
            "widths with a common point": "none",
            "widths tried": "none",
            **limits,
        },
        lines,
    )
    return table, "\n\n".join([rule, reach, text])


def places(points: list) -> list[list]:
    """The groups of common points: lowest and highest stress, slopes and difference. The slopes belong to one
    group only."""
    stresses = groups([p[0] for p in points])
    if not stresses:
        return [[None] * 8]
    if len(stresses) > 1:
        return [[min(g), max(g), *[None] * 6] for g in stresses]
    one, other = ([p[1][j]["n"] for p in points] for j in (0, 1))
    values = stresses[0], one, other, [apart(p[1]) for p in points]
    return [[f(v) for v in values for f in (min, max)]]


def drift() -> tuple[float, float]:
    """Opposite linear drift of the two recorded stresses in MPa per 1,000 h for which n_r is equal.

    n_r is taken at the time at which the recorded stress is 72 MPa.
    """
    data = {k: v[v[:, 0] > 10] for k, v in others().items() if k in CROSS}
    when = {k: local(v, 72, 1.2)["hours"] for k, v in data.items()}

    def slopes(d: float) -> list[float]:
        n = []
        for k, sign in zip(CROSS, (-1, 1), strict=True):
            t, s = data[k].T
            here = np.column_stack([t, s + sign * d * t / 1000])
            n.append(local(here, 72 + sign * d * when[k] / 1000, 1.2)["n"])
        return n

    low, high = 0.0, 5.0
    for _ in range(25):
        middle = (low + high) / 2
        one, other = slopes(middle)
        low, high = (middle, high) if one > other else (low, middle)
    return middle, one


def steady() -> str:
    d, n = drift()
    strain = d / 170e3
    return f"Both exponents would be {n:.0f} if the recorded stress had drifted by +{d:.1f} MPa per 1,000 h in the test at 0.1 % and by −{d:.1f} MPa per 1,000 h in that at 0.2 %. This corresponds to an error of the strain of {strain * 1e5:.1f}·10⁻⁵ per 1,000 h, or to a change of the temperature of {strain / 1.2e-5:.1f} K per 1,000 h at constant length."


PAIRS = [
    ("JAEA 500 0.2", "JAEA 550 0.2"),
    ("JAEA 500 0.3", "JAEA 550 0.3"),
    ("JRC 550 0.35 a", "JRC 600 0.35 a"),
    ("JRC 550 0.35 b", "JRC 600 0.35 b"),
    ("JRC 550 0.35 a", "JRC 600 0.35 b"),
    ("NML 550 1.8", "NML 600 1.8"),
    ("NML 600 1.8", "NML 625 1.8"),
]


def energies() -> tuple[str, list]:
    """Apparent activation energy of relaxation at equal total strain and stress."""
    data = others()
    about = {r["test"]: r for r in read("relaxation.csv")}
    lines = [
        "| Source | Total strain, % | Temperatures, °C | Stress, MPa | Times, h | Q_r, kJ/mol |",
        "|---|---|---|---|---|---|",
    ]
    found = []
    for cold, hot in PAIRS:
        one, other = data[cold], data[hot]
        t1, t2 = (float(about[k]["celsius"]) for k in (cold, hot))
        stiff = [modulus(t + KELVIN, "ferrite") for t in (t1, t2)]
        first = 0.09 if "JRC" in cold else 0.3
        one, other = (c[c[:, 0] >= first] for c in (one, other))
        low, high = one[:, 1].min() * 1.01, other[:, 1].max() * 0.99
        s = (low * high) ** 0.5
        values = []
        for width in WIDTHS[2:]:
            a, b = local(one, s, width), local(other, s, width)
            if a and b:
                ease = (1 / (t1 + KELVIN) - 1 / (t2 + KELVIN)) / GAS
                values.append(math.log(b["rate"] / stiff[1] / (a["rate"] / stiff[0])) / ease)
                times = a["hours"], b["hours"]
        if not values:
            continue
        name = (
            f"{about[cold]['source']}{' (a), (b)' if cold[-1] != hot[-1] and 'JRC' in cold else ''}"
        )
        found.append((cold, t1, t2, s, min(values), max(values)))
        lines.append(
            f"| {name} | {about[cold]['strain_percent']} | {t1:.0f} and {t2:.0f} | {s:.0f} | {two(times[0])} and {two(times[1])} | {min(values):.0f} to {max(values):.0f} |"
        )
    return "\n".join(lines), found


def common() -> str:
    """Criterion P14: activation energies of the minimum creep rate and the time to rupture, plate of [3]."""
    rows = [r for r in read("minimum.csv") if r["source"] == "[3]"]
    t, s, rate, life = (
        np.array([float(r[k]) for r in rows]) for k in ("celsius", "stress", "rate", "rupture")
    )
    ease = -1 / GAS * (1 / (t + KELVIN) - np.mean(1 / (t + KELVIN)))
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


def criteria(pipe: Pipe, found: list, pairs: list, spread: dict) -> str:
    used = [f for f in found if f[7]]
    everything = [n for v in spread["n_i"].values() for n in v]
    short = [f for f in found if f[2]["n"] < 10 and f[0] < 120]
    under = ", ".join(f"{f[1]} at {f[0]} MPa ({f[2]['n']:.1f})" for f in short)
    values = ", ".join(f"{p[4]:.0f} to {p[5]:.0f}" for p in pairs)
    sixty = [f for f in used if f[0] == 60]
    _, by_heat = timescales.heat_table()
    each = {k: v[0]["product"][1] for k, v in by_heat.items() if not k.startswith("all")}
    out = [k for k, (v, e) in each.items() if abs(v) > 2 * e]
    fits = [f[6] for f in timescales.nims()[1]]
    return "\n".join(
        [
            "| Rule | Criterion | Result | Verdict |",
            "|---|---|---|---|",
            f"| **P12a** | Where the exponent of the minimum creep rate is below 8: n_r ≥ 10, unless the creep rate at constant stress increases with strain | Satisfied at {len([f for f in found if f[0] < 120]) - len(short)} of {len([f for f in found if f[0] < 120])} points in P92. Below 10: {under}. An increasing creep rate is not shown there | not satisfied |",
            "| **P12b** | No trend of n_r with stress | n_r decreases with the stress in P92 | not satisfied |",
            f"| **P13** | Description (v) of the draft on the exponent is excluded by an activation energy at constant state more than two standard errors below 669 kJ/mol | Q_r of {values} kJ/mol, but the specimens of a pair are not in the same state (see Table 7) | not evaluable. The second part, ΔQ_i/Δn_i = θ_μ, is not evaluable either |",
            f"| **P14** | One factor D(T) is excluded if the activation energies of minimum creep rate and time to rupture differ by more than two standard errors | [2]: {len(out)} of {len(each)} heats ({', '.join(out)}). [3]: not exceeded | excluded for {len(out)} of {len(each)} heats, if the strength is proportional to the modulus. With a strength of free temperature dependence, one factor describes forging F8 as well (Table 9) |",
            f"| **P15a** | n_i from 8 to 16 at every intersection | {', '.join(f'{f[5]:.1f}' for f in used)} at three intersections. At the fourth, EFU-4 at 40 MPa, n_i is not determined. If the evaluation is varied, {min(everything):.1f} to {max(everything):.1f} | satisfied at three of four intersections by the central values |",
            f"| **P15b** | Same n_i at the same stress from different relaxation tests | {sixty[0][5]:.1f} and {sixty[1][5]:.1f} at 60 MPa | satisfied, but the two states differ, so that the theory does not require equal values, and the error is about 2 |",
            f"| **P17** | Independent data: the difference of P14 is positive by more than two standard errors | {min(fits):.0f} to {max(fits):.0f} kJ/mol in all six fits of NIMS [8]. Standard errors are not available | sign as predicted; not fully evaluable |",
        ]
    )


def prediction() -> str:
    lines = [
        "| Test | Measured, MPa | Strain hardening, MPa | Time hardening, MPa |",
        "|---|---|---|---|",
    ]
    for r in read("predicted.csv"):
        m, a, b = (float(r[k]) for k in ("measured", "strain_hardening", "time_hardening"))
        lines.append(
            f"| {r['test']} | {m:.0f} | {a:.0f} ({100 * (a / m - 1):+.0f} %) | {b:.0f} ({100 * (b / m - 1):+.0f} %) |"
        )
    return "\n".join(lines).replace("-", "−").replace("−−−", "---").replace("EFU−", "EFU-")


def results(pipe: Pipe) -> dict[str, Table]:
    """The tables that the textbook shows."""
    rows, found = states(pipe)
    return {
        "equal-state": equal_state(rows, ranges(pipe, found)[1]),
        "creep-rate-ratios": laws(pipe),
        "common-points": meetings()[0],
        "other-products": other_products(),
    }


def tables(pipe: Pipe) -> dict[str, str]:
    """The other tables and sentences of record.md."""
    _, found = states(pipe)
    energy, pairs = energies()
    words, spread = ranges(pipe, found)
    return {
        "minimum": exponents(pipe),
        "published": published(),
        "ranges": words,
        "prediction": prediction(),
        "grade 91": grade91(),
        "meetings": meetings()[1],
        "steady": steady(),
        "energies": energy,
        "heats": timescales.heat_table()[0],
        "descriptions": timescales.description_table()[0],
        "degree": f"With polynomials of the third degree for the rate and of the second for the product, the four values are: {timescales.check()}.",
        "nims": timescales.nims()[0],
        "common": common(),
        "criteria": criteria(pipe, found, pairs, spread),
    }


def rates(curve: np.ndarray, stiffness: float, width: float = WIDTH) -> list:
    """Creep rate along a relaxation test at stresses in steps of 2 %."""
    top, low = curve[0, 1], curve[-1, 1]
    found = []
    for s in np.geomspace(top, low, max(int(math.log(top / low) / 0.02), 2)):
        here = local(curve, s, width)
        if here and here["rate error"] < KNOWN:
            found.append([s, here["rate"] / stiffness])
    return found


def figures() -> dict:
    """Numbers of the graphs in theory.html."""
    pipe = Pipe()
    _, found = states(pipe)
    _, spread = ranges(pipe, found)
    ratios = [v for row in laws(pipe).rows for v in row[4:6] if v]
    everything = [n for v in spread["n_i"].values() for n in v]
    lower = [1 / v for v in ratios if v < 1]
    _, crossed = crossing()
    _, by_heat = timescales.heat_table()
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
        "crossings": [
            [f[0], f[1], f[2], min(f[3]), max(f[3]), min(f[4]), max(f[4]), min(f[5]), max(f[5])]
            for f in crossed
        ],
        "spread": [min(everything), max(everything)],
        "factors": [min(lower), max(lower)],
        "heats": [
            [k, *(v[0][name][1] for name in ("rate", "life", "product"))]
            for k, v in by_heat.items()
        ],
        "nims": [f[:3] + f[4:7] for f in timescales.nims()[1]],
        "predicted": [
            [r["test"], *(float(r[k]) for k in ("measured", "strain_hardening", "time_hardening"))]
            for r in read("predicted.csv")
        ],
    }


def brief(x):
    """Four significant digits."""
    if isinstance(x, dict):
        return {str(k): brief(v) for k, v in x.items()}
    if isinstance(x, list | tuple):
        return [brief(v) for v in x]
    return float(f"{x:.4g}") if isinstance(x, float) else x


def page() -> None:
    """Puts the numbers of the graphs into theory.html."""
    path = HERE / "theory.html"
    block = f"/* data */\n{json.dumps(brief(figures()), ensure_ascii=False)}\n/* end of data */"
    text = path.read_text(encoding="utf-8")
    text, count = re.subn(
        r"/\* data \*/\n.*?/\* end of data \*/", lambda m: block, text, flags=re.S
    )
    if count != 1:
        raise SystemExit("theory.html: no place for the data")
    path.write_text(text, encoding="utf-8")


def main() -> None:
    if "--page" in sys.argv:
        page()
        return
    pipe = Pipe()
    for name, text in tables(pipe).items():
        print(f"{name}\n{text}\n")
    keep(__file__, results(pipe), "--write" in sys.argv)


if __name__ == "__main__":
    main()
