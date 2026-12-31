"""The data of README.md against the theorems of StressExponent.lean.

    python compare.py                        print the tables, in seconds
    python compare.py --write                put them into README.md
    python compare.py --cut Creep_Data.csv   make data/database.csv from the published data set

The rules are in plan.md, with the time at which each was written. The sources are in README.md."""

# ruff: noqa: E501  (rows of tables)
from __future__ import annotations

import csv
import math
import re
import sys
from collections import defaultdict
from itertools import pairwise
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, least_squares
from scipy.stats import binomtest

HERE = Path(__file__).parent
DATA = HERE / "data"
CASTS = HERE / "../../series/papers/part-9-probabilistic-creep/numerics/src/part9/data"
GAS = 8.314462618e-3  # kJ/(mol K)
BOLTZMANN = 1.380649e-23
KELVIN = 273.15
# Frost and Ashby, Deformation-Mechanism Maps, Table 8.1: shear modulus at 300 K in MPa, its slope times
# the melting point over itself, melting point, Burgers vector, D0 and Q of self-diffusion
STEELS = {
    "austenite": (8.1e4, -0.85, 1680, 2.58e-10, 3.7e-5, 280),
    "ferrite": (8.1e4, -1.09, 1753, 2.48e-10, 2.0e-4, 251),
}
ALLOY = 302.5  # self-diffusion in CrMnFeCoNi, the middle of 288 to 317 kJ/mol


def modulus(kelvin, steel="austenite"):
    start, slope, melting, *_ = STEELS[steel]
    return start * (1 + slope * (kelvin - 300) / melting)


def theta_modulus(kelvin, steel="austenite"):
    """How fast the modulus falls, as a theta in kJ/mol."""
    start, slope, melting, *_ = STEELS[steel]
    return -GAS * kelvin**2 * start * slope / melting / modulus(kelvin, steel)


def natural(stress, kelvin, steel="austenite"):
    """D mu b/(k T) (stress/mu)^3 in 1/s: the size of the rate if nothing but the modulus and
    self-diffusion matters."""
    *_, burgers, d0, heat = STEELS[steel]
    mu = modulus(kelvin, steel)
    diffusion = d0 * np.exp(-heat / GAS / kelvin)
    return diffusion * mu * 1e6 * burgers / (BOLTZMANN * kelvin) * (stress / mu) ** 3


def read(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8") as file:
        return list(csv.DictReader(file))


def number(text: str) -> float | None:
    try:
        return float(text.replace(",", ""))
    except ValueError:
        return None


# --- the published data set -------------------------------------------------------------------

SAME = [
    *("Reference", "Alloy Designation", "Alloy Grade", "Heat", "C, wt.%", "N, wt.%", "Cu, wt.%"),
    *("Manufacturing", "Treatment", "Treatment categories", "Treatment temperature, C"),
    *("Post treatment temperature, C", "Post treatment time, h", "Cooling", "Length (mm)"),
    *("Thickness (mm)", "Specimen Stock Type"),
]  # tests that agree in all of these make a group
VALUES = {
    "stress": "Stress (Mpa)",
    "temperature": "Temperature of Creep Test (C)",
    "rate": "Minimum Creep Rate (%/h)",
}
OTHER_TESTS = {"17", "19", "23", "25"}  # references with small punch tests and the like
PER_SECOND = {"39", "48"}  # see README.md: their rates can only be in 1/s


def cut(path: Path) -> None:
    """The uniaxial tests of austenitic stainless steels with a minimum creep rate."""
    with path.open(encoding="utf-8-sig") as file:
        rows = list(csv.reader(file))
    head = rows[1]
    groups: dict[tuple, list[list]] = defaultdict(list)
    for row in (dict(zip(head, r, strict=False)) for r in rows[2:]):
        note = row["Comments and Notes"] + row["Specimen Stock Type"]
        values = [number(row[v]) for v in VALUES.values()]
        if (
            row["Alloy Group"] == "Stainless Steel"
            and row["Irradiated Specimen"] != "Yes"
            and row["Notch"] != "notched"
            and row["Reference"] not in OTHER_TESTS
            and not re.search("punch|ring|impression|FSP|converted", note, re.IGNORECASE)
            and all(values)
        ):
            groups[tuple(row[k] for k in SAME)].append(values)
    # the data set has some tests twice, with other notes: they stay in the largest group only
    seen = set()
    for key in sorted(groups, key=lambda k: -len(groups[k])):
        mine = [(key[0], key[1], key[3], *test) for test in groups[key]]
        groups[key] = [list(t[3:]) for t in mine if t not in seen]
        seen |= set(mine)
    groups = {k: v for k, v in groups.items() if v}
    with (DATA / "database.csv").open("w", encoding="utf-8", newline="") as file:
        out = csv.writer(file, lineterminator="\n")
        out.writerow(["group", "reference", "steel", "heat", *VALUES])
        for k, (key, tests) in enumerate(sorted(groups.items()), 1):
            for test in tests:
                out.writerow([k, key[0], key[1], key[3], *(f"{v:.6g}" for v in test)])


def database() -> dict[tuple, dict[float, np.ndarray]]:
    """Group -> temperature in K -> rows of ln stress in MPa and ln rate in 1/s."""
    groups: dict[tuple, dict] = defaultdict(lambda: defaultdict(list))
    for row in read(DATA / "database.csv"):
        if float(row["temperature"]) < 400:  # one test at 223.6 °C, a wrong entry
            continue
        unit = 1 if row["reference"] in PER_SECOND else 3.6e5
        point = math.log(float(row["stress"])), math.log(float(row["rate"]) / unit)
        key = int(row["group"]), row["reference"], row["steel"], row["heat"]
        groups[key][float(row["temperature"]) + KELVIN].append(point)
    return {k: {t: np.array(v) for t, v in sorted(g.items())} for k, g in groups.items()}


def name(key: tuple) -> str:
    _, reference, steel, heat = key
    steel = {"SS316H": "316H", "SS316L": "316L"}.get(steel, steel)
    return f"{steel}{f', heat {heat}' if heat else ''}, ref. {reference}"


def fit(columns: list, y) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Least squares: the constants, their covariance and the residuals."""
    a = np.column_stack(columns)
    c = np.linalg.lstsq(a, y, rcond=None)[0]
    rest = y - a @ c
    return c, np.linalg.inv(a.T @ a) * (rest @ rest) / max(len(y) - len(c), 1), rest


# --- P1 and P2, the first plan ------------------------------------------------------------------


def casts() -> tuple[dict, list]:
    bars: dict[tuple, list] = defaultdict(list)
    for row in read(CASTS / "bars.csv"):
        if row["rate"]:
            key = row["cast"], row["condition"], float(row["temperature"])
            bars[key].append((float(row["stress"]), math.log(float(row["rate"]))))
    slow: dict[tuple, list] = defaultdict(list)
    for row in read(CASTS / "long.csv"):
        slow[row["cast"], row["condition"], float(row["stress"])].append(
            math.log(float(row["rate"]))
        )
    return bars, sorted((*k, np.mean(v)) for k, v in slow.items())


def mechanisms(a: float, b: float, ra: float, rb: float) -> dict:
    """Each mechanism of the plan through two points, as ln rate against stress."""
    n = (rb - ra) / math.log(b / a)
    gain = math.exp((rb - ra) / 3)
    threshold = (gain * a - b) / (gain - 1)

    def heat(s: float, t: float) -> float:
        big, small = s / t, a / t
        ratio = big - small + math.log1p(-math.exp(-2 * big)) - math.log1p(-math.exp(-2 * small))
        return ra + 2 * math.log(s / a) + ratio

    def cube(s: float) -> float:
        if s <= threshold:
            return -math.inf
        return ra + 3 * math.log((s - threshold) / (a - threshold))

    found = {"threshold": cube, "spread": lambda s: ra + n * math.log(s / a)}
    if n > 3:
        scale = brentq(lambda t: heat(b, t) - rb, 1, 1e5)
        found["heat"] = lambda s: heat(s, scale)
    return found


def first_plan() -> tuple[str, dict]:
    bars, slow = casts()
    lines = [
        "| Cast | Stress, MPa | n from there to 207 MPa | n from 207 to 241 MPa | threshold | heat | spread |",
        "|---|---|---|---|---|---|---|",
    ]
    scores = defaultdict(list)
    for cast, condition, stress, rate in slow:
        for state in ("received", "reannealed"):
            tests = bars.get((cast, state, 593.0), [])
            high = sorted({s for s, _ in tests})
            if len(high) < 2:
                continue
            a, b = high[0], high[-1]
            ra, rb = (np.mean([r for s, r in tests if s == x]) for x in (a, b))
            found = mechanisms(a, b, ra, rb)
            row = []
            for m in ("threshold", "heat", "spread"):
                error = (found[m](stress) - rate) / math.log(10) if m in found else math.nan
                scores[m].append(abs(error))
                row.append(
                    "no creep" if error == -math.inf else "-" if error != error else f"{error:+.1f}"
                )
            low, top = (ra - rate) / math.log(a / stress), (rb - ra) / math.log(b / a)
            label = f"{cast} {state}" + ("" if condition == state else f", slow test {condition}")
            lines.append(f"| {label} | {stress:.0f} | {low:.1f} | {top:.1f} | {' | '.join(row)} |")
    middle = {m: float(np.nanmedian(v)) for m, v in scores.items()}
    cells = " | ".join("none" if math.isinf(v) else f"{v:.1f}" for v in middle.values())
    lines.append(f"| **Median size of the error** | | | | {cells} |")
    return "\n".join(lines), middle


def signs() -> dict:
    """P1 in the database: does the exponent rise with the stress?"""
    up = total = 0
    for group in database().values():
        for tests in group.values():
            x, y = tests.T
            if len(set(x)) < 4 or np.ptp(x) < math.log(1.5):
                continue
            x = x - (x.max() + x.min()) / 2
            c, *_ = fit([np.ones_like(x), x, x**2], y)
            up, total = up + (c[2] > 0), total + 1
    return {"up": up, "groups": total, "p": binomtest(up, total, alternative="greater").pvalue}


# --- P3 and P7: neighbouring temperatures ---------------------------------------------------------


def neighbours() -> list[dict]:
    """n and Q in the middle of the stresses that two neighbouring temperatures share."""
    found = []
    for key, group in database().items():
        lines = {}
        for t, tests in group.items():
            x, y = tests.T
            if len(set(x)) >= 3 and np.ptp(x) >= math.log(1.25):
                lines[t] = (*fit([np.ones_like(x), x - x.mean()], y)[:2], x)
        for a, b in pairwise(lines):
            (ca, va, xa), (cb, vb, xb) = lines[a], lines[b]
            low, high = max(xa.min(), xb.min()), min(xa.max(), xb.max())
            if not 20 <= b - a <= 130 or low > high + math.log(1.2):
                continue
            x, scale = (low + high) / 2, GAS / (1 / a - 1 / b)
            up, down = np.array([1, x - xb.mean()]), np.array([1, x - xa.mean()])
            q, dq = (
                scale * (up @ cb - down @ ca),
                scale * math.sqrt(up @ vb @ up + down @ va @ down),
            )
            n, dn = (ca[1] + cb[1]) / 2, math.sqrt(va[1, 1] + vb[1, 1]) / 2
            t = 2 / (1 / a + 1 / b)
            level = (up @ cb + down @ ca) / 2 - math.log(natural(math.exp(x), t))
            found.append(
                dict(key=key, a=a, b=b, t=t, s=math.exp(x), n=n, dn=dn, q=q, dq=dq, phi=level)
            )
    return found


def in_line(rows: list[dict], free: bool) -> tuple[np.ndarray, np.ndarray, float]:
    """The line Q = Q_D + theta (n - 3) with errors in both, and chi squared over its degrees."""
    n, dn, q, dq = (np.array([r[k] for r in rows]) for k in ("n", "dn", "q", "dq"))
    start = [30.0, 280.0] if free else [30.0]

    def rest(p):
        return (q - (p[1] if free else 280) - p[0] * (n - 3)) / np.hypot(dq, p[0] * dn)

    r = least_squares(rest, start)
    error = np.sqrt(np.diag(np.linalg.inv(r.jac.T @ r.jac)))
    return r.x, error, float(r.fun @ r.fun / (len(n) - len(start)))


def prefactor(row: dict) -> tuple[float, float]:
    """Theorem 5: the decimal logarithm of A, and its standard error from those of n and Q."""
    t, theta = row["t"], theta_modulus(row["t"])
    base = STEELS["austenite"][5] - GAS * t + 2 * theta  # D/(T mu^2) at a fixed stress
    down = (GAS * t + theta) * math.log(10)
    height = (row["q"] - base - theta * (row["n"] - 3)) / down
    return height + row["phi"] / math.log(10), math.hypot(row["dq"], theta * row["dn"]) / down


def pairs_table() -> str:
    lines = [
        "| Steel | °C | MPa | n | Q, kJ/mol | (Q - 280)/(n - 3) | the modulus gives | log₁₀ A of a barrier |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for r in steel_316():
        ratio = (r["q"] - 280) / (r["n"] - 3)
        error = math.hypot(r["dq"], ratio * r["dn"]) / (r["n"] - 3)
        a, da = prefactor(r)
        lines.append(
            f"| {name(r['key'])} | {r['a'] - KELVIN:.0f} and {r['b'] - KELVIN:.0f} | {r['s']:.0f} | {r['n']:.1f} ± {r['dn']:.1f}"
            f" | {r['q']:.0f} ± {r['dq']:.0f} | {ratio:.0f} ± {error:.0f} | {theta_modulus(r['t']):.1f} | {a:.1f} ± {da:.1f} |"
        )
    return "\n".join(lines)


def steel_316() -> list[dict]:
    """Pairs of Type 316 with an exponent and an activation energy that are known well enough."""
    return [r for r in neighbours() if r["key"][2] == "SS316H" and r["dn"] < 1 and r["dq"] < 80]


def barrier_spread(heat: str) -> tuple[float, float, float]:
    """P7 for one heat: the largest difference between two values of log A, its error, in errors."""
    rows = [prefactor(r) for r in neighbours() if r["key"][3] == heat]
    best = max(
        ((a - b, math.hypot(da, db)) for a, da in rows for b, db in rows), key=lambda v: v[0] / v[1]
    )
    return *best, best[0] / best[1]


def cast_line() -> dict:
    """n and Q of the 20 casts of Type 304 together, each with a level of its own."""
    bars, _ = casts()
    rows = [(c, k, s, t + KELVIN, r) for (c, k, t), v in bars.items() for s, r in v]
    levels = sorted({r[:2] for r in rows})
    x = np.array([math.log(r[2]) for r in rows])
    t = np.array([r[3] for r in rows])
    y = np.array([r[4] for r in rows])
    found = {}
    for label, part in (("all", t > 0), ("538 and 593", t < 880), ("593 and 649", t > 830)):
        own = [np.array([r[:2] == k for r in rows], float)[part] for k in levels]
        own = [column for column in own if column.any()]
        c, v, _ = fit([*own, x[part], -1 / (GAS * t[part])], y[part])
        n, q = c[-2:]
        ratio = (q - 280) / (n - 3)
        slope = np.array([-ratio, 1]) / (n - 3)
        found[label] = (
            n,
            v[-2, -2] ** 0.5,
            q,
            v[-1, -1] ** 0.5,
            ratio,
            math.sqrt(slope @ v[-2:, -2:] @ slope),
        )
    return found


def choices(casts_of_304: dict) -> str:
    """θ = (Q - Q_D)/(n - k) for other values of k and Q_D: Table 5 and the 20 casts at two temperatures."""
    pairs = [(r["n"], r["q"], theta_modulus(r["t"])) for r in steel_316()]
    pairs += [
        (casts_of_304[k][0], casts_of_304[k][2], theta_modulus(t + KELVIN))
        for k, t in (("538 and 593", 565), ("593 and 649", 621))
    ]
    lines = ["| | k = 2 | k = 3 | k = 4.5 |", "|---|---|---|---|"]
    for diffusion in (250, 280, 320):
        cells = []
        for k in (2, 3, 4.5):
            theta = sorted((q - diffusion) / (n - k) for n, q, _ in pairs)
            over = [(q - diffusion) / (n - k) / m for n, q, m in pairs]
            cells.append(
                f"{theta[0]:.0f} to {theta[-1]:.0f} ({min(over):.1f} to {max(over):.1f} times the modulus)"
            )
        lines.append(f"| Q_D = {diffusion} | {' | '.join(cells)} |")
    return "\n".join(lines)


def spread_table() -> str:
    """Theorem 11 with k = 3 and β = 7: n at some stresses, and its mean over a factor 3.5 below s_m."""
    ratios = (0.1, 0.2, 0.3, 0.4, 0.5, 0.7, 1.0)
    lines = [
        f"| | {' | '.join(f'σ = {r:g} s_m' for r in ratios)} | mean from 69 to 241 MPa, s_m = 241 MPa |",
        "|---|" + "---|" * (len(ratios) + 1),
    ]
    for slow in (100, 1000, 10000):
        p = np.array(ratios) ** 7 * (1 - 1 / slow)
        n = 3 + 7 * p / (p + 1 / slow)
        a = 69 / 241
        low = a**7 * (1 - 1 / slow) + 1 / slow
        mean = 3 + math.log(1 / low) / math.log(1 / a)
        lines.append(f"| S = {slow} | {' | '.join(f'{v:.1f}' for v in n)} | {mean:.1f} |")
    return "\n".join(lines)


# --- one curve for each steel ---------------------------------------------------------------------


def curves() -> tuple[str, dict]:
    """Four descriptions of all tests of one steel. AICc: lower is better, 10 is a clear difference."""
    lines = [
        "| Steel | Tests | Q and n constant | strength that follows the modulus | strength with a θ of its own | barrier, A constant |",
        "|---|---|---|---|---|---|",
    ]
    values = {}
    for key, group in database().items():
        group = {t: v for t, v in group.items() if 773 < t < 1123}
        if len(group) < 2 or sum(map(len, group.values())) < 13 or np.std([t for t in group]) < 20:
            continue
        x, y = np.concatenate(list(group.values())).T
        t = np.concatenate([np.full(len(v), k) for k, v in group.items()])
        z = y - np.log(natural(np.exp(x), t))
        size = len(y)

        def score(rest, constants, size=size) -> float:
            k = constants + 1
            return size * math.log(np.mean(rest**2)) + 2 * k + 2 * k * (k + 1) / (size - k - 1)

        def curve(theta, x=x, t=t, z=z):
            v = x - theta / GAS * (1 / t - 1 / 900) - 5
            return fit([np.ones_like(v), v, v**2], z)[2]

        one = np.ones(size)
        own = min(
            (least_squares(lambda p: curve(p[0]), [s]) for s in (0, 30, 60)), key=lambda r: r.cost
        )
        w, u = modulus(t) / t / 60, x - np.log(modulus(t)) + 5.5
        found = [
            score(fit([one, x, 1000 / t], y)[2], 3),
            score(fit([one, u, u**2], z)[2], 3),
            score(own.fun, 4),
            score(fit([one, w, w * u, w * u**2], z)[2], 4),
        ]
        values[name(key)] = found, own.x[0]
        best = min(found)
        cells = [f"{v - best:.0f}" for v in found]
        cells[2] += f" (θ = {own.x[0]:.0f})"
        lines.append(f"| {name(key)} | {size} | {' | '.join(cells)} |")
    return "\n".join(lines), values


# --- P4, P5 and P6: two ranges of stress in the literature ------------------------------------------


def ranges() -> list[dict]:
    found = []
    for row in read(DATA / "literature.csv"):
        t = (float(row["low_C"]) + float(row["high_C"])) / 2 + KELVIN if row["low_C"] else math.nan
        n1, q1, n2, q2 = (float(row[k]) for k in ("n_low", "Q_low", "n_high", "Q_high"))
        matrix = row["matrix"]
        diffusion = STEELS[matrix][5] if matrix in STEELS else ALLOY
        line = diffusion + (q2 - diffusion) / (n2 - 3) * (n1 - 3)
        fall = theta_modulus(t, matrix) if matrix in STEELS and t == t else math.nan
        found.append(
            row
            | dict(t=t, n1=n1, q1=q1, n2=n2, q2=q2, theta=(q2 - q1) / (n2 - n1), modulus=fall)
            | dict(line=line - q1, same=q2 - q1, diffusion=diffusion - q1)
        )
    return found


def ranges_table() -> tuple[str, dict]:
    lines = [
        "| Material | Rule | n and Q at low stress | n and Q at high stress | θ of the stress between them | the modulus gives | error of P5 |",
        "|---|---|---|---|---|---|---|",
    ]
    rows = ranges()
    for r in rows:
        fall = "-" if math.isnan(r["modulus"]) else f"{r['modulus']:.0f}"
        error = f"{r['line']:+.0f}" if r["counts"] == "yes" else "-"
        lines.append(
            f"| {r['material']} | {'counts' if r['counts'] == 'yes' else r['counts']} | {r['n1']:g}, {r['q1']:.0f} | {r['n2']:g}, {r['q2']:.0f}"
            f" | {r['theta']:.0f} | {fall} | {error} |"
        )
    counted = [r for r in rows if r["counts"] == "yes"]
    order = sum(r["theta"] > 0 for r in counted)
    steel = [r for r in rows if not math.isnan(r["modulus"])]
    return "\n".join(lines), {
        "order": order,
        "materials": len(counted),
        "p": binomtest(order, len(counted), alternative="greater").pvalue,
        "sources": len({r["source"] for r in counted}),
        **{
            k: float(np.median([abs(r[k]) for r in counted])) for k in ("line", "same", "diffusion")
        },
        "least": min(r["theta"] for r in rows if r["counts"] != "one Q for both"),
        "most": max(r["theta"] for r in rows),
        "over modulus": min(r["theta"] / r["modulus"] for r in steel),
    }


def strengths(steel: str) -> tuple[np.ndarray, np.ndarray]:
    rows = [
        (float(r["temperature"]), float(r["strength"]))
        for r in read(DATA / "tensile.csv")
        if r["steel"] == steel
    ]
    t, strength = np.array(rows).T
    return t, strength


def tensile() -> str:
    """P3: the fall of the tensile strength of Type 316 between the temperatures of the best heat."""
    strength = dict(zip(*strengths("316"), strict=True))
    lines = ["| °C | tensile strength, MPa | its θ | θ from creep |", "|---|---|---|---|"]
    for r in neighbours():
        if r["key"][3] == "HEDL2990":
            a, b = (round(r[k] - KELVIN) for k in ("a", "b"))
            fall = GAS * math.log(strength[a] / strength[b]) / (1 / r["a"] - 1 / r["b"])
            creep = (r["q"] - 280) / (r["n"] - 3)
            lines.append(
                f"| {a} and {b} | {strength[a]:.0f} and {strength[b]:.0f} | {fall:.0f} | {creep:.0f} |"
            )
    return "\n".join(lines)


def iron(stress, kelvin):
    """The creep rate of pure γ-iron in 1/s, Table 8.1 of Frost and Ashby, continued to lower temperatures."""
    mu = modulus(kelvin)
    diffusion = 1.8e-5 * math.exp(-270 / GAS / kelvin)
    return 4.3e5 * diffusion * mu * 1e6 * 2.58e-10 / (BOLTZMANN * kelvin) * (stress / mu) ** 4.5


def far_end() -> dict:
    """P8: from the slowest test straight to γ-iron at the tensile strength."""
    groups = []
    for key, group in database().items():
        if key[2] == "SS316H":
            groups += [("316", t, v) for t, v in group.items() if t <= 816 + KELVIN]
    bars, slow = casts()
    for cast in {c for c, *_ in slow}:
        tests = list(bars.get((cast, "received", 593.0), []))
        tests += [(s, r) for c, k, s, r in slow if (c, k) == (cast, "received")]
        if tests and min(tests)[0] < 200:
            groups.append(
                (
                    "304",
                    593 + KELVIN,
                    np.array([(math.log(s), r - math.log(3.6e5)) for s, r in tests]),
                )
            )
    errors = []
    for steel, t, tests in groups:
        x, y = tests.T
        a, b = x.min(), x.max()
        if b - a < math.log(1.25):
            continue
        strength = np.interp(t - KELVIN, *strengths(steel))
        low, high = y[x == a].mean(), y[x == b].mean()
        n = (math.log(iron(strength, t)) - low) / (math.log(strength) - a)
        errors.append([(low + k * (b - a) - high) / math.log(10) for k in (n, 10)])
    size = np.median(np.abs(errors), axis=0)
    return {
        "groups": len(errors),
        "error": size[0],
        "error with n = 10": size[1],
        "too fast": int((np.array(errors)[:, 0] > 0).sum()),
    }


def low_points() -> dict:
    """Cast of Type 304 -> stress and ln rate (%/h) at 593 °C as received, for casts with a slow test."""
    bars, slow = casts()
    found = {}
    for cast in sorted({c for c, k, *_ in slow if (c, k, 593.0) in bars}):
        tests: dict[float, list] = defaultdict(list)
        for s, r in bars[cast, "received", 593.0]:
            tests[s].append(r)
        for c, k, s, r in slow:
            if (c, k) == (cast, "received"):
                tests[s].append(r)
        if len(tests) >= 3:
            found[cast] = [(s, float(np.mean(v))) for s, v in sorted(tests.items())]
    return found


def low_stress() -> str:
    """The exponents of the casts of Type 304 between neighbouring stresses, and how slow the steel is."""
    lines = [
        "| Cast | Exponents, from low to high stress | Rate over D μb/(kT) (σ/μ)³ | γ-iron would creep faster by |",
        "|---|---|---|---|",
    ]
    for cast, points in low_points().items():
        slopes = "; ".join(
            f"{(rb - ra) / math.log(b / a):.1f} ({a:.0f} to {b:.0f} MPa)"
            for (a, ra), (b, rb) in pairwise(points)
        )
        size = "; ".join(
            f"{math.exp(r) / 3.6e5 / natural(s, 593 + KELVIN):.2g} ({s:.0f} MPa)" for s, r in points
        )
        slower = "; ".join(
            f"{3.6e5 * iron(s, 593 + KELVIN) / math.exp(r):.2g} times ({s:.0f} MPa)"
            for s, r in points
        )
        lines.append(f"| {cast} | {slopes} | {size} | {slower} |")
    return "\n".join(lines)


def verdict(scores: dict, line: tuple, literature: dict) -> str:
    """What came out of each rule of plan.md."""
    up = signs()
    (slope, zero), (de, dz), _ = line[0]
    fixed, dfixed = line[1][0][0], line[1][1][0]
    own = [((r["q"] - 280) / (r["n"] - 3), theta_modulus(r["t"])) for r in steel_316()]
    ratios = sorted(a / b for a, b in own)
    apart, error, times = barrier_spread("HEDL2990")
    end = far_end()
    rows = [
        (
            "P1",
            "Does n rise or fall with the stress?",
            f"It rises in {up['up']} of {up['groups']} groups of tests",
            "undecided",
        ),
        (
            "P2",
            "Two fast tests predict a slow one. Median error below 0.5 in log₁₀",
            f"Threshold: no creep at all. Heat: {scores['heat']:.1f}. Spread: {scores['spread']:.1f}",
            "all three fail",
        ),
        (
            "P3",
            "Type 316: Q at n = 3 within 60 of 280 kJ/mol. θ within a factor 2 of the tensile strength's",
            f"Q = {zero:.0f} ± {dz:.0f} at n = 3, with θ = {slope:.0f} ± {de:.0f} (θ = {fixed:.1f} ± {dfixed:.1f} if Q is set to 280). The strength's θ: Table 10",
            "first half passes, second fails at two of three pairs",
        ),
        (
            "P4",
            "Higher n goes with higher Q, in two ranges of stress",
            f"In {literature['order']} of {literature['materials']} materials from {literature['sources']} sources, p = {literature['p']:.3f}",
            "passes",
        ),
        (
            "P5",
            "The line of Theorem 3 predicts Q at the low stress. Median error below 60 kJ/mol",
            f"{literature['line']:.0f} kJ/mol. The simple rules: {literature['same']:.0f} and {literature['diffusion']:.0f}",
            "fails",
        ),
        (
            "P6",
            "Type 316: θ above 3 times that of the modulus",
            f"{ratios[0]:.1f} to {ratios[-1]:.1f} times",
            "passes: such an obstacle needs help from heat",
        ),
        (
            "P7",
            "A barrier needs one prefactor A at all temperatures",
            f"Heat HEDL2990: log₁₀ A differs by {apart:.1f} ± {error:.1f}, which is {times:.1f} standard errors",
            "out for this heat, but no test, see plan.md",
        ),
        (
            "P8",
            "At its tensile strength the steel creeps like pure iron. Median error below 0.5",
            f"{end['error']:.2f}, too fast in {end['too fast']} of {end['groups']} groups. n = 10 for all: {end['error with n = 10']:.2f}",
            "fails",
        ),
    ]
    lines = ["| Rule | Question | Result | Verdict |", "|---|---|---|---|"]
    return "\n".join([*lines, *(f"| **{a}** | {b} | {c} | **{d}** |" for a, b, c, d in rows)])


def main() -> None:
    if "--cut" in sys.argv:
        cut(Path(sys.argv[sys.argv.index("--cut") + 1]))
        return
    one, scores = first_plan()
    curve, _ = curves()
    table, literature = ranges_table()
    line = in_line(steel_316(), True), in_line(steel_316(), False)
    cells = [
        f"| {k} °C | {n:.1f} ± {dn:.1f} | {q:.0f} ± {dq:.0f} | {r:.0f} ± {dr:.0f} |"
        for k, (n, dn, q, dq, r, dr) in cast_line().items()
    ]
    found = {
        "first": one,
        "low": low_stress(),
        "pairs": pairs_table(),
        "casts": "\n".join(
            [
                "| Type 304, 20 casts | n | Q, kJ/mol | (Q - 280)/(n - 3) |",
                "|---|---|---|---|",
                *cells,
            ]
        ),
        "choices": choices(cast_line()),
        "spread": spread_table(),
        "curves": curve,
        "ranges": table,
        "tensile": tensile(),
    }
    found["verdict"] = verdict(scores, line, literature)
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
