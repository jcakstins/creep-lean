"""Creep data of steels against the theorems of StressExponent.lean.

    uv run compare.py                        print the tables, and compare those that the textbook shows
                                             with results/, in seconds
    uv run compare.py --write                write these files
    uv run compare.py --cut Creep_Data.csv   make data/database.csv from the published data set

The rules are in plan.md, with the time at which each was written. The sources are in record.md."""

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
from common.constants import GAS, KELVIN, modulus, theta_modulus
from common.results import Table, keep
from common.tables import read
from scipy.optimize import least_squares, nnls
from scipy.stats import binomtest, chi2
from scipy.stats import f as fisher
from scipy.stats import t as student

HERE = Path(__file__).parent
DATA = HERE / "data"
CASTS = HERE / "../../series/papers/part-9-probabilistic-creep/numerics/src/part9/data"
BOLTZMANN = 1.380649e-23
# Frost and Ashby, Deformation-Mechanism Maps, Table 8.1: Burgers vector, D0 and Q of self-diffusion
STEELS = {"austenite": (2.58e-10, 3.7e-5, 280), "ferrite": (2.48e-10, 2.0e-4, 251)}
ALLOY = 302.5  # self-diffusion in CrMnFeCoNi, the middle of 288 to 317 kJ/mol
DIFFUSION = STEELS["austenite"][2]


def natural(stress, kelvin, steel="austenite"):
    """D mu b/(k T) (stress/mu)^3 in 1/s: the size of the rate if nothing but the modulus and
    self-diffusion matters."""
    burgers, d0, heat = STEELS[steel]
    mu = modulus(kelvin, steel)
    diffusion = d0 * np.exp(-heat / GAS / kelvin)
    return diffusion * mu * 1e6 * burgers / (BOLTZMANN * kelvin) * (stress / mu) ** 3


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
PER_SECOND = {"35", "39", "48"}  # see record.md: their rates can only be in 1/s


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
            groups[tuple(row[k] for k in SAME)].append(
                [*values, number(row["Creep Rupture Life (h)"])]
            )
    # the data set has some tests twice, with other notes: they stay in the largest group only. Tests
    # with different times to rupture are different tests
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
            for *test, _ in tests:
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


# --- P1: the slope of the exponent, and the exponent in intervals of stress ------------------------


def signs() -> dict:
    """P1 in the database: a parabola in each group at one temperature. c = dn/d ln(stress)."""
    up = total = 0
    sizes, named = [], []
    for key, group in database().items():
        for tests in group.values():
            x, y = tests.T
            if len(set(x)) < 4 or np.ptp(x) < math.log(1.5):
                continue
            x = x - (x.max() + x.min()) / 2
            c, v, _ = fit([np.ones_like(x), x, x**2], y)
            up, total = up + (c[2] > 0), total + 1
            if key[3]:
                named.append(c[2] > 0)
            n, slope = c[1], 2 * c[2]
            if n > 4 and len(x) > 3:
                g = np.array([-slope / (n - 2), 2]) / (n - 2)
                sizes.append((slope / (n - 2), g @ v[1:, 1:] @ g))
    value, square = np.array(sizes).T
    weight = 1 / square
    mean = (weight * value).sum() / weight.sum()
    return {
        "up": up,
        "groups": total,
        "p": binomtest(up, total, alternative="greater").pvalue,
        "size": mean,
        "error": weight.sum() ** -0.5,
        "chi2": (weight * (value - mean) ** 2).sum() / (len(value) - 1),
        "sizes": len(value),
        "named": (sum(named), len(named)),
    }


def tests_304() -> dict:
    """Type 304 at 593 °C: (cast, condition) -> ln stress and ln rate (%/h) of every test."""
    found: dict[tuple, list] = defaultdict(list)
    for file in ("bars.csv", "long.csv"):
        for row in read(CASTS / file):
            if row["rate"] and float(row.get("temperature") or 593) == 593:
                key = row["cast"], row["condition"]
                found[key].append((math.log(float(row["stress"])), math.log(float(row["rate"]))))
    return {k: np.array(v) for k, v in found.items()}


def low_points() -> dict:
    """Casts of Type 304 as received with tests at three stresses or more: stress and mean ln rate."""
    found = {}
    for (cast, condition), tests in tests_304().items():
        points = [(s, tests[tests[:, 0] == s, 1].mean()) for s in sorted(set(tests[:, 0]))]
        if condition == "received" and len(points) >= 3:
            found[cast] = [(math.exp(s), r) for s, r in points]
    return dict(sorted(found.items()))


def low_table() -> str:
    lines = ["| Cast | n between neighbouring stresses |", "|---|---|"]
    for cast, points in low_points().items():
        slopes = "; ".join(
            f"{(rb - ra) / math.log(b / a):.1f} ({a:.0f} to {b:.0f} MPa)"
            for (a, ra), (b, rb) in pairwise(points)
        )
        lines.append(f"| {cast} | {slopes.replace('-', '−')} |")
    return "\n".join(lines)


def intervals(received=False, casts=None) -> list[tuple]:
    """One exponent for all casts in each interval of stress, and a level for each cast and condition.
    `received`: the last interval also as received only. `casts`: only these casts."""
    found = []
    everyone = tests_304()
    for low, high in ((69, 117), (83, 207), (207, 241)):
        columns, x, y = [], [], []
        for (cast, condition), tests in everyone.items():
            if casts and cast not in casts:
                continue
            part = tests[(tests[:, 0] > math.log(low - 1)) & (tests[:, 0] < math.log(high + 1))]
            if condition != "received" and (high < 241 or received):
                continue
            if high == 207:  # the highest slow stress of the cast, and 207 MPa
                slow = part[part[:, 0] < math.log(200), 0]
                part = part[(part[:, 0] > math.log(200)) | (part[:, 0] == max(slow, default=0))]
            if high != 117 and len(set(part[:, 0])) < 2:
                continue
            if len(part):
                columns.append((len(x), len(part)))
                x += list(part[:, 0])
                y += list(part[:, 1])
        levels = [np.array([a <= i < a + k for i in range(len(x))], float) for a, k in columns]
        c, v, _ = fit([*levels, np.array(x)], np.array(y))
        found.append((low, high, len(columns), len(x), c[-1], v[-1, -1] ** 0.5))
    return found


def intervals_table() -> str:
    lines = ["| Stress, MPa | Casts and conditions | Tests | n |", "|---|---|---|---|"]
    texts = "69 to 117", "highest slow stress (83 to 117) to 207", "207 to 241"
    rows = intervals()
    for (*_, groups, tests, n, dn), text in zip(rows, texts, strict=True):
        lines.append(f"| {text} | {groups} | {tests} | {n:.1f} ± {dn:.1f} |")
    first, last = rows[0], rows[2]
    others = [
        ("", last),
        (", as received only", intervals(True)[2]),
        (", as received, the same four casts only", intervals(True, set(low_points()))[2]),
    ]
    for text, (*_, groups, tests, n, dn) in others[1:]:
        lines.append(f"| 207 to 241{text} | {groups} | {tests} | {n:.1f} ± {dn:.1f} |")
    for text, (*_, k2, m2, n2, e2) in others:
        *_, k1, m1, n1, e1 = first
        error = math.hypot(e1, e2)
        degrees = error**4 / (e1**4 / (m1 - k1 - 1) + e2**4 / (m2 - k2 - 1))  # Welch
        p = 2 * student.sf(abs(n2 - n1) / error, degrees)
        chance = f"p = {p:.2f}" if p >= 0.01 else "p < 0.01"
        lines.append(
            f"| 207 to 241{text}, minus 69 to 117 | | | {n2 - n1:.1f} ± {error:.1f} ({chance}) |"
        )
    return "\n".join(lines)


# --- P3, P6 and P7: neighbouring temperatures ------------------------------------------------------


def pairs(steel="SS316H", every=False) -> tuple[list[dict], int]:
    """One named heat: n and Q in the middle of the stresses that two temperatures share.
    Nothing is extrapolated. The second value is the number of pairs that are not known well enough.
    `every` keeps these pairs."""
    found, vague = [], 0
    for key, group in database().items():
        lines = {}
        if key[2] != steel or not key[3]:
            continue
        for t, tests in group.items():
            x, y = tests.T
            if len(set(x)) >= 3 and np.ptp(x) >= math.log(1.25):
                lines[t] = (*fit([np.ones_like(x), x - x.mean()], y)[:2], x)
        for a, b in pairwise(lines):
            (ca, va, xa), (cb, vb, xb) = lines[a], lines[b]
            low, high = max(xa.min(), xb.min()), min(xa.max(), xb.max())
            if b - a < 20 or low > high:
                continue
            x, scale = (low + high) / 2, GAS / (1 / a - 1 / b)
            up, down = np.array([1, x - xb.mean()]), np.array([1, x - xa.mean()])
            q = scale * (up @ cb - down @ ca)
            dq = scale * math.sqrt(up @ vb @ up + down @ va @ down)
            n, dn = (ca[1] + cb[1]) / 2, math.sqrt(va[1, 1] + vb[1, 1]) / 2
            both = scale * (up @ vb[:, 1] - down @ va[:, 1]) / 2  # covariance of q and n
            if dn >= 1 or dq >= 80:
                vague += 1
                if not every:
                    continue
            t = 2 / (1 / a + 1 / b)
            level = (up @ cb + down @ ca) / 2 - math.log(natural(math.exp(x), t))
            ends = math.exp(low), math.exp(high)
            found.append(
                dict(
                    key=key,
                    a=a,
                    b=b,
                    t=t,
                    s=math.exp(x),
                    ends=ends,
                    n=n,
                    dn=dn,
                    q=q,
                    dq=dq,
                    both=both,
                    lower=(down, va),
                    upper=(up, vb),
                )
                | dict(phi=level, theta=(q - DIFFUSION) / (n - 3), modulus=theta_modulus(t))
            )
    return found, vague


def spread_of(row: dict, slope: float) -> float:
    """Standard error of Q - slope n. The errors of Q and n are correlated."""
    return math.sqrt(row["dq"] ** 2 + (slope * row["dn"]) ** 2 - 2 * slope * row["both"])


def prefactor(row: dict) -> tuple[float, float]:
    """Theorem 5: the decimal logarithm of A, and its standard error from those of n and Q."""
    t, theta = row["t"], row["modulus"]
    base = DIFFUSION - GAS * t + 2 * theta  # D/(T mu^2) at a fixed stress
    down = (GAS * t + theta) * math.log(10)
    height = (row["q"] - base - theta * (row["n"] - 3)) / down
    return height + row["phi"] / math.log(10), spread_of(row, theta) / down


def pairs_table() -> str:
    lines = [
        "| Heat | T, °C | Common stress range, MPa | n | Q, kJ/mol | θ, kJ/mol | θ_μ, kJ/mol | Q_D required if θ = θ_μ, kJ/mol |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for r in pairs()[0] + pairs("A709")[0]:
        error = spread_of(r, r["theta"]) / (r["n"] - 3)
        need = r["q"] - r["modulus"] * (r["n"] - 3)
        lines.append(
            f"| {name(r['key'])} | {r['a'] - KELVIN:.0f} and {r['b'] - KELVIN:.0f}"
            f" | {r['ends'][0]:.0f} to {r['ends'][1]:.0f} | {r['n']:.1f} ± {r['dn']:.1f} | {r['q']:.0f} ± {r['dq']:.0f}"
            f" | {r['theta']:.0f} ± {error:.0f} | {r['modulus']:.1f} | {need:.0f} ± {spread_of(r, r['modulus']):.0f} |"
        )
    return "\n".join(lines)


def required() -> tuple[float, float, float]:
    """One activation energy for all pairs if every strength follows the modulus: value, error, p."""
    found = pairs()[0]
    need = np.array([r["q"] - r["modulus"] * (r["n"] - 3) for r in found])
    weight = np.array([spread_of(r, r["modulus"]) for r in found]) ** -2
    mean = float(weight @ need / weight.sum())
    square = float(weight @ (need - mean) ** 2)
    return mean, float(weight.sum()) ** -0.5, float(chi2.sf(square, len(found) - 1))


def required_shared(every: bool) -> tuple[float, float, float]:
    """As `required`, with the covariance of two pairs that share the tests at one temperature, and
    with or without the pairs that `pairs` leaves out because of their errors."""
    found = pairs(every=every)[0]
    need = np.array([r["q"] - r["modulus"] * (r["n"] - 3) for r in found])
    parts = []  # need = one vector times the line at the lower temperature + one at the higher
    for r in found:
        scale, half = GAS / (1 / r["a"] - 1 / r["b"]), np.array([0, r["modulus"] / 2])
        parts.append((-scale * r["lower"][0] - half, scale * r["upper"][0] - half))
    size = len(found)
    table = np.zeros((size, size))
    for i, r in enumerate(found):
        low, high = parts[i]
        table[i, i] = low @ r["lower"][1] @ low + high @ r["upper"][1] @ high
        for j, other in enumerate(found):
            if r["key"] == other["key"] and r["b"] == other["a"]:
                table[i, j] = table[j, i] = high @ r["upper"][1] @ parts[j][0]
    weight = np.linalg.inv(table)
    mean = float(np.sum(weight @ need) / weight.sum())
    square = float((need - mean) @ weight @ (need - mean))
    return mean, float(weight.sum()) ** -0.5, float(chi2.sf(square, size - 1))


def prefactors_apart(heat: str) -> tuple[float, float, float]:
    """P7: the difference of log A between the two pairs of a heat, its error, and their ratio."""
    (a, da), (b, db) = (prefactor(r) for r in pairs()[0] if r["key"][3] == heat)
    return a - b, math.hypot(da, db), (a - b) / math.hypot(da, db)


def activated() -> str:
    """A thermally activated obstacle whose strength follows the modulus, at one stress and temperature."""
    stress, kelvin, height, strength = 300, 621 + KELVIN, 155, 850

    def rate(x: float, t: float) -> float:
        s = strength * modulus(t) / modulus(kelvin)
        gibbs = height * (s / strength) * (1 - math.exp(x) / s)
        return 3 * x - DIFFUSION / (GAS * t) - gibbs / (GAS * t)

    x, h = math.log(stress), 1e-4
    n = (rate(x + h, kelvin) - rate(x - h, kelvin)) / (2 * h)
    q = GAS * kelvin**2 * (rate(x, kelvin + h) - rate(x, kelvin - h)) / (2 * h)
    return (
        f"Example: ΔG = {height} kJ/mol · (ŝ/ŝ₀)(1 − σ/ŝ), with ŝ proportional to the modulus and ŝ = ŝ₀ = {strength} MPa at {kelvin - KELVIN:.0f} °C, "
        f"gives n = {n:.1f}, Q = {q:.0f} kJ/mol and (Q − 280)/(n − 3) = {(q - DIFFUSION) / (n - 3):.0f} kJ/mol at {stress} MPa, although θ of this strength is only {theta_modulus(kelvin):.1f} kJ/mol."
    )


def choices() -> str:
    """The third class of mechanism, and theta for other values of k and Q_D."""
    mean, error, p = required()
    shared, wider = (required_shared(every) for every in (False, True))
    theta = [
        (r["q"] - diffusion) / (r["n"] - k)
        for r in pairs()[0]
        for diffusion in (250, 280, 320)
        for k in (2, 3, 4.5)
    ]
    return (
        f"With θ = θ_μ, one activation energy of {mean:.0f} ± {error:.0f} kJ/mol is compatible with the {len(pairs()[0])} pairs of Type 316H (χ² test, p = {p:.2f}). "
        f"Two pairs of one heat share the tests at one temperature. With their covariance the value is {shared[0]:.0f} ± {shared[1]:.0f} kJ/mol (p = {shared[2]:.2f}), and with the {pairs()[1]} excluded pairs in addition {wider[0]:.0f} ± {wider[1]:.0f} kJ/mol (p = {wider[2]:.2f}). "
        f"For k between 2 and 4.5 and Q_D between 250 and 320 kJ/mol, θ lies between {min(theta):.0f} and {max(theta):.0f} kJ/mol."
    )


def tensile() -> list[float]:
    """P3: theta from creep over theta of the tensile strength of Type 316 between the same temperatures."""
    strength = {float(r["temperature"]): float(r["strength"]) for r in read(DATA / "tensile.csv")}
    factors = []
    for r in pairs()[0]:
        a, b = (round(r[k] - KELVIN) for k in ("a", "b"))
        fall = GAS * math.log(strength[a] / strength[b]) / (1 / r["a"] - 1 / r["b"])
        factors.append(r["theta"] / fall)
    return factors


# --- Theorem 12 -----------------------------------------------------------------------------------


SLOWER = (100, 1000, 10000)  # the factor S of Theorem 12


def two_strengths() -> Table:
    """Theorem 12 with k = 3 and β = 7: n at some stresses."""
    rows = []
    for ratio in (0.1, 0.2, 0.3, 0.4, 0.5, 0.7, 1.0):
        powers = [ratio**7 * (1 - 1 / slow) for slow in SLOWER]
        rows.append(
            [ratio, *(3 + 7 * p / (p + 1 / s) for p, s in zip(powers, SLOWER, strict=True))]
        )
    return Table(
        "Stress exponent n for a distribution of strengths up to s_m (Theorem 12 with k = 3 and β = 7): the volume "
        "fraction (σ/s_m)^7 creeps at the rate σ^3, the remainder slower by a factor S",
        {
            "σ/s_m": "none",
            **{f"n for S = {s}": "none" for s in SLOWER},
        },
        rows,
    )


def spread_means() -> str:
    """The mean of n from 0.29 s_m to s_m."""
    means = [3 + math.log(1 / (3.5**-7 * (1 - 1 / s) + 1 / s)) / math.log(3.5) for s in SLOWER]
    words = ", ".join(f"{n:.1f} for S = {s}" for n, s in zip(means, SLOWER, strict=True))
    return f"Mean of n from s_m/3.5 to s_m: {words}."


# --- four descriptions of all tests of one heat or product ----------------------------------------


def grade91(single=False) -> dict[str, tuple]:
    """Grade 91, read from Fig. 15 of the source: product -> temperature in K, stress in MPa, ln rate.
    `single`: with the only test of the pipe at 700 °C and of the tubes at 725 °C."""
    found = {}
    rows = read(DATA / "grade91.csv")
    for product in ("pipe", "tube", "plate"):
        table = [
            [float(r[k]) for k in ("celsius", "stress", "rate")]
            for r in rows
            if r["product"] == product and (single or float(r["celsius"]) < 700)
        ]
        t, s, rate = np.array(table).T
        found[product] = t + KELVIN, s, np.log(rate)
    return found


def score(rest: float, size: int, constants: int) -> float:
    """AICc of a least-squares description with the sum of squares `rest`."""
    k = constants + 1
    return size * math.log(rest / size) + 2 * k + 2 * k * (k + 1) / (size - k - 1)


def squares(y, columns) -> float:
    table = np.array(columns).T
    return float(np.sum((y - table @ np.linalg.lstsq(table, y, rcond=None)[0]) ** 2))


def bypass(y, x, inverse, u, factor, degree: int) -> float:
    """Least squares for ln R = c - Q₀/(Rg T) + k x + factor Φ(u), k ≥ 0, where Φ is a polynomial that does
    not decrease in the range of u: its derivative is a sum of polynomials that are not negative there.
    The modulus is linear in T, so that the constant term of Φ is not independent of c and Q₀."""
    a, b = u.min(), u.max()
    if degree == 2:
        rises = [b * u - u**2 / 2, u**2 / 2 - a * u]
    else:
        rises = [(u - r) ** 3 / 3 for r in np.linspace(a, b, 41)]
        rises.append(-(u**3) / 3 + (a + b) * u**2 / 2 - a * b * u)
    one = np.ones(len(y))
    columns = [one, -one, inverse, -inverse, x, factor, -factor, *(factor * v for v in rises)]
    table = np.array(columns).T
    size = np.linalg.norm(table, axis=0)
    return float(nnls(table / size, y, maxiter=10000)[1] ** 2)


def describe(t, s, y, steel: str, degrees=(2, 3)) -> dict:
    """Four descriptions, all with a free activation energy. AICc relative to the best, and theta of a
    single strength with its 95 % range. Curves are polynomials of degree 2 or 3, the better one."""
    middle, size = t.mean(), len(y)
    x = np.log(s) - np.log(s).mean()
    inverse = 1 / t - 1 / middle
    m = np.log(modulus(t, steel) / modulus(middle, steel))

    def curve(u, degree):
        return [u**k for k in range(degree + 1)]

    one, factor = np.ones(size), np.exp(m) * middle / t
    grid = np.arange(-100, 200.25, 0.25)
    found, best = [score(squares(y, [one, x, inverse]), size, 3)], None
    fixed, barrier = [], []
    for p in degrees:
        fixed.append(score(squares(y, [inverse, *curve(x - m, p)]), size, p + 2))
        barrier.append(score(bypass(y, x, inverse, x - m, factor, p), size, p + 3))
        rest = np.array([squares(y, [inverse, *curve(x - g / GAS * inverse, p)]) for g in grid])
        free = size - p - 3
        value = score(rest.min(), size, p + 3)
        if best is None or value < best[0]:
            inside = grid[rest < rest.min() * (1 + fisher.ppf(0.95, 1, free) / free)]
            best = value, grid[rest.argmin()], inside[0], inside[-1], p
    found += [min(fixed), best[0], min(barrier)]
    known = best[2] > grid[0] and best[3] < grid[-1]
    return {
        "scores": [v - min(found) for v in found],
        "theta": best[1],
        "range": best[2:4] if known else None,
        "degree": best[4],
        "single": best[0],
        "modulus": theta_modulus(middle, steel),
    }


def own_energy(t, s, y, degree: int, k=3) -> tuple[float, float, float]:
    """Q_D = Q₀ + k θ of one strength, with its 95 % range, for a prescribed exponent k."""
    x, inverse = np.log(s) - np.log(s).mean(), 1 / t - 1 / t.mean()
    energies, thetas = np.arange(150, 701, 5.0), np.arange(-10, 90, 1.0)
    rest = np.array(
        [
            min(
                squares(
                    y + (q - k * g) / GAS * inverse,
                    [(x - g / GAS * inverse) ** p for p in range(degree + 1)],
                )
                for g in thetas
            )
            for q in energies
        ]
    )
    free = len(y) - degree - 3
    inside = energies[rest < rest.min() * (1 + fisher.ppf(0.95, 1, free) / free)]
    return energies[rest.argmin()], inside[0], inside[-1]


def softened(t, s, y) -> tuple[float, float, float, float]:
    """One strength proportional to the modulus that decreases with the duration of the test:
    ln R = c - Q'/(Rg T) + n₀ u + b ln(1 + K exp(-Qc/(Rg T))/R) with u = ln(stress/modulus). AICc, n₀, Qc,
    and Q₀ = Q' + n₀ θ_μ, the activation energy at a constant stress and microstructure."""
    u = np.log(s) - np.log(modulus(t, "ferrite"))
    u, inverse = u - u.mean(), (1 / t - 1 / t.mean()) / GAS * 100

    def rate(c):
        start = c[0] - c[1] * inverse + c[2] * u
        held, z = c[4] - c[5] * inverse, y.copy()
        for _ in range(40):  # Newton
            e = np.exp(np.clip(held - z, -50, 50))
            z = z - (z - start - c[3] * np.log1p(e)) / (1 + c[3] * e / (1 + e))
        return z

    limits = [-60, 0, 1, 0, -40, 0], [30, 20, 60, 40, 20, 15]
    best = min(
        (
            least_squares(
                lambda c: rate(c) - y, [-9.5, q, 14, 2, k, e], bounds=limits, max_nfev=200
            )
            for q in (5, 7.5)
            for k in (-11, -8)
            for e in (2, 4)
        ),
        key=lambda r: r.cost,
    )
    q0 = 100 * best.x[1] + best.x[2] * theta_modulus(t.mean(), "ferrite")
    return score(2 * best.cost, len(y), 6), best.x[2], q0, 100 * best.x[5]


def steels() -> list[tuple]:
    """Name, temperatures, tests and descriptions: Grade 91, then the austenitic heats."""
    found = []
    for product, (t, s, y) in grade91().items():
        found.append((f"Grade 91, {product}", t, s, y, "ferrite"))
    for key, group in database().items():
        group = {t: v for t, v in group.items() if 773 < t < 1124}
        few = len(group) < 2 or sum(map(len, group.values())) < 13
        if not key[3] or few or np.std(list(group)) < 20:
            continue
        parts = [group]
        if key[3] == "HEDL2990":
            parts += [
                {t: v for t, v in group.items() if t != end} for end in (min(group), max(group))
            ]
        for part in parts:
            x, y = np.concatenate(list(part.values())).T
            t = np.concatenate([np.full(len(v), k) for k, v in part.items()])
            found.append((name(key), t, np.exp(x), y, "austenite"))
    return [(label, t, len(y), describe(t, s, y, steel)) for label, t, s, y, steel in found]


DESCRIBED = {
    "strength temperature dependence θ in (iii)": "kJ/mol",
    "lowest θ, 95 %": "kJ/mol",
    "highest θ, 95 %": "kJ/mol",
}


def descriptions() -> Table:
    """AICc of four descriptions above the lowest one. θ has no range if it is not limited."""
    rows = [
        [
            label,
            round(t.min() - KELVIN, 6),
            round(t.max() - KELVIN, 6),
            count,
            *r["scores"],
            r["theta"],
            *(r["range"] or (None, None)),
            r["modulus"],
        ]
        for label, t, count, r in steels()
    ]
    return Table(
        "Minimum creep rates of one heat or product against descriptions (i) to (iv): AICc above the lowest one",
        {
            "heat or product": "",
            "lowest temperature": "°C",
            "highest temperature": "°C",
            "tests": "none",
            **{f"AICc of ({k})": "none" for k in ("i", "ii", "iii", "iv")},
            **DESCRIBED,
            "θ of the shear modulus": "kJ/mol",
        },
        rows,
    )


def subsets() -> Table:
    """Grade 91: theta if the tests at one temperature are left out, and with the single test at a higher one."""
    rows = []
    for product, (t, s, y) in grade91(single=True).items():
        celsius = np.round(t - KELVIN).astype(int)
        usual = celsius < 700
        sets = {f"without {c} °C": usual & (celsius != c) for c in sorted(set(celsius[usual]))}
        if len(sets) < 3:
            continue
        if not usual.all():
            sets[f"with the single test at {celsius.max()} °C"] = np.full(len(y), True)
        for text, k in sets.items():
            r = describe(t[k], s[k], y[k], "ferrite")
            apart = r["scores"][1] - r["scores"][2]
            rows.append([product, text, k.sum(), apart, r["theta"], *r["range"]])
    return Table(
        "Grade 91 with the tests at one temperature left out, or with a single further test",
        {
            "product": "",
            "set": "",
            "tests": "none",
            "AICc of (ii) minus (iii)": "none",
            **DESCRIBED,
        },
        rows,
    )


def activation_energies() -> Table:
    """Grade 91: what one strength and a softening strength require."""
    rows = []
    for product, (t, s, y) in grade91().items():
        r = describe(t, s, y, "ferrite")
        value, n, q0, qc = softened(t, s, y)
        rows.append(
            [
                product,
                *own_energy(t, s, y, r["degree"]),
                value - r["single"],
                *(n, q0, qc, (q0 - qc) / n, q0 - r["modulus"] * (n - 3)),
            ]
        )
    return Table(
        "Grade 91: activation energies that one strength (iii) and a strength that decreases with the duration of "
        "the test (v) require",
        {
            "product": "",
            "Q_D of (iii) for k = 3": "kJ/mol",
            "lowest Q_D of (iii), 95 %": "kJ/mol",
            "highest Q_D of (iii), 95 %": "kJ/mol",
            "AICc of (v) minus (iii)": "none",
            "n₀ in (v)": "none",
            "Q₀ in (v)": "kJ/mol",
            "Q_c in (v)": "kJ/mol",
            "(Q₀ − Q_c)/n₀": "kJ/mol",
            "Q_D of (v) for k = 3": "kJ/mol",
        },
        rows,
    )


def heats() -> str:
    """How much stronger the heats at 575 °C would have to be than those at 625 °C to give the theta found."""
    inverse = (1 / (575 + KELVIN) - 1 / (625 + KELVIN)) / GAS
    need = [
        math.expm1((r["range"][0] - r["modulus"]) * inverse) * 100
        for r in (describe(*grade91()[k], "ferrite") for k in ("tube", "plate"))
    ]
    return (
        f"If the heats tested at 575 °C were stronger than those tested at 625 °C by 10 %, θ would be overestimated by {math.log(1.1) / inverse:.0f} kJ/mol. "
        f"For the lower limits of θ in Table 1 to result from θ_μ, the difference would have to be {need[0]:.0f} % for the tubes and {need[1]:.0f} % for the plates."
    )


def fitted(product: str, regime: str, stress: float, kelvin: float) -> tuple[float, float, float]:
    """log10 of the rate in %/h, n and Q from the fit of the source for Grade 91."""
    row = next(
        r
        for r in read(DATA / "nims.csv")
        if (r["product"], r["regime"], r["quantity"]) == (product, regime, "rate")
    )
    d, x = [float(row[k]) for k in ("c0", "c1", "c2", "c3")], math.log10(stress)
    p = sum(v * x**i for i, v in enumerate(d))
    slope = sum(i * v * x ** (i - 1) for i, v in enumerate(d) if i)
    return p / kelvin - float(row["C"]), slope / kelvin, -GAS * math.log(10) * p


def reading() -> str:
    """The points read from the figure against the fits of the source, below 120 and from 140 MPa on."""
    parts = []
    for product, (t, s, y) in grade91().items():
        for regime, k in (("low", s < 90), ("high", s >= 140)):
            rest = [
                v / math.log(10) - fitted(product, regime, a, b)[0]
                for v, a, b in zip(y[k], s[k], t[k], strict=True)
            ]
            parts.append(
                f"{product}, {regime}: mean {np.mean(rest):+.2f}, SD {np.std(rest):.2f} ({k.sum()} tests)"
            )
    return "; ".join(parts)


# --- P4, P5 and P6: two ranges of stress in the literature -----------------------------------------


def ranges() -> list[dict]:
    found = []
    for row in read(DATA / "literature.csv"):
        if row["counts"] != "yes":
            continue
        low, high = float(row["low_C"]) + KELVIN, float(row["high_C"]) + KELVIN
        if row["material"].endswith("NIMS"):
            product = row["material"].split()[2].strip(",")
            _, n1, q1 = fitted(product, "low", 70, low)
            _, n2, q2 = fitted(product, "high", 160, low)
        else:
            n1, q1, n2, q2 = (float(row[k]) for k in ("n_low", "Q_low", "n_high", "Q_high"))
        matrix = row["matrix"]
        diffusion = STEELS[matrix][2] if matrix in STEELS else ALLOY
        line = diffusion + (q2 - diffusion) / (n2 - 3) * (n1 - 3)
        fall = theta_modulus((low + high) / 2, matrix) if matrix in STEELS else math.nan
        found.append(
            row
            | dict(n1=n1, q1=q1, n2=n2, q2=q2, theta=(q2 - q1) / (n2 - n1), modulus=fall)
            | dict(line=line - q1, same=q2 - q1, diffusion=diffusion - q1)
        )
    return found


def ranges_table() -> tuple[str, dict]:
    lines = [
        "| Material | T, °C | n and Q, lower range | n and Q, upper range | (Q₂ − Q₁)/(n₂ − n₁) | θ_μ | Error of P5 |",
        "|---|---|---|---|---|---|---|",
    ]
    rows = ranges()
    for r in rows:
        fall = "-" if math.isnan(r["modulus"]) else f"{r['modulus']:.0f}"
        span = r["low_C"] if r["low_C"] == r["high_C"] else f"{r['low_C']} to {r['high_C']}"
        lines.append(
            f"| {r['material']} | {span} | {r['n1']:.3g}, {r['q1']:.0f} | {r['n2']:.3g}, {r['q2']:.0f} | {r['theta']:.0f} | {fall} | {r['line']:+.0f} |"
        )
    order = sum(r["q2"] > r["q1"] for r in rows)
    sources = len({r["source"] for r in rows})
    inside = [r for r in rows if r["n1"] >= 3]
    return "\n".join(lines), {
        "order": order,
        "materials": len(rows),
        "p": binomtest(order, len(rows), alternative="greater").pvalue,
        "sources": sources,
        "p sources": 0.5**sources,
        **{k: float(np.median([abs(r[k]) for r in rows])) for k in ("line", "same", "diffusion")},
        "inside": float(np.median([abs(r["line"]) for r in inside])),
        "inside materials": len(inside),
    }


def verdict(literature: dict, factors: list) -> str:
    """What came out of each rule of plan.md."""
    up = signs()
    products = {k: describe(*v, "ferrite", (3,)) for k, v in grade91().items() if k != "pipe"}
    found, vague = pairs()
    over = [r["theta"] / r["modulus"] for r in found]
    (_, _, one), (_, _, two) = prefactors_apart("HEDL2990"), prefactors_apart("C")
    print("pairs", len(found), "not known well enough", vague)
    print("reading of the figure:", reading())
    print("literature", literature)
    print("signs", up)
    rows = [
        (
            "P1",
            "Sign of dn/d ln σ within groups of tests at one temperature",
            f"Positive in {up['up']} of {up['groups']} groups (p = {up['p']:.2f}). In named heats only: {up['named'][0]} of {up['named'][1]}. Weighted mean of (dn/d ln σ)/(n − 2): {up['size']:.2f} ± {up['error']:.2f}, χ² per degree of freedom {up['chi2']:.1f}",
            "undecided",
        ),
        (
            "P2",
            "Rate at 69 to 117 MPa from tests at 207 and 241 MPa",
            "All three laws failed the criterion",
            "withdrawn: extrapolation in stress",
        ),
        ("P3a", "Q at n = 3 equal to that of self-diffusion", "-", "withdrawn: extrapolation in n"),
        (
            "P3b",
            "θ from creep and θ of the tensile strength agree within a factor of 2",
            f"Ratios {', '.join(f'{f:.1f}' for f in factors)}",
            "fails",
        ),
        (
            "P4",
            "The stress range with the higher n has the higher Q",
            f"{literature['order']} of {literature['materials']} materials (p = {literature['p']:.3f}); {literature['sources']} of {literature['sources']} sources (p = {literature['p sources']:.2f})",
            "passes; not significant if each source is counted once",
        ),
        (
            "P5",
            "Theorem 3 predicts Q of the lower range. Median error below 60 kJ/mol",
            f"{literature['line']:.0f} kJ/mol; {literature['inside']:.0f} for the {literature['inside materials']} materials with n ≥ 3 in both ranges",
            "fails",
        ),
        (
            "P6",
            "θ exceeds 3 θ_μ in Type 316H",
            f"{min(over):.1f} to {max(over):.1f} θ_μ. This result had been seen before the rule was written",
            "satisfied, not an independent test",
        ),
        (
            "P7",
            "Thermally activated obstacle: A independent of temperature within 3 standard errors",
            f"The two values of each heat differ by {one:.1f} (HEDL2990) and {two:.1f} (heat C) standard errors",
            "not excluded; low power, because of the large standard errors",
        ),
        (
            "P8",
            "Rate at the tensile strength equal to that of γ-iron",
            "The rule failed",
            "withdrawn: extrapolation in stress and temperature",
        ),
        (
            "P9",
            "Lower limit of the 95 % range of θ above θ_μ in Grade 91 tubes and plates, with a free activation energy",
            "; ".join(
                f"{k}s: {r['range'][0]:.0f} to {r['range'][1]:.0f} kJ/mol, θ_μ = {r['modulus']:.1f} kJ/mol"
                for k, r in products.items()
            ),
            "passes; not a blind test, because 43 and 39 kJ/mol had been obtained from the fits of the source",
        ),
    ]
    lines = ["| Rule | Criterion | Result | Verdict |", "|---|---|---|---|"]
    return "\n".join([*lines, *(f"| **{a}** | {b} | {c} | {d} |" for a, b, c, d in rows)])


def results() -> dict[str, Table]:
    """The tables that the textbook shows."""
    return {
        "descriptions": descriptions(),
        "subsets": subsets(),
        "activation-energies": activation_energies(),
        "two-strengths": two_strengths(),
    }


def tables() -> dict[str, str]:
    """The other tables and sentences of record.md."""
    table, literature = ranges_table()
    return {
        "low": low_table(),
        "intervals": intervals_table(),
        "pairs": pairs_table(),
        "activated": activated(),
        "choices": choices(),
        "spread": spread_means(),
        "heats": heats(),
        "ranges": table,
        "verdict": verdict(literature, tensile()),
    }


def main() -> None:
    if "--cut" in sys.argv:
        cut(Path(sys.argv[sys.argv.index("--cut") + 1]))
        return
    for name, text in tables().items():
        print(f"{name}\n{text}\n")
    keep(__file__, results(), "--write" in sys.argv)


if __name__ == "__main__":
    main()
