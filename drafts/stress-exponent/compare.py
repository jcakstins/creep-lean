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
from scipy.stats import t as student

HERE = Path(__file__).parent
DATA = HERE / "data"
CASTS = HERE / "../../series/papers/part-9-probabilistic-creep/numerics/src/part9/data"
GAS = 8.314462618e-3  # kJ/(mol K)
BOLTZMANN = 1.380649e-23
KELVIN = 273.15
# Frost and Ashby, Deformation-Mechanism Maps, Table 8.1: shear modulus at 300 K in MPa, its slope times
# 1810 K over itself (footnote * of the table), Burgers vector, D0 and Q of self-diffusion
STEELS = {
    "austenite": (8.1e4, -0.85, 2.58e-10, 3.7e-5, 280),
    "ferrite": (8.1e4, -1.09, 2.48e-10, 2.0e-4, 251),
}
ALLOY = 302.5  # self-diffusion in CrMnFeCoNi, the middle of 288 to 317 kJ/mol
DIFFUSION = STEELS["austenite"][4]


def modulus(kelvin, steel="austenite"):
    start, slope, *_ = STEELS[steel]
    return start * (1 + slope * (kelvin - 300) / 1810)


def theta_modulus(kelvin, steel="austenite"):
    """How fast the modulus falls, as a theta in kJ/mol."""
    start, slope, *_ = STEELS[steel]
    return -GAS * kelvin**2 * start * slope / 1810 / modulus(kelvin, steel)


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
PER_SECOND = {"35", "39", "48"}  # see README.md: their rates can only be in 1/s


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


# --- P1: the slope of the exponent, and the exponent in intervals of stress ------------------------


def signs() -> dict:
    """P1 in the database: a parabola in each group at one temperature. c = dn/d ln(stress)."""
    up = total = 0
    sizes = []
    for group in database().values():
        for tests in group.values():
            x, y = tests.T
            if len(set(x)) < 4 or np.ptp(x) < math.log(1.5):
                continue
            x = x - (x.max() + x.min()) / 2
            c, v, _ = fit([np.ones_like(x), x, x**2], y)
            up, total = up + (c[2] > 0), total + 1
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
    lines = [
        "| Cast | n between neighbouring stresses | Rise of rate/σ³ from the lowest to the highest stress | Mean n of the whole range |",
        "|---|---|---|---|",
    ]
    for cast, points in low_points().items():
        slopes = "; ".join(
            f"{(rb - ra) / math.log(b / a):.1f} ({a:.0f} to {b:.0f} MPa)"
            for (a, ra), (b, rb) in pairwise(points)
        )
        (a, ra), (b, rb) = points[0], points[-1]
        n = (rb - ra) / math.log(b / a)
        rise = math.exp((n - 3) * math.log(b / a))
        lines.append(
            f"| {cast} | {slopes} | {float(f'{rise:.2g}'):,.0f} | {n:.1f} ({a:.0f} to {b:.0f} MPa) |"
        )
    return "\n".join(lines)


def intervals() -> list[tuple]:
    """One exponent for all casts in each interval of stress, and a level for each cast and condition."""
    found = []
    everyone = tests_304()
    for low, high in ((69, 117), (110, 207), (207, 241)):
        columns, x, y = [], [], []
        for (_, condition), tests in everyone.items():
            part = tests[(tests[:, 0] > math.log(low - 1)) & (tests[:, 0] < math.log(high + 1))]
            if condition != "received" and high < 241:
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
    (*_, k1, m1, n1, e1), _, (*_, k2, m2, n2, e2) = rows
    error = math.hypot(e1, e2)
    degrees = error**4 / (e1**4 / (m1 - k1 - 1) + e2**4 / (m2 - k2 - 1))  # Welch
    p = 2 * student.sf(abs(n2 - n1) / error, degrees)
    lines.append(f"| last minus first interval | | | {n2 - n1:.1f} ± {error:.1f} (p = {p:.2f}) |")
    return "\n".join(lines)


# --- P3, P6 and P7: neighbouring temperatures ------------------------------------------------------


def pairs() -> tuple[list[dict], int]:
    """Type 316H, one named heat: n and Q in the middle of the stresses that two temperatures share.
    Nothing is extrapolated. The second value is the number of pairs that are not known well enough."""
    found, vague = [], 0
    for key, group in database().items():
        lines = {}
        if key[2] != "SS316H" or not key[3]:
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
            if dn >= 1 or dq >= 80:
                vague += 1
                continue
            t = 2 / (1 / a + 1 / b)
            level = (up @ cb + down @ ca) / 2 - math.log(natural(math.exp(x), t))
            ends = math.exp(low), math.exp(high)
            found.append(
                dict(key=key, a=a, b=b, t=t, s=math.exp(x), ends=ends, n=n, dn=dn, q=q, dq=dq)
                | dict(phi=level, theta=(q - DIFFUSION) / (n - 3), modulus=theta_modulus(t))
            )
    return found, vague


def prefactor(row: dict) -> tuple[float, float]:
    """Theorem 5: the decimal logarithm of A, and its standard error from those of n and Q."""
    t, theta = row["t"], row["modulus"]
    base = DIFFUSION - GAS * t + 2 * theta  # D/(T mu^2) at a fixed stress
    down = (GAS * t + theta) * math.log(10)
    height = (row["q"] - base - theta * (row["n"] - 3)) / down
    return height + row["phi"] / math.log(10), math.hypot(row["dq"], theta * row["dn"]) / down


def pairs_table() -> str:
    lines = [
        "| Heat | T, °C | Common stress range, MPa | n | Q, kJ/mol | θ, kJ/mol | θ_μ, kJ/mol | Q_D required if θ = θ_μ, kJ/mol | log₁₀ A |",
        "|---|---|---|---|---|---|---|---|---|",
    ]
    for r in pairs()[0]:
        error = math.hypot(r["dq"], r["theta"] * r["dn"]) / (r["n"] - 3)
        a, da = prefactor(r)
        need = r["q"] - r["modulus"] * (r["n"] - 3)
        lines.append(
            f"| {r['key'][3]}, ref. {r['key'][1]} | {r['a'] - KELVIN:.0f} and {r['b'] - KELVIN:.0f}"
            f" | {r['ends'][0]:.0f} to {r['ends'][1]:.0f} | {r['n']:.1f} ± {r['dn']:.1f} | {r['q']:.0f} ± {r['dq']:.0f}"
            f" | {r['theta']:.0f} ± {error:.0f} | {r['modulus']:.1f} | {need:.0f} ± {math.hypot(r['dq'], r['modulus'] * r['dn']):.0f} | {a:.1f} ± {da:.1f} |"
        )
    return "\n".join(lines)


def common() -> tuple[float, float, float]:
    """One theta for all pairs with Q_D = 280 kJ/mol and k = 3: value, error, chi squared per degree."""
    n, dn, q, dq = (np.array([r[k] for r in pairs()[0]]) for k in ("n", "dn", "q", "dq"))
    r = least_squares(lambda p: (q - DIFFUSION - p[0] * (n - 3)) / np.hypot(dq, p[0] * dn), [30.0])
    return r.x[0], float((r.jac.T @ r.jac)[0, 0]) ** -0.5, float(r.fun @ r.fun) / (len(n) - 1)


def prefactors_apart(heat: str) -> tuple[float, float, float]:
    """P7: the difference of log A between the two pairs of a heat, its error, and their ratio."""
    (a, da), (b, db) = (prefactor(r) for r in pairs()[0] if r["key"][3] == heat)
    return a - b, math.hypot(da, db), (a - b) / math.hypot(da, db)


def activated() -> str:
    """A thermally activated obstacle whose strength follows the modulus, at one stress and temperature."""
    stress, kelvin, height, strength = 365, 621 + KELVIN, 150, 1000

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
    """theta for other values of k and Q_D."""
    lines = ["| Q_D, kJ/mol | k = 2 | k = 3 | k = 4.5 |", "|---|---|---|---|"]
    for diffusion in (250, 280, 320):
        cells = []
        for k in (2, 3, 4.5):
            theta = [((r["q"] - diffusion) / (r["n"] - k), r["modulus"]) for r in pairs()[0]]
            over = [a / b for a, b in theta]
            cells.append(
                f"{min(theta)[0]:.0f} to {max(theta)[0]:.0f} ({min(over):.1f} to {max(over):.1f} θ_μ)"
            )
        lines.append(f"| {diffusion} | {' | '.join(cells)} |")
    return "\n".join(lines)


def tensile() -> tuple[str, list]:
    """P3: theta of the tensile strength of Type 316 between the same temperatures."""
    strength = {float(r["temperature"]): float(r["strength"]) for r in read(DATA / "tensile.csv")}
    lines = [
        "| Heat | T, °C | Tensile strength, MPa | θ of the tensile strength, kJ/mol | θ from creep, kJ/mol |",
        "|---|---|---|---|---|",
    ]
    factors = []
    for r in pairs()[0]:
        a, b = (round(r[k] - KELVIN) for k in ("a", "b"))
        fall = GAS * math.log(strength[a] / strength[b]) / (1 / r["a"] - 1 / r["b"])
        factors.append(r["theta"] / fall)
        lines.append(
            f"| {r['key'][3]} | {a} and {b} | {strength[a]:.0f} and {strength[b]:.0f} | {fall:.0f} | {r['theta']:.0f} |"
        )
    return "\n".join(lines), factors


# --- Theorem 11 -----------------------------------------------------------------------------------


def spread_table() -> str:
    """Theorem 11 with k = 3 and β = 7: n at some stresses, and its mean from 0.29 s_m to s_m."""
    ratios = (0.1, 0.2, 0.3, 0.4, 0.5, 0.7, 1.0)
    lines = [
        f"| | {' | '.join(f'σ = {r:g} s_m' for r in ratios)} | mean of n from s_m/3.5 to s_m |",
        "|---|" + "---|" * (len(ratios) + 1),
    ]
    for slow in (100, 1000, 10000):
        p = np.array(ratios) ** 7 * (1 - 1 / slow)
        n = 3 + 7 * p / (p + 1 / slow)
        low = 3.5**-7 * (1 - 1 / slow) + 1 / slow
        mean = 3 + math.log(1 / low) / math.log(3.5)
        lines.append(f"| S = {slow} | {' | '.join(f'{v:.1f}' for v in n)} | {mean:.1f} |")
    return "\n".join(lines)


# --- one curve for each steel ---------------------------------------------------------------------


def score(rest, constants: int) -> float:
    """AICc of a least-squares description."""
    size, k = len(rest), constants + 1
    return size * math.log(np.mean(rest**2)) + 2 * k + 2 * k * (k + 1) / (size - k - 1)


def descriptions(group: dict) -> tuple[list[float], float]:
    """AICc of four descriptions of all tests of one steel, and theta of the third."""
    x, y = np.concatenate(list(group.values())).T
    t = np.concatenate([np.full(len(v), k) for k, v in group.items()])
    z = y - np.log(natural(np.exp(x), t))

    def curve(theta):
        v = x - theta / GAS * (1 / t - 1 / 900) - 5
        return fit([np.ones_like(v), v, v**2], z)[2]

    one = np.ones(len(y))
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
    return found, own.x[0]


def curves() -> str:
    lines = [
        "| Heat | T, °C | Tests | n and Q constant | strength ∝ modulus | strength with its own θ | thermally activated, A constant |",
        "|---|---|---|---|---|---|---|",
    ]
    for key, group in database().items():
        group = {t: v for t, v in group.items() if 773 < t < 1123}
        few = len(group) < 2 or sum(map(len, group.values())) < 13
        if not key[3] or few or np.std(list(group)) < 20:
            continue
        parts = [group]
        if key[3] == "HEDL2990":
            parts += [
                {t: v for t, v in group.items() if t != end} for end in (min(group), max(group))
            ]
        for part in parts:
            values, theta = descriptions(part)
            cells = [f"{v - min(values):.0f}" for v in values]
            cells[2] += f" (θ = {theta:.0f})"
            degrees = f"{min(part) - KELVIN:.0f} to {max(part) - KELVIN:.0f}"
            count = sum(map(len, part.values()))
            lines.append(f"| {name(key)} | {degrees} | {count} | {' | '.join(cells)} |")
    return "\n".join(lines)


# --- P4, P5 and P6: two ranges of stress in the literature -----------------------------------------


def meeting(material: str, kelvin: float) -> tuple[float, float]:
    """The stress at which the two fits of one product of Grade 91 give the same rate, and theta there."""
    laws = {
        r["regime"]: [float(r[k]) for k in ("C", "d0", "d1", "d2", "d3")]
        for r in read(DATA / "nims.csv")
        if r["material"] == material
    }

    def law(regime: str, stress: float) -> tuple[float, float, float]:
        c, *d = laws[regime]
        x = math.log10(stress)
        p = sum(v * x**i for i, v in enumerate(d))
        slope = sum(i * v * x ** (i - 1) for i, v in enumerate(d) if i)
        return p / kelvin - c, slope / kelvin, -GAS * math.log(10) * p

    stress = brentq(lambda s: law("high", s)[0] - law("low", s)[0], 90, 160)
    (_, n2, q2), (_, n1, q1) = law("high", stress), law("low", stress)
    return stress, (q2 - q1) / (n2 - n1)


def ranges() -> list[dict]:
    found = []
    for row in read(DATA / "literature.csv"):
        if row["counts"] != "yes":
            continue
        low, high = float(row["low_C"]) + KELVIN, float(row["high_C"]) + KELVIN
        n1, q1, n2, q2 = (float(row[k]) for k in ("n_low", "Q_low", "n_high", "Q_high"))
        matrix = row["matrix"]
        diffusion = STEELS[matrix][4] if matrix in STEELS else ALLOY
        line = diffusion + (q2 - diffusion) / (n2 - 3) * (n1 - 3)
        kind, theta, note = row["boundary"], math.nan, "Q varies within the upper range"
        if kind == "laws":
            theta, note = (q2 - q1) / (n2 - n1), "two power laws of the source"
        elif kind == "fits":
            stress, theta = meeting(row["material"], low)
            note = f"two fits of the source, equal at {stress:.0f} MPa"
        elif kind == "measured":
            a, b = float(row["s_low_C"]), float(row["s_high_C"])
            theta = GAS * math.log(a / b) / (1 / low - 1 / high)
            note = f"measured transition, {a:.0f} MPa at {low - KELVIN:.0f} °C and {b:.0f} MPa at {high - KELVIN:.0f} °C"
        fall = theta_modulus((low + high) / 2, matrix) if matrix in STEELS else math.nan
        found.append(
            row
            | dict(n1=n1, q1=q1, n2=n2, q2=q2, theta=theta, modulus=fall, origin=note)
            | dict(line=line - q1, same=q2 - q1, diffusion=diffusion - q1)
        )
    return found


def ranges_table() -> tuple[str, dict]:
    lines = [
        "| Material | n and Q, lower range | n and Q, upper range | θ of the transition stress | θ_μ | Origin of θ | Error of P5 |",
        "|---|---|---|---|---|---|---|",
    ]
    rows = ranges()
    for r in rows:
        theta, fall = ("-" if math.isnan(r[k]) else f"{r[k]:.0f}" for k in ("theta", "modulus"))
        lines.append(
            f"| {r['material']} | {r['n1']:g}, {r['q1']:.0f} | {r['n2']:g}, {r['q2']:.0f} | {theta} | {fall} | {r['origin']} | {r['line']:+.0f} |"
        )
    order = sum(r["q2"] > r["q1"] for r in rows)
    sources = len({r["source"] for r in rows})
    inside = [r for r in rows if r["n1"] >= 3]
    over = [r["theta"] / r["modulus"] for r in rows if not math.isnan(r["theta"] / r["modulus"])]
    return "\n".join(lines), {
        "order": order,
        "materials": len(rows),
        "p": binomtest(order, len(rows), alternative="greater").pvalue,
        "sources": sources,
        "p sources": 0.5**sources,
        **{k: float(np.median([abs(r[k]) for r in rows])) for k in ("line", "same", "diffusion")},
        "inside": float(np.median([abs(r["line"]) for r in inside])),
        "inside materials": len(inside),
        "over": (min(over), max(over), len(over)),
    }


def verdict(literature: dict, factors: list) -> str:
    """What came out of each rule of plan.md."""
    up = signs()
    found, vague = pairs()
    over = [r["theta"] / r["modulus"] for r in found]
    theta, error, _ = common()
    (_, _, one), (_, _, two) = prefactors_apart("HEDL2990"), prefactors_apart("C")
    print("pairs", len(found), "not known well enough", vague, "common theta", theta, error)
    print("literature", literature)
    print("signs", up)
    rows = [
        (
            "P1",
            "Sign of dn/d ln σ within groups of tests at one temperature",
            f"Positive in {up['up']} of {up['groups']} groups (p = {up['p']:.2f}). Weighted mean of (dn/d ln σ)/(n − 2): {up['size']:.2f} ± {up['error']:.2f}, χ² per degree of freedom {up['chi2']:.1f}",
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
            "passes as written, not significant with one vote for each source",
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
            f"The two values differ by {one:.1f} (HEDL2990) and {two:.1f} (heat C) standard errors",
            "not excluded",
        ),
        (
            "P8",
            "Rate at the tensile strength equal to that of γ-iron",
            "The rule failed",
            "withdrawn: extrapolation in stress and temperature",
        ),
    ]
    lines = ["| Rule | Criterion | Result | Verdict |", "|---|---|---|---|"]
    return "\n".join([*lines, *(f"| **{a}** | {b} | {c} | {d} |" for a, b, c, d in rows)])


def main() -> None:
    if "--cut" in sys.argv:
        cut(Path(sys.argv[sys.argv.index("--cut") + 1]))
        return
    table, literature = ranges_table()
    strength, factors = tensile()
    found = {
        "low": low_table(),
        "intervals": intervals_table(),
        "pairs": pairs_table(),
        "activated": activated(),
        "choices": choices(),
        "tensile": strength,
        "spread": spread_table(),
        "curves": curves(),
        "ranges": table,
        "verdict": verdict(literature, factors),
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
