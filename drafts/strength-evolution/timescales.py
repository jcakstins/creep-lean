# ruff: noqa: E501
"""Temperature dependence of the minimum creep rate R and of the time to rupture t_r.

ln R and ln(R t_r) are described together for individual creep tests of several heats [2], with one
factor D(T) for creep and every change of the microstructure, or with two. The fits of NIMS [8] are
evaluated at stresses inside their ranges.
"""

import math
from collections import defaultdict

import numpy as np
from common.constants import GAS, KELVIN
from common.tables import creep_tests, read

SOURCE = "doe-id14712-5"  # source [2] in creep-data
MODULUS = 5.5  # kJ/mol, temperature dependence of the elastic modulus of ferrite, 500 to 650 °C
DIFFUSION = 251  # kJ/mol, self-diffusion in ferrite
FREE = np.arange(0, 81, 1.0)  # values of theta, kJ/mol
NAMES = (
    "one factor, strength proportional to the modulus",
    "one factor, strength with free θ",
    "two factors, strength proportional to the modulus",
    "two factors, strength with free θ",
)
POINTS = {"high": ((550, 180), (575, 150), (600, 140)), "low": ((600, 90), (625, 70), (650, 60))}


def heats(lowest: float = 0) -> dict[str, np.ndarray]:
    """T in °C, stress in MPa, time to rupture in h and rate in 1/h of heats with at least ten tests."""
    found = defaultdict(list)
    for r in creep_tests():
        if r["source"] == SOURCE and r["rupture_h"] and r["rate_percent_per_h"]:
            test = [float(r[k]) for k in ("celsius", "stress_MPa", "rupture_h")]
            rate = float(r["rate_percent_per_h"]) / 100
            found[f"{r['product']} {r['heat']}"].append([*test, rate])
    tests = {k: np.array(v) for k, v in found.items() if len(v) >= 10}
    tests = {k: v for k, v in tests.items() if len(set(v[:, 0])) > 1}
    return {k: v[v[:, 0] >= lowest] for k, v in tests.items()}


def ease(celsius: np.ndarray) -> np.ndarray:
    """-1/(R_g T), zero at 550 °C, so that coefficients are activation energies in kJ/mol."""
    return -1 / GAS * (1 / (celsius + KELVIN) - 1 / (550 + KELVIN))


def own(sets: list[np.ndarray]) -> np.ndarray:
    """One constant for each heat."""
    return np.eye(len(sets))[np.concatenate([[i] * len(a) for i, a in enumerate(sets)])]


def regression(terms: np.ndarray, y: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    c, *_ = np.linalg.lstsq(terms, y, rcond=None)
    spread = np.sum((y - terms @ c) ** 2) / (len(y) - terms.shape[1])
    return c, np.sqrt(np.diag(np.linalg.inv(terms.T @ terms)) * spread)


def difference(sets: list[np.ndarray], reduced: bool) -> dict[str, tuple[float, float]]:
    """Exponents and activation energies at equal stress, or at equal ratio of stress to modulus."""
    t, s, life, rate = np.concatenate(sets).T
    e = ease(t)
    terms = np.column_stack([own(sets), np.log(s / 200) + (MODULUS * e if reduced else 0), e])
    k = len(sets)
    found = {}
    for name, y in (
        ("rate", np.log(rate)),
        ("life", -np.log(life)),
        ("product", np.log(rate * life)),
    ):
        c, error = regression(terms, y)
        found[name] = ((c[k], error[k]), (c[k + 1], error[k + 1]))
    return found


def joint(terms: np.ndarray, y: np.ndarray, others: np.ndarray, w: np.ndarray):
    """Maximum likelihood of two regressions with correlated errors. Returns -2 ln L and coefficients."""
    weight = np.eye(2)
    k = terms.shape[1]
    for _ in range(8):
        left = np.block(
            [
                [weight[0, 0] * terms.T @ terms, weight[0, 1] * terms.T @ others],
                [weight[1, 0] * others.T @ terms, weight[1, 1] * others.T @ others],
            ]
        )
        right = np.concatenate(
            [
                terms.T @ (weight[0, 0] * y + weight[0, 1] * w),
                others.T @ (weight[1, 0] * y + weight[1, 1] * w),
            ]
        )
        c, *_ = np.linalg.lstsq(left, right, rcond=None)
        rest = np.column_stack([y - terms @ c[:k], w - others @ c[k:]])
        covariance = rest.T @ rest / len(y)
        weight = np.linalg.inv(covariance)
    return len(y) * math.log(np.linalg.det(covariance)), c, k


def describe(sets: list[np.ndarray], degrees: tuple[int, int]) -> dict[str, dict]:
    """AICc, activation energy of the factor of creep, difference and theta of four descriptions."""
    t, s, life, rate = np.concatenate(sets).T
    e, x, heat = ease(t), np.log(s / 200), own(sets)
    y, w = np.log(rate) - 3 * np.log(s), np.log(rate * life)

    def fit(theta: float, two: bool) -> tuple[float, int, float, float, float]:
        u = x + theta * e
        terms = np.column_stack([heat, *(u**i for i in range(1, degrees[0] + 1)), e])
        others = np.column_stack([heat, *(u**i for i in range(1, degrees[1] + 1))])
        if two:
            others = np.column_stack([others, e])
        value, c, k = joint(terms, y, others, w)
        return value, k + others.shape[1] + 3, c[k - 1], c[-1] if two else 0.0, theta

    found = {}
    for name in NAMES:
        two = name.startswith("two")
        free = "free" in name
        best = min((fit(v, two) for v in (FREE if free else (MODULUS,))), key=lambda f: f[0])
        k = best[1] + free
        found[name] = {
            "aicc": best[0] + 2 * k + 2 * k * (k + 1) / (2 * len(y) - k - 1),
            "energy": best[2],
            "difference": best[3],
            "theta": best[4],
        }
    low = min(f["aicc"] for f in found.values())
    for f in found.values():
        f["aicc"] -= low
    return found


def heat_table() -> tuple[str, dict]:
    lines = [
        "| Heat | Tests | T, °C | n of R | Q of R | Q of 1/t_r | Difference at equal σ | Difference at equal σ/E |",
        "|---|---|---|---|---|---|---|---|",
    ]
    groups = {k: [v] for k, v in heats().items()}
    groups["all, with one constant per heat"] = list(heats().values())
    groups["all, 550 to 650 °C"] = [v for v in heats(550).values() if len(v) > 4]
    found = {}
    for name, sets in groups.items():
        a, b = difference(sets, False), difference(sets, True)
        t = np.concatenate(sets)[:, 0]
        found[name] = (a, b)
        value = "{:.0f} ± {:.0f}".format
        lines.append(
            f"| {name} | {len(t)} | {t.min():.0f} to {t.max():.0f} | {a['rate'][0][0]:.1f} ± {a['rate'][0][1]:.1f} | {value(*a['rate'][1])} | {value(*a['life'][1])} | {value(*a['product'][1])} | {value(*b['product'][1])} |"
        )
    return "\n".join(lines), found


def description_table() -> tuple[str, dict]:
    warm = {k: v for k, v in heats(550).items() if len(v) > 4}
    groups = {
        "all tests": list(heats().values()),
        "550 to 650 °C": list(warm.values()),
        "550 to 650 °C without plate F6": [v for k, v in warm.items() if k != "plate F6"],
    }
    groups |= {k: [v] for k, v in heats().items() if len(v) > 20}
    lines = [
        "| Tests | One factor, strength ∝ E | One factor, free θ | Two factors, strength ∝ E | Two factors, free θ | Difference of the two factors, strength ∝ E, kJ/mol |",
        "|---|---|---|---|---|---|",
    ]
    found = {}
    for name, sets in groups.items():
        f = describe(sets, (2, 1))
        found[name] = f
        count = sum(map(len, sets))
        cells = " | ".join(f"{f[n]['aicc']:.1f}" for n in NAMES)
        lines.append(f"| {name}, {count} | {cells} | {f[NAMES[2]]['difference']:.0f} |")
    return "\n".join(lines), found


def check() -> str:
    """The comparison with polynomials of a higher degree."""
    found = {}
    for name, sets in (
        ("all tests", list(heats().values())),
        ("550 to 650 °C", [v for v in heats(550).values() if len(v) > 4]),
    ):
        f = describe(sets, (3, 2))
        found[name] = [f[n]["aicc"] for n in NAMES]
    return "; ".join(f"{k}: " + ", ".join(f"{v:.1f}" for v in a) for k, a in found.items())


def nims() -> tuple[str, list]:
    """Exponents and activation energies from the fits of [8]: log10 y = P(log10 σ)/T - C."""
    rows = read("stress-exponent/data/nims.csv")
    fits = {(r["product"], r["regime"], r["quantity"]): r for r in rows}
    lines = [
        "| Product | T, °C | σ, MPa | n of R | Q of R | Q of 1/t_r | Difference ΔQ | Δn | ΔQ/Δn | ΔQ − θ_μ Δn |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ]
    found = []
    for product in ("tube", "plate", "pipe"):
        for regime, points in POINTS.items():
            for celsius, stress in points:
                x = math.log10(stress)
                out = []
                for quantity, sign in (("rate", 1), ("rupture", -1)):
                    c = [float(fits[product, regime, quantity][f"c{i}"]) for i in range(4)]
                    value = sum(a * x**i for i, a in enumerate(c))
                    slope = sum(i * a * x ** (i - 1) for i, a in enumerate(c) if i)
                    out.append(
                        (
                            sign * slope / (celsius + KELVIN),
                            -sign * value * math.log(10) * GAS,
                        )
                    )
                (n, q), (m, p) = out
                row = (
                    product,
                    celsius,
                    stress,
                    n,
                    q,
                    p,
                    q - p,
                    n - m,
                    (q - p) / (n - m),
                    q - p - MODULUS * (n - m),
                )
                found.append(row)
                lines.append(
                    f"| {product} | {celsius} | {stress} | {n:.1f} | {q:.0f} | {p:.0f} | {q - p:.0f} | {n - m:.2f} | {row[8]:.0f} | {row[9]:.0f} |"
                )
    return "\n".join(lines), found


if __name__ == "__main__":
    for part in (heat_table()[0], description_table()[0], check(), nims()[0]):
        print(part + "\n")
