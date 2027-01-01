"""Data for the graphs on the foundations: uv run data/foundations.py writes data/foundations.json
and prints the numbers of the worked examples in the text.

Creep tests: Type 304 steel, heat 796, and one test on 2.25Cr-1Mo steel, from
drafts/creep-data/creep-tests.csv. Exponents at the crack tip: Tables 3 and 4 of
drafts/crack-tip-energy/README.md.
"""

import json
import math
import re
from pathlib import Path

from common.constants import GAS, KELVIN
from common.tables import creep_tests, printed

HERE = Path(__file__).parent
STRESS = 172  # MPa, of the graph against the temperature
CURVE = "ornl-tm-12429-043"  # the test on 2.25Cr-1Mo steel
CURVE_KEYS = [
    *("steel", "heat", "celsius", "stress_MPa", "page", "table", "rate_percent_per_h"),
    *("t1_h", "t2_h", "t5_h", "tertiary_h", "rupture_h"),
    *("rupture_strain_percent", "loading_strain_percent"),
]
NUMBER = re.compile(r"[\d.]+")


def line(points):
    """Least squares: slope, intercept, standard error of the slope, residual standard deviation."""
    k = len(points)
    mx, my = (sum(values) / k for values in zip(*points, strict=True))
    sxx = sum((x - mx) ** 2 for x, _ in points)
    slope = sum((x - mx) * (y - my) for x, y in points) / sxx
    left = [y - my - slope * (x - mx) for x, y in points]
    sd = math.sqrt(sum(e * e for e in left) / (k - 2))
    return {
        "slope": slope,
        "intercept": my - slope * mx,
        "error": sd / math.sqrt(sxx),
        "sd": sd,
        "tests": k,
    }


def heat_796(rows):
    """Temperature in °C, stress in MPa, minimum creep rate in 1/h and time to rupture in h."""
    return [
        [
            int(r["celsius"]),
            float(r["stress_MPa"]),
            float(r["rate_percent_per_h"]) / 100,
            float(r["rupture_h"]) if r["rupture_h"] else None,
        ]
        for r in rows
        if (r["source"], r["heat_id"]) == ("ornl-5285", "304-796")
        and r["rate_percent_per_h"]
        and not r["exclude"]
    ]


def norton(tests):
    """The power law at each temperature with at least five tests."""
    found = {}
    for celsius in sorted({t[0] for t in tests}):
        part = [(s, e) for c, s, e, _ in tests if c == celsius]
        if len(part) >= 5:
            stresses = [s for s, _ in part]
            fit = line([(math.log(s), math.log(e)) for s, e in part])
            found[celsius] = fit | {"from": min(stresses), "to": max(stresses)}
    return found


def mean(tests, celsius, stress):
    """Geometric mean of the creep rates at one temperature and stress, and the number of tests."""
    part = [math.log(e) for c, s, e, _ in tests if (c, s) == (celsius, stress)]
    return math.exp(sum(part) / len(part)), len(part)


def arrhenius(tests):
    """The creep rate at STRESS against the temperature, with the activation energy in kJ/mol."""
    fit = line([(1 / (c + KELVIN), math.log(e)) for c, s, e, _ in tests if s == STRESS])
    return fit | {"Q": -GAS * fit["slope"], "Q_error": GAS * fit["error"]}


def value(cell):
    return float(cell) if NUMBER.fullmatch(cell) else cell


def tip():
    """Exponent of the stress at the crack tip: mode, n, size of the body, cells, exponent."""
    found = []
    for mode, name, title in (
        ("shear", "numbers", "**Table 3."),
        ("opening", "opening mode", "**Table 4."),
    ):
        head, rows = printed("crack-tip-energy/README.md", name, title)
        column = head.index("stress exponent")
        found += [[mode, float(r[0]), float(r[1]), int(r[2]), float(r[column])] for r in rows]
    return found


def results():
    rows = creep_tests()
    tests = heat_796(rows)
    curve = next(r for r in rows if r["id"] == CURVE)
    at_stress = sorted({c for c, s, *_ in tests if s == STRESS})
    return {
        "tests": tests,
        "norton": norton(tests),
        "stress": STRESS,
        "means": {c: list(mean(tests, c, STRESS)) for c in at_stress},
        "monkman": line([(math.log(e), math.log(life)) for _, _, e, life in tests if life]),
        "arrhenius": arrhenius(tests),
        "curve": {k: value(curve[k]) for k in CURVE_KEYS},
        "tip": tip(),
    }


def short(v):
    if isinstance(v, float):
        return float(f"{v:.5g}")
    if isinstance(v, dict):
        return {k: short(x) for k, x in v.items()}
    return [short(x) for x in v] if isinstance(v, list) else v


def worked_creep(out):
    """Numbers of the worked examples on creep tests."""
    tests, fit = out["tests"], out["norton"][593]
    (e1, k1), (e2, k2) = mean(tests, 593, 172), mean(tests, 593, 207)
    rise, ratio = math.log(e2 / e1), math.log(207 / 172)
    print(
        f"n from 172 and 207 MPa at 593 C: {e1:.3g} ({k1}), {e2:.3g} ({k2}), ln {rise:.3f}, "
        f"{ratio:.3f}, n = {rise / ratio:.2f}; "
        f"fit {fit['slope']:.2f} +- {fit['error']:.2f}, sd {fit['sd']:.2f}"
    )
    two = fit["sd"] * math.sqrt(2)
    print(
        f"error of n from two single tests: {two / ratio:.2f}; "
        f"over a factor of 2.5 in stress: {two / math.log(2.5):.2f}"
    )
    (r1, _), (r2, _) = mean(tests, 593, 172), mean(tests, 649, 172)
    t1, t2 = 593 + KELVIN, 649 + KELVIN
    rise, apart = math.log(r2 / r1), 1 / t1 - 1 / t2
    print(
        f"Q: rates {r1:.3g} {r2:.3g}, ln {rise:.3f}, 1/T1-1/T2 {apart:.4g}, "
        f"Q = {GAS * rise / apart:.0f}"
    )
    q = out["arrhenius"]["Q"]
    x = GAS * t1 * math.log(2) / q
    warmer = math.exp(q / GAS * (1 / t1 - 1 / (t1 + 10)))
    print(f"factor 2 in rate at 593 C: x = {x:.5f}, {t1 * x / (1 - x):.1f} K; +10 K: {warmer:.2f}")
    monkman = out["monkman"]
    m = -monkman["slope"]
    life = line([(math.log(s), math.log(h)) for c, s, _, h in tests if h and c == 593])
    print(
        f"m = {m:.3f} +- {monkman['error']:.3f}; n m at 593 C {fit['slope'] * m:.2f}; "
        f"life against stress at 593 C: {-life['slope']:.2f} +- {life['error']:.2f} "
        f"({life['tests']})"
    )
    products = [100 * e * h for _, _, e, h in tests if h]
    print(
        f"rate times life: {min(products):.2f} to {max(products):.1f} %; "
        f"C = {math.exp(monkman['intercept']):.3f}"
    )
    for power in (3, 8.2, 11.3):
        print(
            f"life for +10 % stress, exponent {power}: {1.1**-power:.2f}, -10 %: {0.9**-power:.2f}"
        )


def hrr_number(n):
    """I_n in plane strain, approximately."""
    return 10.3 * math.sqrt(0.13 + 1 / n) - 4.6 / n


def worked_crack(out):
    """Numbers of the worked examples on cracks, with the power law at 593 °C."""
    fit = out["norton"][593]
    n, a = fit["slope"], math.exp(fit["intercept"])
    ref, k, modulus = 120.0, 15.0, 150e3  # MPa, MPa m^0.5, MPa
    rate, length = a * ref**n, (k / ref) ** 2
    cstar = ref * rate * length
    num = hrr_number(n)
    print(
        f"A = {a:.3g}, rate at 120 MPa {rate:.3g}, R' = {length * 1000:.1f} mm, "
        f"C* = {cstar:.3g} MPa m/h = {cstar * 1e6:.2f} J/(m2 h) = {cstar * 1e6 / 3600:.3g} W/m2, "
        f"I_n = {num:.2f}"
    )
    for r in (1e-4, 1e-3, 1e-2):
        print(
            f"HRR stress factor at r = {r * 1000:g} mm: "
            f"{(cstar / (a * num * r)) ** (1 / (n + 1)):.0f} MPa; "
            f"elastic {k / math.sqrt(2 * math.pi * r):.0f} MPa"
        )
    print(
        f"C* for 5 % more reference stress: {1.05 ** (n + 1):.2f} (load), "
        f"{1.05 ** (n - 1):.2f} (K unchanged)"
    )
    for t in (1, 10):
        zone = k**2 / (2 * math.pi) * (modulus * a * t) ** (2 / (n - 1))
        print(f"creep zone after {t} h, E = 150 GPa: {zone * 1000:.3f} mm")
    for power in (5, n):
        ratio = ((power + 1) * hrr_number(power) / (2 * math.pi)) ** (2 / (power - 1))
        print(
            f"n = {power:.2f}: distance of equal stresses / of equal strains, E' = E, "
            f"plane strain: {ratio:.2f}"
        )
    print(f"transition time K2/((n+1) E C*) = {k**2 / ((n + 1) * modulus * cstar):.0f} h")


def worked_exercises(out):
    ratio = math.log(138 / 83)
    print(
        f"exponent from 83 and 138 MPa at 649 C: {math.log(0.087 / 0.00324) / ratio:.2f} "
        f"+- {math.sqrt(2) * out['norton'][649]['sd'] / ratio:.2f}"
    )
    print(
        f"pipe: hoop stress {17 * 300 / (2 * 40)} MPa; 36 mm: {17 * 300 / 72:.1f} "
        f"ratio^10: {(40 / 36) ** 10:.2f}"
    )


if __name__ == "__main__":
    out = results()
    (HERE / "foundations.json").write_text(
        json.dumps(short(out), separators=(",", ":")) + "\n", encoding="utf-8"
    )
    worked_creep(out)
    worked_crack(out)
    worked_exercises(out)
