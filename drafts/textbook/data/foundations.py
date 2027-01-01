"""Data for the graphs on the foundations: python3 data/foundations.py writes data/foundations.json
and prints the numbers of the worked examples in the text.

Creep tests: Type 304 steel, heat 796, and one test on 2.25Cr-1Mo steel, from drafts/creep-data/creep-tests.csv.
Exponents at the crack tip: Tables 3 and 4 of drafts/crack-tip-energy/README.md.
"""

import csv
import json
import math
import re
from pathlib import Path

HERE = Path(__file__).parent
DRAFTS = HERE.parents[1]
GAS = 8.314462618  # J/(mol K)


def line(points):
    """Least squares: slope, intercept, standard error of the slope, residual standard deviation."""
    k, mx, my = len(points), sum(x for x, _ in points) / len(points), sum(y for _, y in points) / len(points)
    sxx = sum((x - mx) ** 2 for x, _ in points)
    slope = sum((x - mx) * (y - my) for x, y in points) / sxx
    left = [y - my - slope * (x - mx) for x, y in points]
    sd = math.sqrt(sum(e * e for e in left) / (k - 2))
    return {"slope": slope, "intercept": my - slope * mx, "error": sd / math.sqrt(sxx), "sd": sd, "tests": k}


with (DRAFTS / "creep-data/creep-tests.csv").open(encoding="utf-8") as file:
    rows = list(csv.DictReader(r for r in file if not r.startswith("#")))
heat = [r for r in rows if r["source"] == "ornl-5285" and r["heat_id"] == "304-796" and r["rate_percent_per_h"]
        and not r["duplicate_of"] and not r["exclude"]]  # fmt: skip
tests = [[int(r["celsius"]), float(r["stress_MPa"]), float(r["rate_percent_per_h"]) / 100,
          float(r["rupture_h"]) if r["rupture_h"] else None] for r in heat]  # fmt: skip

norton = {}
for celsius in sorted({t[0] for t in tests}):
    part = [t for t in tests if t[0] == celsius]
    if len(part) >= 5:
        norton[celsius] = line([(math.log(s), math.log(e)) for _, s, e, _ in part])
        norton[celsius] |= {"from": min(t[1] for t in part), "to": max(t[1] for t in part)}

STRESS = 172
arrhenius = line([(1 / (t[0] + 273.15), math.log(t[2])) for t in tests if t[1] == STRESS])
means = {c: [math.exp(sum(math.log(t[2]) for t in p) / len(p)), len(p)]
         for c in sorted({t[0] for t in tests}) if (p := [t for t in tests if t[1] == STRESS and t[0] == c])}  # fmt: skip
monkman = line([(math.log(e), math.log(life)) for _, _, e, life in tests if life])
life593 = line([(math.log(s), math.log(life)) for c, s, _, life in tests if life and c == 593])

curve = next(r for r in rows if r["id"] == "ornl-tm-12429-043")
keys = ["steel", "heat", "celsius", "stress_MPa", "page", "table", "rate_percent_per_h", "t1_h", "t2_h", "t5_h", "tertiary_h",
        "rupture_h", "rupture_strain_percent", "loading_strain_percent"]  # fmt: skip

tip = []
text = (DRAFTS / "crack-tip-energy/README.md").read_text(encoding="utf-8")
for mode, name in (("shear", "Table 3"), ("opening", "Table 4")):
    part = text.split(f"**{name}.", 1)[1].split("\n\n", 1)[1].split("\n\n")[0].splitlines()
    column = [c.strip() for c in part[0].split("|")].index("stress exponent")
    for row in part[2:]:
        cells = [c.strip() for c in row.split("|")]
        if re.fullmatch(r"[\d.]+", cells[1]):
            tip.append([mode, float(cells[1]), float(cells[2]), int(cells[3]), float(cells[column])])

out = {
    "tests": tests, "norton": norton, "stress": STRESS, "means": means, "monkman": monkman,
    "arrhenius": arrhenius | {"Q": -GAS * arrhenius["slope"] / 1000, "Q_error": GAS * arrhenius["error"] / 1000},
    "curve": {k: float(curve[k]) if re.fullmatch(r"[\d.]+", curve[k]) else curve[k] for k in keys}, "tip": tip,
}  # fmt: skip


def short(v):
    if isinstance(v, float):
        return float(f"{v:.5g}")
    if isinstance(v, dict):
        return {k: short(x) for k, x in v.items()}
    return [short(x) for x in v] if isinstance(v, list) else v


(HERE / "foundations.json").write_text(json.dumps(short(out), separators=(",", ":")) + "\n", encoding="utf-8")


def mean(celsius, stress):
    part = [math.log(e) for c, s, e, _ in tests if (c, s) == (celsius, stress)]
    return math.exp(sum(part) / len(part)), len(part)


def worked():
    """Numbers of the worked examples."""
    (e1, k1), (e2, k2) = mean(593, 172), mean(593, 207)
    ratio = math.log(207 / 172)
    fit = norton[593]
    print(f"n from 172 and 207 MPa at 593 C: {e1:.3g} ({k1}), {e2:.3g} ({k2}), ln {math.log(e2 / e1):.3f}, {ratio:.3f}, "
          f"n = {math.log(e2 / e1) / ratio:.2f}; fit {fit['slope']:.2f} +- {fit['error']:.2f}, sd {fit['sd']:.2f}")
    print(f"error of n from two single tests: {fit['sd'] * math.sqrt(2) / ratio:.2f}; over a factor of 2.5 in stress: "
          f"{fit['sd'] * math.sqrt(2) / math.log(2.5):.2f}")
    (r1, _), (r2, _) = mean(593, 172), mean(649, 172)
    t1, t2 = 593 + 273.15, 649 + 273.15
    print(f"Q: rates {r1:.3g} {r2:.3g}, ln {math.log(r2 / r1):.3f}, 1/T1-1/T2 {1 / t1 - 1 / t2:.4g}, "
          f"Q = {GAS * math.log(r2 / r1) / (1 / t1 - 1 / t2) / 1000:.0f}")
    q = out["arrhenius"]["Q"] * 1000
    x2 = GAS * t1 * math.log(2) / q
    print(f"factor 2 in rate at 593 C: x = {x2:.5f}, {t1 * x2 / (1 - x2):.1f} K; +10 K: {math.exp(q / GAS * (1 / t1 - 1 / (t1 + 10))):.2f}")
    m = -monkman["slope"]
    print(f"m = {m:.3f} +- {monkman['error']:.3f}; n m at 593 C {fit['slope'] * m:.2f}; life against stress at 593 C: "
          f"{-life593['slope']:.2f} +- {life593['error']:.2f} ({life593['tests']})")
    lives = [e * life for _, _, e, life in tests if life]
    print(f"rate times life: {100 * min(lives):.2f} to {100 * max(lives):.1f} %; C = {math.exp(monkman['intercept']):.3f}")
    for power in (3, 8.2, 11.3):
        print(f"life for +10 % stress, exponent {power}: {1.1**-power:.2f}, -10 %: {0.9**-power:.2f}")
    n, a = fit["slope"], math.exp(fit["intercept"])
    ref, k = 120.0, 15.0
    rate = a * ref**n
    cstar = ref * rate * (k / ref) ** 2
    num = 10.3 * math.sqrt(0.13 + 1 / n) - 4.6 / n
    print(f"A = {a:.3g}, rate at 120 MPa {rate:.3g}, R' = {(k / ref) ** 2 * 1000:.1f} mm, C* = {cstar:.3g} MPa m/h = "
          f"{cstar * 1e6:.2f} J/(m2 h) = {cstar * 1e6 / 3600:.3g} W/m2, I_n = {num:.2f}")
    for r in (1e-4, 1e-3, 1e-2):
        print(f"HRR stress factor at r = {r * 1000:g} mm: {(cstar / (a * num * r)) ** (1 / (n + 1)):.0f} MPa; "
              f"elastic {k / math.sqrt(2 * math.pi * r):.0f} MPa")
    print(f"C* for 5 % more reference stress: {1.05 ** (n + 1):.2f} (load), {1.05 ** (n - 1):.2f} (K unchanged)")
    modulus = 150e3
    for t in (1, 10):
        print(f"creep zone after {t} h, E = 150 GPa: {k**2 / (2 * math.pi) * (modulus * a * t) ** (2 / (n - 1)) * 1000:.3f} mm")
    for power in (5, n):
        number = 10.3 * math.sqrt(0.13 + 1 / power) - 4.6 / power
        print(f"n = {power:.2f}: distance of equal stresses / of equal strains, E' = E, plane strain: "
              f"{((power + 1) * number / (2 * math.pi)) ** (2 / (power - 1)):.2f}")
    print(f"transition time K2/((n+1) E C*) = {k**2 / ((n + 1) * modulus * cstar):.0f} h")
    print(f"exponent from 83 and 138 MPa at 649 C: {math.log(0.087 / 0.00324) / math.log(138 / 83):.2f} "
          f"+- {math.sqrt(2) * norton[649]['sd'] / math.log(138 / 83):.2f}")
    print("pipe: hoop stress", 17 * 300 / (2 * 40), "MPa; 36 mm:", round(17 * 300 / 72, 1), "ratio^10:", round((40 / 36) ** 10, 2))


worked()
