"""Tables of computed numbers in the text.

uv run data/tables.py

It writes data/tables.json, and a page shows one of them with
<datatable file="tables" name="…"></datatable>. The numbers are those that the programs of the
drafts have written into their READMEs, so that a page and a README cannot differ. This program
chooses the rows and columns, and writes words and signs as the pages do.
"""

import json
import re
from itertools import accumulate, pairwise
from pathlib import Path

from common.tables import marked, printed
from early_creep import LAWS
from evaluate import other_products

HERE = Path(__file__).parent
ENERGY = "crack-tip-energy/README.md"
LIFE = "crack-life-bound/README.md"
RELAXATION = "strength-evolution/README.md"
EXPONENT = "stress-exponent/README.md"


def minus(cell):
    """A negative number with the sign of the text."""
    return re.sub(r"(^|(?<= ))-(?=\d)", "−", cell)


def thousands(number):
    return f"{number:,.0f}".replace(",", "\u202f")


def power_of_ten(number, digits):
    mantissa, exponent = f"{number:.{digits}e}".split("e")
    return rf"${mantissa}\cdot10^{{{int(exponent)}}}$"


# --- energy at a crack tip: page flux-numbers


def random_fields():
    rows = printed(ENERGY, "numbers", "**Table 1.")[1]
    head = ["$n$", r"$\singularity$", "$r=0.1$", "$r=10^{-4}$", "$r=10^{-7}$", "$r=10^{-10}$"]
    return head, [[f"{float(c):g}" for c in row] for row in rows]


def cracks(name, title):
    radii = [f"$r={r}$" for r in ("0.1", "0.01", "10^{-3}", "10^{-4}", "10^{-5}")]
    results = ["$g$", r"$\frac{n-3}{n-1}$", r"$\singularity$", r"$\frac2{n+1}$", "balance"]
    rows = printed(ENERGY, name, title)[1]
    return ["$n$", r"$\disc$", "cells", *radii, *results], [
        ["" if c == "none" else minus(c) for c in row] for row in rows
    ]


def elastic_fields():
    words = {
        "crack in the opening mode, K = 1, stress as r^-0.5": "Crack in the opening mode, $K=1$, "
        "stress $r^{-0.5}$",
        "no normal traction on the faces, stress as r^-0.3": "No normal traction on the faces, "
        "stress $r^{-0.3}$",
    }
    head = [r"Table 4. Field (plane strain, $\nu=0.3$)", "Conditions 1 to 6 hold for"]
    return [*head, "$r=0.1$", "$0.01$", "$10^{-3}$", "$10^{-4}$"], [
        [words[field], limit.replace("n < ", r"$1\lt n\lt") + "$", *map(minus, flux)]
        for field, limit, *flux in printed(ENERGY, "opening mode", "**Table 5.")[1]
    ]


# --- relaxation tests: page relaxation-data


def rate_ratios():
    """Without EFU-4, because the strain of the creep test at its stress is not resolved."""
    return ["Test", "Stress, MPa", "Time, h", "Equal strain", "Equal time"], [
        [test, stress, time, strain, same_time]
        for stress, test, time, _, strain, same_time, _ in printed(RELAXATION, "laws")[1]
        if strain != "-" and test != "EFU-4"
    ]


def constant_state():
    ranges = marked(RELAXATION, "ranges")
    rows = []
    for stress, test, slope, *_, exponent, used in printed(RELAXATION, "states")[1]:
        if used == "yes":
            limits = re.search(rf"{test} at {stress} MPa, ([\d.]+ to \d+\.\d)", ranges)[1]
            rows.append([test, stress, slope.split(" ± ")[0], exponent, limits])
    return ["Test", "Stress, MPa", "Slope of relaxation", "Constant state", "Range"], rows


def products():
    return ["Reference in the source", "Tests", "Stress, MPa", "Exponent"], other_products()


def one_decimal(number):
    return f"{number:.1f}"


def two_digits(number):
    return f"{number:.1f}" if abs(number) < 10 else f"{number:.0f}"


def joined(ranges, form):
    """One range for several."""
    values = [float(v.replace("−", "-")) for r in ranges for v in r.split(" to ")]
    return minus(f"{form(min(values))} to {form(max(values))}")


def common_points():
    """Evaluations of one pair with the same number and stress of common points share a row."""
    order = ["0.1 and 0.2", "0.3 and 0.4535", "0.2 and 0.4535"]
    found = {}
    for _, strains, start, count, stress, *slopes in printed(RELAXATION, "meetings")[1]:
        found.setdefault((strains, count, stress), []).append([start, *slopes])
    rows = []
    for (strains, count, stress), same in found.items():
        starts, *slopes = zip(*same, strict=True)
        *others, last = starts
        after = f"{', '.join(others)} or {last}" if others else last
        known = " to " in slopes[0][0]
        forms = (one_decimal, one_decimal, two_digits)
        cells = [joined(s, f) if known else "-" for s, f in zip(slopes, forms, strict=True)]
        rows.append([strains, after, count.removesuffix(" widths"), stress, *cells])
    rows.sort(key=lambda row: order.index(row[0]))
    head = ["Total strains, %", "Points after, h", "Widths with a point", "Stress, MPa"]
    return [*head, "First slope", "Second slope", "Difference"], rows


# --- stress exponent: pages exponent-data, rapid-changes and forms-of-law


def grade91():
    words = {
        "Grade 91, pipe": "Pipe, {} °C",
        "Grade 91, tube": "Tubes, {} °C",
        "Grade 91, plate": "Plates, {} °C",
    }
    rows = []
    for name, celsius, _, *values in printed(EXPONENT, "curves")[1]:
        if name in words:
            between = celsius.replace(" to ", " and ") if name.endswith("plate") else celsius
            rows.append([words[name].format(between), *values])
    limits = [r"$\strengthdrop$ in (iii), kJ/mol", "95 % range", r"$\modulusdrop$"]
    return ["Product", "(i)", "(ii)", "(iii)", "(iv)", *limits], rows


def type316():
    order = ["HEDL2990", "C", "55320", "USS 373"]
    rows = []
    for name, celsius, tests, *values in printed(EXPONENT, "curves")[1]:
        if name.startswith("316H"):
            heat = name.split(", ")[1].removeprefix("heat ")
            rows.append([heat, celsius, tests, *values[:4]])
    rows.sort(key=lambda row: order.index(row[0]))
    return ["Heat", "Temperature, °C", "Tests", "(i)", "(ii)", "(iii)", "(iv)"], rows


def tubes():
    """Results for the tubes with all tests, and without those at one temperature."""
    whole = next(r for r in printed(EXPONENT, "curves")[1] if r[0] == "Grade 91, tube")
    _, _, tests, _, two, three, _, theta, limits, _ = whole
    rows = [["all three temperatures", tests, str(int(two) - int(three)), theta, limits]]
    for product, kept, *values in printed(EXPONENT, "subsets")[1]:
        if product == "tube" and kept.startswith("without"):
            rows.append([kept, *(v.removeprefix("+") for v in values)])
    return ["Tubes", "Tests", "(ii) minus (iii)", r"$\strengthdrop$, kJ/mol", "95 % range"], rows


def activation_energies():
    words = {"pipe": "Pipe", "tube": "Tubes", "plate": "Plates"}
    return ["Product", r"$\QD$ for $\baseexponent=3$, kJ/mol", "95 % range"], [
        [words[product], *energy.removesuffix(")").split(" (")]
        for product, energy, *_ in printed(EXPONENT, "remaining")[1]
    ]


def strains():
    names = {"all strains (Table 11)": "all strains", "strains of 2 % and more": "2 % and more"}
    exponents = [r"$\rapidexponent$, 665 °C", "Difference", r"$\rapidexponent$, 700 °C"]
    return [r"Strains used for $\rapidexponent$", *exponents, "Difference", "Both"], [
        [names.get(name, name), *values] for name, *values in printed(EXPONENT, "strains")[1]
    ]


def two_strengths():
    """Exponent against the stress, one column for each ratio of the strengths."""
    head, rows = printed(EXPONENT, "spread")
    stresses = [re.search(r"= ([\d.]+) ", cell)[1] for cell in head[1:-1]]
    columns = [row[1:-1] for row in rows]
    words = {"S = 100": "$S=100$", "S = 1000": "$S=10^3$", "S = 10000": "$S=10^4$"}
    return [r"$\sigma/s_{\mathrm m}$", *(words[row[0]] for row in rows)], [
        list(row) for row in zip(stresses, *columns, strict=True)
    ]


# --- time of crack growth: pages early-creep, life-tests, one-step-bound and stepwise-bound


def formula_at_tip():
    words = {"sin(θ/2)": r"$\sin(\vartheta/2)$", "sin θ": r"$\sin\vartheta$"}
    head = ["$n$", "Stress on the rim", r"Greatest computed $\Ct$ over the formula"]
    return [*head, r"Needed $\tred\,\Cstar/\releaserate$"], [
        [n, words[stress], *values] for n, stress, *values in printed(LIFE, "tip")[1]
    ]


def early_plate():
    least = ["Least time, steady creep", "Life with early creep"]
    early = [r"Least time, $\tred$ by [[:e6]]", r"Least time, shortest $\tred$"]
    return [r"$\tred$ at the start", *least, *early], [
        row[1:] for row in printed(LIFE, "early")[1] if row[0] == "5"
    ]


def hours(cell):
    time = float(cell.replace(",", ""))
    return thousands(time) if time > 1 else power_of_ten(time, 1)


def early_pipe():
    words = [
        "From ductility, plane strain",
        "From ductility, plane stress",
        "Upper line of long tests ([[@mehmanparast-2016]])",
    ]
    head, rows = printed(LIFE, "rings")
    late = re.search(r"τ = ([\d,]+) h", head[2])[1].replace(",", r"\,")
    found = []
    for label, (law, *times), (name, (growth, q)) in zip(words, rows, LAWS.items(), strict=True):
        assert law == name.replace("\\", "")
        constant = growth / 1000**q  # C* in N/(mm h) in place of MJ/(m2 h)
        found.append([label, f"{constant:.4g}", f"{q:g}", *map(hours, times)])
    early = [rf"Early creep, $\tred={late}$" + "\u00a0h", r"Early creep, twice this $\tred$"]
    return [
        "Growth law",
        r"$\growthfactor$",
        r"$\growthexponent$",
        "Steady creep, h",
        *early,
    ], found


def energy_balance():
    found = {}
    for name, tips, n, elements, low, high, *_ in printed(LIFE, "many")[1]:
        if elements == "100":
            found.setdefault((name, tips), {})[n] = f"{low} to {high}"
    return ["Cracks", "Tips", "$b$ for $n=3$", "$b$ for $n=10$"], [
        [*cracked, b["3"], b["10"]] for cracked, b in found.items()
    ]


def plate_files():
    head = ["$n$", "Files (crack lengths)", "Least time", "Life", "Least time/life"]
    return head, [row[:5] for row in printed(LIFE, "plate")[1]]


def pipe():
    """Input and result of the example in the README: grown areas, creep powers (the lower value of
    the first file and the upper values of the others), D, q and the length of the fronts."""
    text = marked(LIFE, "pipe")
    areas = [float(a) for a in re.findall(r"\.inp=(\S+)", text)]
    powers = re.findall(r"^pipe\S+ +[\d.]+ +([\d.]+) +([\d.]+)", text, re.MULTILINE)
    growth, q, front = (
        re.search(rf"--{name} (\S+)", text)[1] for name in ("growth", "exponent", "front")
    )
    return areas, [powers[0][0], *(high for _, high in powers[1:])], growth, q, front


def pipe_input():
    areas, powers, growth, q, front = pipe()
    whole, part = f"{areas[-1]:.1f}".split(".")
    return ["Quantity", "Value", "Unit"], [
        [r"Grown area $\grownarea$", f"{thousands(int(whole))}.{part}", "mm²"],
        ["Creep power at the start, lower value", powers[0], "N mm/h"],
        ["Creep power at the end, upper value", powers[-1], "N mm/h"],
        [r"Constant of the growth law $\growthfactor$", growth, f"mm/h per (N/(mm h))$^{{{q}}}$"],
        [r"Exponent $\growthexponent$", q, "none"],
        [r"Greatest front length $\frontlength$", front, "mm"],
    ]


def pipe_steps():
    areas, powers, growth, q, front = pipe()
    steps, times = [], []
    for (a, b), (low, high) in zip(pairwise(areas), pairwise(powers), strict=True):
        slope = (float(high) - float(low)) / (b - a)
        factor = slope ** -float(q)
        times.append((b - a) * factor / (float(growth) * float(front)))
        steps.append([f"{b - a:.1f}", low, high, power_of_ten(slope, 3), thousands(factor)])
    sums = accumulate(times)
    powers_and_slope = [
        r"$\estimate_i$",
        r"$\estimate_{i+1}$",
        r"$\slope_i$",
        r"$\slope_i^{-\growthexponent}$",
    ]
    head = ["Step $i$", r"$\grownarea_{i+1}-\grownarea_i$", *powers_and_slope]
    return [*head, "Time of the step in h", "Sum in h"], [
        [str(i), *step, thousands(time), thousands(total)]
        for i, (step, time, total) in enumerate(zip(steps, times, sums, strict=True))
    ]


def main():
    numbers = {
        "random-fields": random_fields(),
        "cracks-antiplane": cracks("numbers", "**Table 3."),
        "cracks-opening": cracks("opening mode", "**Table 4."),
        "elastic-fields": elastic_fields(),
        "rate-ratios": rate_ratios(),
        "constant-state": constant_state(),
        "other-products": products(),
        "common-points": common_points(),
        "grade-91": grade91(),
        "type-316": type316(),
        "tubes": tubes(),
        "activation-energies": activation_energies(),
        "strains": strains(),
        "two-strengths": two_strengths(),
        "formula-at-tip": formula_at_tip(),
        "early-plate": early_plate(),
        "early-pipe": early_pipe(),
        "energy-balance": energy_balance(),
        "plate-files": plate_files(),
        "pipe-steps": pipe_steps(),
    }
    tables = {name: {"head": head, "rows": rows} for name, (head, rows) in numbers.items()}
    head, rows = pipe_input()
    tables["pipe-input"] = {"text": True, "head": head, "rows": rows}
    lines = (f"{json.dumps(k)}:{json.dumps(t, ensure_ascii=False)}" for k, t in tables.items())
    text = '{"tables":{\n' + ",\n".join(lines) + "\n}}\n"
    (HERE / "tables.json").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
