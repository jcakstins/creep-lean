"""Tables of computed numbers in the text.

uv run data/tables.py

It writes data/tables.json, and a page shows one of them with
<datatable file="tables" name="…"></datatable>. The numbers come from the result files
drafts/<draft>/results/<name>.json, which the programs of the drafts write. This program chooses the
rows and columns, rounds the numbers, and writes words and signs as the pages do.
"""

import json
from fractions import Fraction
from itertools import accumulate, groupby, pairwise
from math import log
from pathlib import Path

from calculix_life import down, up
from common.results import load, rounded

HERE = Path(__file__).parent


def minus(cell):
    """A number with the sign of the text."""
    return cell.replace("-", "−")


def decimals(number, digits=2):
    return minus(f"{number:.{digits}f}")


def significant(number, digits=3):
    return minus(f"{number:.{digits}g}")


def fraction(number):
    """A limit that a theorem gives, such as 17/3. A rounded number can lie above the limit."""
    return str(Fraction(number).limit_denominator(100))


def between(low, high, digits=0):
    return f"{decimals(low, digits)} to {decimals(high, digits)}"


def with_error(number, error, digits=1):
    return f"{decimals(number, digits)} ± {decimals(error, digits)}"


def two_digits(number):
    return decimals(number, 1 if abs(number) < 10 else 0)


def thousands(number):
    return f"{number:,.0f}".replace(",", "\u202f")


def power_of_ten(number, digits):
    mantissa, exponent = f"{number:.{digits}e}".split("e")
    return rf"${mantissa}\cdot10^{{{int(exponent)}}}$"


# --- energy at a crack tip: page flux-numbers


def random_fields():
    head = ["$n$", r"$\singularity$", "$r=0.1$", "$r=10^{-4}$", "$r=10^{-7}$", "$r=10^{-10}$"]
    return head, [
        [f"{n:g}", decimals(s, 3), *(f"{rounded(x, '.2g'):g}" for x in flux)]
        for n, s, *flux in load("crack-tip-energy/random-fields").rows
    ]


def cracks(name):
    """The estimate of the exponent of r holds from n = 3 on."""
    radii = [f"$r={r}$" for r in ("0.1", "0.01", "10^{-3}", "10^{-4}", "10^{-5}")]
    results = ["$g$", r"$\frac{n-3}{n-1}$", r"$\singularity$", r"$\frac2{n+1}$", "balance"]
    rows = []
    for n, size, cells, *flux, slope, stress, error in load(f"crack-tip-energy/{name}").rows:
        estimate = decimals((n - 3) / (n - 1)) if n >= 3 else ""
        rows.append(
            [
                *(f"{n:g}", f"{size:g}", str(cells), *map(significant, flux)),
                *(decimals(slope), estimate, decimals(stress, 3), decimals(2 / (n + 1), 3)),
                minus(f"{100 * error:+.1f} %"),
            ]
        )
    return ["$n$", r"$\disc$", "cells", *radii, *results], rows


def elastic_fields():
    words = {
        "crack in the opening mode, K = 1, stress as r^-0.5": "Crack in the opening mode, $K=1$, "
        "stress $r^{-0.5}$",
        "no normal traction on the faces, stress as r^-0.3": "No normal traction on the faces, "
        "stress $r^{-0.3}$",
    }
    head = [r"Table 4. Field (plane strain, $\nu=0.3$)", "Conditions 1 to 6 hold for"]
    return [*head, "$r=0.1$", "$0.01$", "$10^{-3}$", "$10^{-4}$"], [
        [words[field], rf"$1\lt n\lt{fraction(limit)}$", *map(significant, flux)]
        for field, limit, *flux in load("crack-tip-energy/elastic-fields").rows
    ]


# --- relaxation tests: page relaxation-data


def short_time(number):
    """Two digits, and all digits before the point."""
    return f"{number:.2g}" if number < 9.95 else f"{number:.0f}"


def rate_ratios():
    """Without EFU-4, because the strain of the creep test at its stress is not resolved."""
    return ["Test", "Stress, MPa", "Time, h", "Equal strain", "Equal time"], [
        [test, str(stress), short_time(time), decimals(strain), decimals(same_time)]
        for stress, test, time, _, strain, same_time, _ in load(
            "strength-evolution/creep-rate-ratios"
        ).rows
        if strain is not None and test != "EFU-4"
    ]


def constant_state():
    return ["Test", "Stress, MPa", "Slope of relaxation", "Constant state", "Range"], [
        [
            *(r["relaxation test"], str(r["stress"]), decimals(r["n_r"], 1)),
            with_error(r["n_i"], r["standard error of n_i"]),
            between(*(r[f"{end} n_i, other ranges and rates"] for end in ("lowest", "highest")), 1),
        ]
        for r in load("strength-evolution/equal-state").records()
        if r["used"] == "yes"
    ]


def products():
    return ["Reference in the source", "Tests", "Stress, MPa", "Exponent"], [
        [source, str(tests), between(low, high), with_error(n, error)]
        for source, tests, low, high, n, error in load("strength-evolution/other-products").rows
    ]


def one_decimal(number):
    return decimals(number, 1)


def joined(values, form):
    """The range of some values."""
    return "-" if None in values else f"{form(min(values))} to {form(max(values))}"


def stress_range(low, high):
    """A range of stress, or one value if both ends are equal in the table."""
    return "-" if low is None else " to ".join(dict.fromkeys([decimals(low, 0), decimals(high, 0)]))


def common_points():
    """Evaluations of one pair with the same number and stress of common points share a row."""
    order = ["0.1 and 0.2", "0.3 and 0.4535", "0.2 and 0.4535"]
    found = {}
    for evaluation, places in groupby(
        load("strength-evolution/common-points").rows, key=lambda row: row[:6]
    ):
        _, one, other, start, met, tried = evaluation
        stresses, slopes = zip(*((row[6:8], row[8:]) for row in places), strict=True)
        stress = " and ".join(stress_range(*ends) for ends in stresses)
        key = f"{one} and {other}", f"{met} of {tried}", stress
        found.setdefault(key, []).append((f"{start:g}", slopes[0]))
    rows = []
    for (strains, count, stress), same in found.items():
        (*others, last), slopes = zip(*same, strict=True)
        after = f"{', '.join(others)} or {last}" if others else last
        lowest, highest = (list(zip(*(s[k::2] for s in slopes), strict=True)) for k in (0, 1))
        forms = one_decimal, one_decimal, two_digits
        cells = [joined(a + b, f) for a, b, f in zip(lowest, highest, forms, strict=True)]
        rows.append([strains, after, count, stress, *cells])
    rows.sort(key=lambda row: order.index(row[0]))
    head = ["Total strains, %", "Points after, h", "Widths with a point", "Stress, MPa"]
    return [*head, "First slope", "Second slope", "Difference"], rows


# --- stress exponent: pages exponent-data, rapid-changes and forms-of-law

DESCRIPTIONS = load("stress-exponent/descriptions")


def grade91():
    words = {
        "Grade 91, pipe": "Pipe, {:.0f} to {:.0f} °C",
        "Grade 91, tube": "Tubes, {:.0f} to {:.0f} °C",
        "Grade 91, plate": "Plates, {:.0f} and {:.0f} °C",
    }
    limits = [r"$\strengthdrop$ in (iii), kJ/mol", "95 % range", r"$\modulusdrop$"]
    rows = []
    for name, *celsius, _, i, ii, iii, iv, theta, low, high, modulus in DESCRIPTIONS.rows:
        if name in words:
            scores = [decimals(score, 0) for score in (i, ii, iii, iv)]
            values = decimals(theta, 0), between(low, high), one_decimal(modulus)
            rows.append([words[name].format(*celsius), *scores, *values])
    return ["Product", "(i)", "(ii)", "(iii)", "(iv)", *limits], rows


def type316():
    order = ["HEDL2990", "C", "55320", "USS 373"]
    rows = []
    for name, *celsius, tests, i, ii, iii, iv, _, _, _, _ in DESCRIPTIONS.rows:
        if name.startswith("316H"):
            heat = name.split(", ")[1].removeprefix("heat ")
            scores = [decimals(score, 0) for score in (i, ii, iii, iv)]
            rows.append([heat, between(*celsius), str(tests), *scores])
    rows.sort(key=lambda row: order.index(row[0]))
    return ["Heat", "Temperature, °C", "Tests", "(i)", "(ii)", "(iii)", "(iv)"], rows


def tubes():
    """Results for the tubes with all tests, and without those at one temperature."""
    _, _, _, tests, _, ii, iii, _, *theta, _ = next(
        row for row in DESCRIPTIONS.rows if row[0] == "Grade 91, tube"
    )
    sets = [["all three temperatures", tests, ii - iii, *theta]]
    for product, kept, *values in load("stress-exponent/subsets").rows:
        if product == "tube" and kept.startswith("without"):
            sets.append([kept, *values])
    return ["Tubes", "Tests", "(ii) minus (iii)", r"$\strengthdrop$, kJ/mol", "95 % range"], [
        [kept, str(tests), decimals(apart, 0), decimals(theta, 0), between(low, high)]
        for kept, tests, apart, theta, low, high in sets
    ]


def activation_energies():
    words = {"pipe": "Pipe", "tube": "Tubes", "plate": "Plates"}
    return ["Product", r"$\QD$ for $\baseexponent=3$, kJ/mol", "95 % range"], [
        [words[product], decimals(energy, 0), between(low, high)]
        for product, energy, low, high, *_ in load("stress-exponent/activation-energies").rows
    ]


def strains():
    exponents = [r"$\rapidexponent$, 665 °C", "Difference", r"$\rapidexponent$, 700 °C"]
    rows = []
    for name, n, error, apart, *second, both in load("stress-exponent/strain-choices").rows:
        words = name.removeprefix("strains of ")
        values = with_error(n, error), one_decimal(apart)
        rows.append([words, *values, with_error(*second[:2]), *map(one_decimal, (second[2], both))])
    return [r"Strains used for $\rapidexponent$", *exponents, "Difference", "Both"], rows


def two_strengths():
    """Exponent against the stress, one column for each factor S."""
    table = load("stress-exponent/two-strengths")
    words = {
        "n for S = 100": "$S=100$",
        "n for S = 1000": "$S=10^3$",
        "n for S = 10000": "$S=10^4$",
    }
    return [r"$\sigma/s_{\mathrm m}$", *(words[c] for c in list(table.columns)[1:])], [
        [f"{stress:g}", *(decimals(n, 1) for n in exponents)] for stress, *exponents in table.rows
    ]


# --- time of crack growth: pages early-creep, life-tests, one-step-bound and stepwise-bound


def formula_at_tip():
    words = {"sin(θ/2)": r"$\sin(\vartheta/2)$", "sin θ": r"$\sin\vartheta$"}
    head = ["$n$", "Stress on the rim", r"Greatest computed $\Ct$ over the formula"]
    return [*head, r"Needed $\tred\,\Cstar/\releaserate$"], [
        [f"{n:g}", words[stress], *map(decimals, values)]
        for n, stress, *values in load("crack-life-bound/formula-at-tip").rows
    ]


def early_plate():
    least = ["Least time, steady creep", "Life with early creep"]
    early = [r"Least time, $\tred$ by [[:e6]]", r"Least time, shortest $\tred$"]
    return [r"$\tred$ at the start", *least, *early], [
        [f"{late:g}", *map(decimals, times)]
        for n, late, *times in load("crack-life-bound/early-creep-plate").rows
        if n == 5
    ]


def hours(time):
    """Two digits, never rounded up."""
    time = float(down(time, 2))
    return thousands(time) if time > 1 else power_of_ten(time, 1)


def early_pipe():
    words = [
        "From ductility, plane strain",
        "From ductility, plane stress",
        "Upper line of long tests ([[@mehmanparast-2016]])",
    ]
    table = load("crack-life-bound/early-creep-pipe")
    late = f"{rounded(table.records()[0]['redistribution time'], '.3g'):,.0f}".replace(",", r"\,")
    early = [rf"Early creep, $\tred={late}$" + "\u00a0h", r"Early creep, twice this $\tred$"]
    head = ["Growth law", r"$\growthfactor$", r"$\growthexponent$", "Steady creep, h", *early]
    return head, [
        [label, f"{constant:.4g}", f"{q:g}", *map(hours, times)]
        for label, (_, constant, q, _, *times) in zip(words, table.rows, strict=True)
    ]


def energy_balance():
    found = {}
    for name, tips, n, elements, low, high, *_ in load("crack-life-bound/several-cracks").rows:
        if elements == 100:
            found.setdefault((name, str(tips)), {})[n] = between(low, high, 2)
    return ["Cracks", "Tips", "$b$ for $n=3$", "$b$ for $n=10$"], [
        [*cracked, b[3], b[10]] for cracked, b in found.items()
    ]


def plate_files():
    head = ["$n$", "Files (crack lengths)", "Least time", "Life", "Least time/life"]
    return head, [
        [f"{n:g}", str(lengths), down(least), decimals(life, 4), decimals(ratio)]
        for n, lengths, least, life, ratio, *_ in load("crack-life-bound/least-time-plate").rows
    ]


def pipe():
    """Input and result of the example: grown areas, creep powers (the lower value of the first file
    and the upper values of the others), D, q and the length of the fronts. The steps are calculated
    from the numbers that the page prints."""
    rows = load("crack-life-bound/least-time-pipe").rows
    (growth, q, front, *_), *_ = load("crack-life-bound/least-time-pipe-law").rows
    areas = [rounded(area, ".6g") for _, area, *_ in rows]
    (_, _, first, *_), *grown = rows
    powers = [down(first, 5), *(up(power, 5) for _, _, _, power, *_ in grown)]
    return areas, powers, f"{growth:.4g}", f"{q:g}", f"{front:.5g}"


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


def sum_rule():
    """Sum of the exponents of the simulation: from single quantities, and from all together."""
    change = 1.5  # factor of the stress and of the lengths in the second test
    _, *cases = list(load("creep-exponent/sum-rule").columns)
    _, *total = load("creep-exponent/sum-rule").rows[-1]
    rows = [
        (name.capitalize(), *v)
        for name, *v in zip(cases[::2], total[::2], total[1::2], strict=True)
    ]
    rows += [
        (
            f"{name.capitalize()}, all quantities together",
            log(ratio) / log(change),
            e / ratio / log(change),
        )
        for name, ratio, e in load("creep-exponent/together").rows
    ]
    return ["Case", "Sum ± one standard error", "(Sum − 3)/(standard error)"], [
        [name, with_error(v, e, 2), decimals((v - 3) / e, 1)] for name, v, e in rows
    ]


def main():
    numbers = {
        "random-fields": random_fields(),
        "cracks-antiplane": cracks("antiplane-crack"),
        "cracks-opening": cracks("opening-crack"),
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
        "sum-rule": sum_rule(),
    }
    tables = {name: {"head": head, "rows": rows} for name, (head, rows) in numbers.items()}
    head, rows = pipe_input()
    tables["pipe-input"] = {"text": True, "head": head, "rows": rows}
    lines = (f"{json.dumps(k)}:{json.dumps(t, ensure_ascii=False)}" for k, t in tables.items())
    text = '{"tables":{\n' + ",\n".join(lines) + "\n}}\n"
    (HERE / "tables.json").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
