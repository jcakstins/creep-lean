"""Build the draft of the journal version: its figures and tables, its Word files and its PDF.

    cd series/papers/part-1-elastic-follow-up/numerics
    PYTHONPATH=../paper uv run --locked --group paper --with python-docx==1.2.0 \\
        --with typst==0.15.2 python ../../../journal/part-1/build.py

It needs pandoc 3.1.3 or later. The words are in draft.md and checklist.md. Everything else comes
from the technical paper in papers/part-1-elastic-follow-up: the equations from its sections, the
numbers and the tables from its results.json, and three of the five figures from its own drawing
code. The build stops if a number does not stand in the printed text of that paper as well, except
for the few that NEW names. Figures 4 and 5 are new. The curves of Figure 4 are computed here with
the numerical package of the paper, and Figure 5 plots results that the paper gives in a table.

A remark to the author stands in draft.md as {>>remark<<}. It becomes a comment in the margin of
the Word file, and draft.pdf leaves it out.

The Word file is a file to start from. Edit a copy of it: a new build replaces it.
"""

from __future__ import annotations

import csv
import json
import math
import re
import subprocess
import tempfile
from dataclasses import replace
from itertools import combinations, count
from pathlib import Path

import docx
import numpy as np
import typst
from docx.oxml.ns import qn
from docx.shared import Cm, Pt, RGBColor
from paperkit import Context, hours, load, percent_less, percent_more, sig
from tabard.blocks import Equation

import figures
import looks
import tables
from numbered import Numbered
from part1 import Ductility, simulate_dwell, type_316h
from sections import claims, model

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1] / "papers" / "part-1-elastic-follow-up"
ARTWORK = HERE / "artwork"

FULL_LAW = "full law, primary creep restarted"
CHOICE = dict(start_stress=300.0, hours=1500.0, follow_up=3.0)  # the dwell of Figure 4
# Numbers that the technical paper does not have. It counts 27 of the 729 cases twice.
NEW = ("cases_once", "band_excess", "band_lowest", "flat", "z_above", "z_cases")
MATERIAL = ("Creep law at 550 °C", "Moduli", "Creep ductility, mean", "Creep-rate factor")
# What a table says in place of a reference to an equation that this document does not have.
ELSEWHERE = {"@eq:rccmr": "the RCC-MR law (Supplementary Material, Appendix B)"}
# Two equations that the technical paper writes for a general creep law, here with the strain rate.
PLAIN = {
    "eq:relax": r"\frac{d\sigma}{dt} = - \frac{E}{Z}\,\dot{\varepsilon}_c, "
    r"\quad \sigma(0) = \sigma_0",
    "eq:damage": r"d_c = \int_0^T \frac{\dot{\varepsilon}_c}"
    r"{\varepsilon_f(\dot{\varepsilon}_c, \sigma)}\, dt",
}


# ---------------------------------------------------------------------------------- numbers


def numbers(results: dict) -> dict[str, str]:
    """Every number that the draft and the checklist print, by the name it has there."""
    curve = results["master_curve"]
    bound_cases = curve["bound"]["summary"]
    variants = results["ductility_ranges"]["variants"]
    named = {row["constant"]: row for row in variants}
    cases = sum(row["cases"] for row in (*bound_cases.values(), *variants))
    repeated = named["published curve"]  # these dwells are among those of the full law restarted
    assert (
        repeated["largest_damage_over_bound"] == bound_cases[FULL_LAW]["largest_damage_over_bound"]
    )
    assert more_follow_up_can_give_less_damage()
    rows = tables.bound_rows(results, model=FULL_LAW, follow_up=3.0, dwell=1500.0)
    below = [row["bound"] / row["lower_shelf_estimate"] for row in rows]
    over = [row["bound"] / row["mean_law_damage"] for row in rows]
    base = tables.scatter_rows(results, "primary creep restarted")
    lines = results["ductility_ranges"]["exponent_map"]
    middle = next(
        line
        for line in lines["lines"]
        if line["creep_exponent"] == curve["creep_exponent"] and line["stress_exponent"] == 0
    )

    def worst_at(exponent: float) -> str:
        place = min(
            range(len(lines["rate_exponent"])),
            key=lambda i: abs(lines["rate_exponent"][i] - exponent),
        )
        assert math.isclose(lines["rate_exponent"][place], exponent), "not on the stored map"
        return sig(middle["worst_relaxation_ratio"][place], 2)

    with_follow_up = results["follow_up_tests"]["rows"]
    tests = results["relaxation_tests"]["rows"] + with_follow_up
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in tests)
    high = [row["secondary_creep_only_end_stress"] - row["measured_end_stress"] for row in tests]
    ratios = [row["measured_end_stress"] / row["start_stress"] for row in tests]
    modified_worst = named["cast BQ, stress-modified"]["worst_relaxation_ratio"]
    assert max(ratios) < modified_worst, "the text says that all tests are below it"
    steepest = next(
        row for row in variants if (row["constant"], row["value"]) == ("stress exponent", 4)
    )
    ratio = "largest_worst_over_fastest"
    rate_exponents = [row[ratio] for row in variants if row["constant"] == "rate exponent"]
    assert len(results["creep_scatter"]["creep_rate_factors"]) == 7, "the text says seven"
    growth = growth_without_load(results["follow_up_scan"])
    return {
        "x_star": f"{curve['worst_relaxation_ratio']:.3f}",
        "x_star_2": sig(curve["worst_relaxation_ratio"], 2),
        "x_star_half": worst_at(0.5),
        "x_star_diffusion": worst_at(0.88),
        "x_star_modified": sig(modified_worst, 2),
        "kappa": f"{curve['peak']:.3f}",
        "plateau_low": f"{curve['plateau'][0]:.2f}",
        "plateau_high": f"{curve['plateau'][1]:.2f}",
        "norton_points": str(len(curve["norton_points"])),
        "norton_gap": sig(curve["largest_gap_from_curve"] * 1e9, 1),
        "useful_dwell": hours(float(sig(named["published curve"]["longest_useful_dwell"], 2))),
        "below_low": percent_less(max(below)),
        "below_high": percent_less(min(below)),
        "over_low": sig(min(over), 2),
        "over_high": sig(max(over), 2),
        "cases_once": str(cases - repeated["cases"]),
        "norton_cases": str(bound_cases["Norton creep"]["cases"]),
        "closest_base": sig(
            max(row["largest_damage_over_bound"] for row in bound_cases.values()), 2
        ),
        "closest": sig(max(row["largest_damage_over_bound"] for row in variants), 2),
        "excess_z1": percent_more(tables.largest_ratio(base, follow_up=1.0)),
        "excess_z3": percent_more(tables.largest_ratio(base, follow_up=3.0)),
        "excess_modified": percent_more(
            named["cast BQ, stress-modified, shelved"]["largest_worst_over_fastest"]
        ),
        "ratio_m4": f"{steepest['largest_worst_over_fastest']:.2f}",
        "ratio_base": f"{repeated['largest_worst_over_fastest']:.2f}",
        "ratio_n085": f"{max(rate_exponents):.2f}",
        "ratio_shelved": f"{named['cast BQ, stress-modified, shelved'][ratio]:.2f}",
        "ratio_bare": sig(named["cast BQ, stress-modified"][ratio], 2),
        "slower_wins": str(sum(row["worst_over_fastest"] > 1 + 1e-9 for row in base)),
        "base_cases": str(len(base)),
        "tests": str(len(tests)),
        "tests_fixed": str(len(tests) - len(with_follow_up)),
        "tests_within": str(len(tests) - 1),
        "follow_up_tests": str(len(with_follow_up)),
        "miss": str(math.ceil(misses[-2])),
        "worst_miss": f"{misses[-1]:.0f}",
        "z_low": f"{min(row['follow_up'] for row in with_follow_up):g}",
        "z_high": f"{max(row['follow_up'] for row in with_follow_up):g}",
        "high_low": f"{min(high):.0f}",
        "high_high": f"{max(high):.0f}",
        "tests_below": str(sum(ratio < curve["worst_relaxation_ratio"] for ratio in ratios)),
        "z_above": str(sum(ratio > 1 + 1e-9 for ratio in growth)),
        "z_cases": str(len(growth)),
        "z_range": percent_more(max(growth)),
        "ratio_low": f"{min(ratios):.2f}",
        "ratio_high": f"{max(ratios):.2f}",
    }


def growth_without_load(scan: dict) -> list[float]:
    """The largest (growth in damage) / (growth in follow-up factor) between two finite factors, for
    each dwell without a primary load in which primary creep is restarted. The technical paper
    counts the dwells with a primary load too."""
    factors = [factor for factor in scan["follow_ups"] if factor != "inf"]
    pairs = list(combinations(range(len(factors)), 2))
    return [
        max(
            row["damage"][later] / row["damage"][earlier] * factors[earlier] / factors[later]
            for earlier, later in pairs
        )
        for row in scan["rows"]
        if row["primary_stress"] == 0 and row["prior_creep_strain"] == 0
    ]


def more_follow_up_can_give_less_damage() -> bool:
    """Whether a larger follow-up factor gives less damage in one Norton dwell with a held tensile
    mean stress, as the checklist says. The ductility has the factor exp(-a sigma_0 / sigma)."""
    creep, rate, held = 8.2, 0.28, 2.0

    def damage(follow_up: float) -> float:
        end = (1 + (0.15 ** (1 - creep) - 1) / follow_up) ** (-1 / (creep - 1))
        stress = np.linspace(end, 1.0, 20001)
        return follow_up * np.trapezoid(stress ** (-creep * rate) * np.exp(held / stress), stress)

    return damage(1) > 2 * damage(3) > 2 * damage(10)


def not_in_the_paper(values: dict[str, str]) -> list[str]:
    """The numbers that the printed text of the technical paper does not have, without NEW."""
    printed = (PAPER / "printed.md").read_text(encoding="utf-8")
    return [
        f"{name} = {value}"
        for name, value in values.items()
        if name not in NEW and not re.search(rf"(?<![\d.]){re.escape(value)}(?![\d]|\.\d)", printed)
    ]


# ---------------------------------------------------------------------- equations and tables


def to_tex(formulas: list[str]) -> dict[str, str]:
    """Each formula of the paper, which is written for Typst, as TeX, which Word can take."""
    made = subprocess.run(
        ["pandoc", "--from=typst", "--to=markdown", "--wrap=none"],
        input="\n\n".join(f"$ {formula} $" for formula in formulas),
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    found = [piece.strip() for piece in re.findall(r"\$\$(.+?)\$\$", made, re.S)]
    assert len(found) == len(formulas), "pandoc read every formula"
    tidy = [
        re.sub(r"(\\text\{[^}]*?)\s+\}", r"\1}", tex)
        .replace(r"\overset{\cdot}", r"\dot")
        .replace(r"\underset{¯}", r"\overline")  # pandoc reads the bar of Typst as one below
        for tex in found
    ]
    return dict(zip(formulas, tidy, strict=True))


def pipe_table(columns: list[str], rows: list[tuple], widths: tuple[int, ...]) -> str:
    """A table for pandoc. Cells of the paper's tables keep their formulas, which become TeX."""
    formulas = [
        run.text for row in rows for cell in row for run in getattr(cell, "runs", ()) if run.math
    ]
    tex = to_tex(list(dict.fromkeys(formulas))) if formulas else {}

    def words(cell: str) -> str:
        runs = getattr(cell, "runs", None)
        if not runs:
            return str(cell)
        return "".join(
            f"${tex[run.text]}$"
            if run.math
            else ELSEWHERE[run.text]
            if run.text[0] == "@"
            else run.text
            for run in runs
        )

    rule = "|" + "|".join(":" + "-" * width for width in widths) + "|"
    lines = ["| " + " | ".join(map(words, row)) + " |" for row in (columns, *rows)]
    return "\n".join([lines[0], rule, *lines[1:]])


def material_table(results: dict) -> str:
    """The rows of the paper's table on the material. The captions give the loading conditions."""
    table = tables.material(results)
    kept = [row for row in table.rows if row[0] in MATERIAL]
    assert len(kept) == len(MATERIAL), "the table of the paper has these rows"
    return pipe_table(list(table.columns), kept, (18, 45, 45))


def ductility_table(results: dict) -> str:
    """A selection from the two sensitivity tables of the technical paper."""
    varied = tables.ductility_ranges(results)
    columns = ["Ductility", "x*", "κ", "Damage ÷ bound", "Largest ÷ highest rate"]
    keep = [varied.columns.index(name) for name in columns]
    by_name = {str(row[0]): tuple(row[place] for place in keep) for row in varied.rows}
    chosen = ("Base curve", "n_1 = 0.1", "n_1 = 0.5", "n_1 = 0.85", "m_1 = 1", "m_1 = 4")
    chosen += ("epsilon_L = 0.9 %", "epsilon_L = 5 %", "No epsilon_U")
    fits = {
        "cast BQ, rate only": "Cast BQ, strain rate only",
        "cast BQ, stress-modified, shelved": "Cast BQ, stress-modified, shelves added",
    }
    named = {row["constant"]: row for row in results["ductility_ranges"]["variants"]}
    published = [
        (
            label,
            f"{named[key]['worst_relaxation_ratio']:.3f}",
            f"{named[key]['peak']:.3f}",
            f"{named[key]['largest_damage_over_bound']:.2f}",
            f"{named[key]['largest_worst_over_fastest']:.2f}",
        )
        for key, label in fits.items()
    ]
    heads = ["Ductility", r"$x^*$", r"$\kappa$", *columns[3:]]
    return pipe_table(heads, [by_name[name] for name in chosen] + published, (40, 12, 12, 18, 24))


# ---------------------------------------------------------------------------------- figures


def ductility_models() -> dict[str, Ductility]:
    """The four ductility models of Figure 4."""
    base = type_316h.ductility()
    shelves = type_316h.cast_bq_rate_ductility()
    modified = replace(
        type_316h.cast_bq_stress_modified_ductility(550),
        lower_shelf=shelves.lower_shelf,
        upper_shelf=shelves.upper_shelf,
    )
    return {
        "constant ductility": Ductility.constant(base.lower_shelf),
        "increases with strain rate, $n_1$ = 0.28": base.without_shelves(),
        "stress-modified, cast BQ, with shelves": modified,
        r"time fraction, rupture time $\propto 1/\sigma$": Ductility(1.0, 1.0, 1.0),
    }


def dwells_of_choice(creep, ductility: Ductility, factors: np.ndarray) -> list:
    """The dwell of Figure 4 for each creep-rate factor."""
    material = replace(type_316h.material(550), creep=creep, ductility=ductility)
    return [simulate_dwell(material.with_creep_scaled(f), **CHOICE) for f in factors]


def choice_in_the_band(results: dict) -> dict[str, str]:
    """What Section 4.3 says on the dwell of Figure 4 with primary creep: by how much the greatest
    damage in the scatter band exceeds that for its highest creep rate, and how flat a curve is."""
    ends = results["creep_scatter"]["creep_rate_factors"]
    band = np.geomspace(ends[0], ends[-1], 81)
    creep = type_316h.creep_law(550)
    constant, rising, modified, time_fraction = (
        np.array([dwell.total_damage for dwell in dwells_of_choice(creep, ductility, band)])
        for ductility in ductility_models().values()
    )
    assert constant.argmax() == len(band) - 1 and time_fraction.argmax() == 0
    assert 0 < modified.argmax() < len(band) - 1
    assert rising.max() / rising[-1] < 1.001, "almost independent of the creep rate"
    above = dwells_of_choice(
        creep, type_316h.ductility().without_shelves(), np.geomspace(1, 100, 81)
    )
    damage = [dwell.total_damage for dwell in above]
    return {
        "band_excess": percent_more(modified.max() / modified[-1]),
        "band_lowest": percent_less(rising[0] / rising.max()),
        "flat": str(math.ceil(100 * (1 - min(damage) / max(damage)))),
    }


def creep_law_choice(results: dict):
    """Damage of one dwell against the creep rate for four ductility models, for Norton creep and
    for the creep law with primary creep, with the curves as rows for a data file."""
    laws = {
        "(a) Norton creep": type_316h.secondary_creep_law(550),
        "(b) With primary creep": type_316h.creep_law(550),
    }
    factors = np.logspace(-2, 2, 81)
    band = results["creep_scatter"]["creep_rate_factors"]
    exponents = {row["constant"]: row for row in results["ductility_ranges"]["variants"]}
    rules = {
        "increases": exponents["published curve"]["worst_relaxation_ratio"],
        "stress-modified": exponents["cast BQ, stress-modified"]["worst_relaxation_ratio"],
    }
    fig, panels = figures._figure(0.52, 1, 2, sharey=True)
    rows = []
    for ax, (title, law) in zip(panels, laws.items(), strict=True):
        ax.axvspan(band[0], band[-1], **looks.BAND)
        for (name, ductility), look in zip(ductility_models().items(), looks.MODELS, strict=True):
            dwells = dwells_of_choice(law, ductility, factors)
            damage = np.array([dwell.total_damage for dwell in dwells])
            top = int(damage.argmax())
            place = {"constant ductility": top == len(factors) - 1}.get(
                name, top == 0 if name.startswith("time") else 0 < top < len(factors) - 1
            )
            assert place, f"the text says where the maximum is: {title}, {name}"
            if rule := rules.get(name.split()[0].rstrip(",")):
                distance = dwells[top].end_stress / CHOICE["start_stress"] - rule
                covered = title.startswith("(a)") and name.startswith("increases")
                assert abs(distance) < 0.01 if covered else distance < -0.05, "so the text"
            relative = damage / damage[top]
            ax.plot(
                factors,
                relative,
                label=name,
                linewidth=figures.LINE,
                markevery=[top],
                markersize=6,
                markeredgecolor="white",
                markeredgewidth=0.6,
                clip_on=False,
                **look,
            )
            rows += [
                (title, name, f"{f:.6g}", f"{d:.6g}", f"{dwell.end_stress:.6g}")
                for f, d, dwell in zip(factors, relative, dwells, strict=True)
            ]
        ax.set_title(title, loc="left")
        ax.set_xscale("log")
        ax.set_xlim(factors[0], factors[-1])
        ax.set_ylim(0, 1.05)
        figures._decades(ax.xaxis, 1e-2, 1e2)
        ax.set_xlabel("Creep rate ÷ mean creep rate")
    panels[0].set_ylabel("Damage ÷ largest damage")
    fig.get_layout_engine().set(wspace=0.08)
    looks.legend(fig, panels[0].lines, columns=2)
    return fig, rows


def relaxation_tests(results: dict):
    """End stress over start stress in the published relaxation tests, computed against measured."""
    tests = results["relaxation_tests"]["rows"] + results["follow_up_tests"]["rows"]
    fig, ax = figures._figure(1)
    fig.set_size_inches(4.4, 4.4)
    ax.plot([0.3, 1], [0.3, 1], **figures.REFERENCE)
    for key, label, style in (
        (
            "secondary_creep_only_end_stress",
            "secondary creep only",
            dict(markerfacecolor="white", markeredgecolor=figures.MUTED, markeredgewidth=1.0),
        ),
        (
            "model_end_stress",
            "with primary creep",
            dict(markerfacecolor=figures.ACCENT, markeredgecolor="white", markeredgewidth=0.6),
        ),
    ):
        for held, marker in ((True, "o"), (False, "^")):
            chosen = [row for row in tests if (row.get("follow_up", 1.0) == 1.0) == held]
            ax.plot(
                [row["measured_end_stress"] / row["start_stress"] for row in chosen],
                [row[key] / row["start_stress"] for row in chosen],
                linestyle="none",
                marker=marker,
                markersize=6.5,
                label=f"{label}, {'$Z$ = 1' if held else '$Z$ > 1'}",
                **style,
            )
    ax.set_xlim(0.3, 1.03)
    ax.set_ylim(0.3, 1.03)
    ax.set_aspect("equal")
    ax.set_xlabel(r"Measured end stress ÷ start stress, $\sigma_T / \sigma_0$")
    ax.set_ylabel(r"Computed end stress ÷ start stress, $\sigma_T / \sigma_0$")
    ax.legend(loc="lower right", frameon=False)
    return fig


def draw(results: dict) -> None:
    """Write the five figures, as PDF for the journal and as PNG for the Word file."""
    ARTWORK.mkdir(exist_ok=True)
    choice, rows = creep_law_choice(results)
    drawn = (
        looks.follow_up(),
        looks.master_curve(results),
        looks.exponent_map(results),
        choice,
        relaxation_tests(results),
    )
    for number, fig in enumerate(drawn, 1):
        looks.check_without_colour(fig)
        fig.savefig(ARTWORK / f"fig-{number}.pdf", metadata={"CreationDate": None})
        fig.savefig(ARTWORK / f"fig-{number}.png", dpi=300)
    with (ARTWORK / "fig-4.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(
            ("panel", "ductility", "creep_rate_factor", "damage_over_largest", "end_stress_MPa")
        )
        writer.writerows(rows)


# ------------------------------------------------------------------------------- the Word file


def beside_its_number(tex: str, place: int) -> str:
    """A displayed equation for Word: a row of two cells."""
    return f"|  |  |\n|:{'-' * 90}:|{'-' * 9}:|\n| $${tex}$$ | ({place}) |"


def displayed(tex: str, place: int) -> str:
    """A displayed equation for the PDF, where the page counts the equations itself."""
    return f"$${tex}$$"


def fill(texts: list[str], paper: Context, equation=beside_its_number) -> list[str]:
    """The texts with their numbers, equations and tables in place of the names of these."""
    blocks = [*model.section(paper), *claims.section(paper)]
    formulas = {block.label: block.source for block in blocks if isinstance(block, Equation)}
    together = "\n".join(texts)
    order = re.findall(r"^\{\{(eq:[\w-]+)\}\}$", together, re.M)
    taken = [label for label in order if label not in PLAIN]
    tex = dict(zip(taken, to_tex([formulas[label] for label in taken]).values(), strict=True))
    tex |= PLAIN
    values = numbers(paper.results) | choice_in_the_band(paper.results)
    if missing := not_in_the_paper(values):
        raise SystemExit("not in the technical paper: " + "; ".join(missing))
    for place, label in enumerate(order, 1):
        values[label.replace("eq:", "ref:")] = str(place)
        values[label] = equation(tex[label], place)
    values["table:material"] = material_table(paper.results)
    bound = tables.bound(paper.results)
    values["table:bound"] = pipe_table(list(bound.columns), list(bound.rows), (16,) * 6)
    values["table:ductility"] = ductility_table(paper.results)
    used = set(re.findall(r"\{\{([\w:-]+)\}\}", together))
    if used != set(values):
        raise SystemExit(f"unknown: {used - set(values)}; not used: {set(values) - used}")
    filled = [re.sub(r"\{\{([\w:-]+)\}\}", lambda name: values[name[1]], text) for text in texts]
    # Some programs show a star alone in an exponent as an error. As text they all show it.
    return [re.sub(r"x\^(\{\\ast\}|\{\*\}|\\ast|\*)", r"x^{\\text{*}}", text) for text in filled]


def with_comments(text: str) -> str:
    """The text with each {>>remark<<} as a comment that Word shows in the margin."""
    places = count()

    def comment(found: re.Match) -> str:
        mark = f'id="{next(places)}"'
        when = 'author="Claude" date="2026-12-29T00:00:00Z"'
        return f"[{found[1]}]{{.comment-start {mark} {when}}}[]{{.comment-end {mark}}}"

    return re.sub(r"\{>>(.+?)<<\}", comment, text, flags=re.S)


def typeset(text: str) -> None:
    """Write draft.pdf from the words of the Word file, without the remarks."""
    text = re.sub(r"\{>>.+?<<\}", "", text, flags=re.S)
    text = re.sub(r"(artwork/fig-\d)\.png", r"\1.pdf", text)
    text = re.sub(  # pandoc would put the caption of a table below it
        r"^: (\*\*Table \d\.\*\* .+?)\n\n",
        "```{=typst}\n#table-caption[\n```\n\n\\1\n\n```{=typst}\n]\n```\n\n",
        text,
        flags=re.M | re.S,
    )
    source = subprocess.run(
        [
            "pandoc",
            "--from=markdown",
            "--to=typst-citations",
            "--wrap=none",
            f"--template={HERE / 'page.typ'}",
            "--citeproc",
            f"--bibliography={PAPER / 'paper' / 'refs.bib'}",
        ],
        input=text,
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    with tempfile.NamedTemporaryFile("w", suffix=".typ", dir=HERE, encoding="utf-8") as page:
        page.write(source)
        page.flush()
        typst.compile(page.name, output=HERE / "draft.pdf", ignore_system_fonts=True)


def look(path: Path) -> None:
    """Write the document whose styles pandoc takes: a plain manuscript."""
    path.write_bytes(
        subprocess.run(
            ["pandoc", "--print-default-data-file=reference.docx"], capture_output=True, check=True
        ).stdout
    )
    document = docx.Document(path)
    section = document.sections[0]
    section.page_width, section.page_height = Cm(21.0), Cm(29.7)
    section.left_margin = section.right_margin = section.top_margin = section.bottom_margin = Cm(
        2.5
    )
    section.header_distance = section.footer_distance = Cm(1.25)
    section.gutter = Cm(0)
    styles = {style.style_id: style for style in document.styles}
    sizes = {"Normal": 12, "BodyText": 12, "FirstParagraph": 12, "Compact": 10}
    sizes |= {"Title": 18, "Subtitle": 11, "Heading1": 14, "Heading2": 12, "ImageCaption": 10}
    sizes |= {"Bibliography": 11}
    for name, size in sizes.items():
        font = styles[name].font
        font.name = "Times New Roman"
        fonts = styles[name].element.rPr.rFonts
        for theme in ("asciiTheme", "hAnsiTheme", "eastAsiaTheme", "cstheme"):
            fonts.attrib.pop(qn(f"w:{theme}"), None)
        font.size = Pt(size)
        font.color.rgb = RGBColor(0, 0, 0)
    for name in ("Heading1", "Heading2"):
        styles[name].font.bold = True
        spacing = styles[name].paragraph_format
        spacing.space_before, spacing.space_after = Pt(18), Pt(6)
        spacing.keep_with_next = True
    document.save(path)


def main() -> None:
    paper_sources = load(PAPER, checked=False)
    paper = Context(paper_sources, Numbered(paper_sources.statements))
    assert paper.results == json.loads((PAPER / "paper" / "results.json").read_text())
    draw(paper.results)
    names = ("draft", "checklist")
    sources = [(HERE / f"{name}.md").read_text(encoding="utf-8") for name in names]
    texts = fill(sources, paper)
    with tempfile.TemporaryDirectory() as folder:
        styles = Path(folder) / "styles.docx"
        look(styles)
        for name, text in zip(names, texts, strict=True):
            subprocess.run(
                [
                    "pandoc",
                    "--from=markdown",
                    "--citeproc",
                    f"--bibliography={PAPER / 'paper' / 'refs.bib'}",
                    f"--reference-doc={styles}",
                    "--columns=1",
                    f"--output={HERE / name}.docx",
                ],
                input=with_comments(text),
                text=True,
                cwd=HERE,
                check=True,
            )
    typeset(fill(sources, paper, equation=displayed)[0])
    print(f"wrote draft.docx, draft.pdf, checklist.docx and five figures in {HERE}")


if __name__ == "__main__":
    main()
