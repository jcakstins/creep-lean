"""Build the working outline of the journal version: its figures, its tables and the Word file.

    cd series/papers/part-1-elastic-follow-up/numerics
    PYTHONPATH=../paper uv run --locked --group paper --with python-docx==1.2.0 \\
        python ../../../journal/part-1/build.py

It needs pandoc 3.1.3 or later. The words are in outline.md. Everything else comes from the
technical paper in papers/part-1-elastic-follow-up: the equations from its sections, the numbers
and the tables from its results.json, and three of the five figures from its own drawing code. The
build stops if a number of the outline does not stand in the printed text of that paper as well.
Figures 4 and 5 are new. The curves of Figure 4 are computed here with the numerical package of the
paper, and Figure 5 plots results that the paper gives in a table.

The Word file is a file to start from. Write in a copy of it: a new build replaces it.
"""

from __future__ import annotations

import csv
import json
import math
import re
import subprocess
import tempfile
from dataclasses import replace
from pathlib import Path

import docx
import numpy as np
from docx.enum.style import WD_STYLE_TYPE
from docx.oxml import OxmlElement
from docx.oxml.ns import qn
from docx.shared import Cm, Pt, RGBColor
from paperkit import KIT, Context, hours, load, percent_less, percent_more, sig
from tabard.blocks import Equation

import figures
import schematic
import tables
from numbered import Numbered
from part1 import Ductility, simulate_dwell, type_316h
from sections import claims, model

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1] / "papers" / "part-1-elastic-follow-up"
ARTWORK = HERE / "artwork"

FULL_LAW = "full law, primary creep restarted"
CHOICE = dict(start_stress=300.0, hours=1500.0, follow_up=3.0)  # the dwell of Figure 4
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
    """Every number that the outline prints, by the name it has there."""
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
    growth = results["follow_up_scan"]["proportional_growth"]["primary_creep_restarted"]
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
        "cases": str(cases),
        "cases_once": str(cases - repeated["cases"]),
        "twice": str(repeated["cases"]),
        "norton_cases": str(bound_cases["Norton creep"]["cases"]),
        "closest": sig(max(row["largest_damage_over_bound"] for row in variants), 2),
        "excess_z1": percent_more(tables.largest_ratio(base, follow_up=1.0)),
        "excess_z3": percent_more(tables.largest_ratio(base, follow_up=3.0)),
        "excess_modified": percent_more(
            named["cast BQ, stress-modified, shelved"]["largest_worst_over_fastest"]
        ),
        "ratio_m4": f"{steepest['largest_worst_over_fastest']:.2f}",
        "slower_wins": str(sum(row["worst_over_fastest"] > 1 + 1e-9 for row in base)),
        "base_cases": str(len(base)),
        "tests": str(len(tests)),
        "tests_within": str(len(tests) - 1),
        "follow_up_tests": str(len(with_follow_up)),
        "miss": str(math.ceil(misses[-2])),
        "worst_miss": f"{misses[-1]:.0f}",
        "z_low": f"{min(row['follow_up'] for row in with_follow_up):g}",
        "z_high": f"{max(row['follow_up'] for row in with_follow_up):g}",
        "high_low": f"{min(high):.0f}",
        "high_high": f"{max(high):.0f}",
        "tests_below": str(sum(ratio < curve["worst_relaxation_ratio"] for ratio in ratios)),
        "z_above": str(growth["above_proportional"]),
        "z_cases": str(growth["cases"]),
        "z_range": percent_more(growth["largest_growth_over_proportional_in_the_range"]),
        "ratio_low": f"{min(ratios):.2f}",
        "ratio_high": f"{max(ratios):.2f}",
    }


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
    """The numbers that the printed text of the technical paper does not have. Its count of cases
    is corrected here for dwells that it counts twice."""
    printed = (PAPER / "printed.md").read_text(encoding="utf-8")
    return [
        f"{name} = {value}"
        for name, value in values.items()
        if name not in ("cases_once", "twice")
        and not re.search(rf"(?<![\d.]){re.escape(value)}(?![\d]|\.\d)", printed)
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
        re.sub(r"(\\text\{[^}]*?)\s+\}", r"\1}", tex).replace(r"\overset{\cdot}", r"\dot")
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


def creep_law_choice(results: dict):
    """Damage of one dwell against the creep rate for four ductility models, for Norton creep and
    for the creep law with primary creep, with the curves as rows for a data file."""
    base = type_316h.ductility()
    shelves = type_316h.cast_bq_rate_ductility()
    modified = replace(
        type_316h.cast_bq_stress_modified_ductility(550),
        lower_shelf=shelves.lower_shelf,
        upper_shelf=shelves.upper_shelf,
    )
    models = {
        "constant ductility": (Ductility.constant(base.lower_shelf), figures.MUTED, "--"),
        "increases with strain rate, $n_1$ = 0.28": (base.without_shelves(), figures.ACCENT, "-"),
        "stress-modified, cast BQ, with shelves": (modified, figures.RAMP[0], "-."),
        r"time fraction, rupture time $\propto 1/\sigma$": (
            Ductility(1.0, 1.0, 1.0),
            figures.INK,
            ":",
        ),
    }
    laws = {
        "(a) Norton creep": type_316h.secondary_creep_law(550),
        "(b) With primary creep": type_316h.creep_law(550),
    }
    factors = np.logspace(-2, 2, 81)
    band = results["creep_scatter"]["creep_rate_factors"]
    worst = results["master_curve"]["worst_relaxation_ratio"]
    fig, panels = figures._figure(0.52, 1, 2, sharey=True)
    rows = []
    for ax, (title, law) in zip(panels, laws.items(), strict=True):
        ax.axvspan(band[0], band[-1], color=figures.BAND, linewidth=0)
        for name, (ductility, colour, style) in models.items():
            material = replace(type_316h.material(550), creep=law, ductility=ductility)
            dwells = [simulate_dwell(material.with_creep_scaled(f), **CHOICE) for f in factors]
            damage = np.array([dwell.total_damage for dwell in dwells])
            top = int(damage.argmax())
            place = {"constant ductility": top == len(factors) - 1}.get(
                name, top == 0 if name.startswith("time") else 0 < top < len(factors) - 1
            )
            assert place, f"the text says where the maximum is: {title}, {name}"
            inside = band[0] < factors[top] < band[-1]
            assert inside == (title.startswith("(b)") and name.startswith("stress")), "so the text"
            if ductility == base.without_shelves():
                at_rule = abs(dwells[top].end_stress / CHOICE["start_stress"] - worst) < 0.01
                assert at_rule == title.startswith("(a)"), "with primary creep the rule fails"
            relative = damage / damage[top]
            line = dict(color=colour, linestyle=style, linewidth=figures.LINE)
            ax.plot(factors, relative, label=name, **line)
            ax.plot(factors[top], 1.0, "o", color=colour, markersize=5, clip_on=False, zorder=5)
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
    handles, labels = panels[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="outside upper center", ncols=2, frameon=False)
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
            dict(markerfacecolor="white", markeredgecolor=figures.CONTEXT, markeredgewidth=1.0),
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
        schematic.follow_up(KIT),
        figures.master_curve(results),
        figures.exponent_map(results),
        choice,
        relaxation_tests(results),
    )
    for number, fig in enumerate(drawn, 1):
        fig.savefig(ARTWORK / f"fig-{number}.pdf", metadata={"CreationDate": None})
        fig.savefig(ARTWORK / f"fig-{number}.png", dpi=300)
    with (ARTWORK / "fig-4.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(
            ("panel", "ductility", "creep_rate_factor", "damage_over_largest", "end_stress_MPa")
        )
        writer.writerows(rows)


# ------------------------------------------------------------------------------- the Word file


def fill(text: str, paper: Context) -> str:
    """The outline with its numbers, equations and tables in place of their names."""
    blocks = [*model.section(paper), *claims.section(paper)]
    formulas = {block.label: block.source for block in blocks if isinstance(block, Equation)}
    order = re.findall(r"^\{\{(eq:[\w-]+)\}\}$", text, re.M)
    taken = [label for label in order if label not in PLAIN]
    tex = dict(zip(taken, to_tex([formulas[label] for label in taken]).values(), strict=True))
    tex |= PLAIN
    values = numbers(paper.results)
    if missing := not_in_the_paper(values):
        raise SystemExit("not in the technical paper: " + "; ".join(missing))
    for place, label in enumerate(order, 1):
        values[label.replace("eq:", "ref:")] = str(place)
        values[label] = f"|  |  |\n|:{'-' * 90}:|{'-' * 9}:|\n| $${tex[label]}$$ | ({place}) |"
    values["table:material"] = material_table(paper.results)
    bound = tables.bound(paper.results)
    values["table:bound"] = pipe_table(list(bound.columns), list(bound.rows), (16,) * 6)
    values["table:ductility"] = ductility_table(paper.results)
    notes = re.findall(r"^> \*\*¶ (?!0|8)[^(]*\((\d+) words", text, re.M)
    values["words"] = hours(sum(map(int, notes)))
    used = set(re.findall(r"\{\{([\w:-]+)\}\}", text))
    if used != set(values):
        raise SystemExit(f"unknown: {used - set(values)}; not used: {set(values) - used}")
    filled = re.sub(r"\{\{([\w:-]+)\}\}", lambda name: values[name[1]], text)
    # Some programs show a star alone in an exponent as an error. As text they all show it.
    filled = re.sub(r"x\^(\{\\ast\}|\{\*\}|\\ast|\*)", r"x^{\\text{*}}", filled)
    # After every note on a paragraph comes the place where the paragraph goes.
    return re.sub(
        r"^(> \*\*¶ ([\d.]+\d).*(?:\n>.*)*)",
        r'\1\n\n::: {custom-style="To write"}\n[Paragraph \2, to be written]\n:::',
        filled,
        flags=re.M,
    )


def look(path: Path) -> None:
    """Write the document whose styles pandoc takes: a plain manuscript with shaded notes."""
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
    write = document.styles.add_style("To write", WD_STYLE_TYPE.PARAGRAPH)
    styles = {style.style_id: style for style in document.styles}
    write.base_style = styles["BodyText"]
    sizes = {"Normal": 12, "BodyText": 12, "FirstParagraph": 12, "Compact": 10, "BlockText": 9.5}
    sizes |= {"Title": 18, "Subtitle": 11, "Heading1": 14, "Heading2": 12, "ImageCaption": 10}
    sizes |= {"Bibliography": 11, write.style_id: 12}
    for name, size in sizes.items():
        font = styles[name].font
        font.name = "Arial" if name == "BlockText" else "Times New Roman"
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
    write.font.color.rgb = RGBColor(0xA0, 0x30, 0x20)
    write.paragraph_format.space_after = Pt(14)
    note = styles["BlockText"]
    note.paragraph_format.left_indent = note.paragraph_format.right_indent = Cm(0.2)
    note.paragraph_format.space_before = note.paragraph_format.space_after = Pt(9)
    properties = note.element.get_or_add_pPr()
    properties.insert_element_before(OxmlElement("w:contextualSpacing"), "w:jc", "w:rPr")
    shade = OxmlElement("w:shd")
    for key, value in (("val", "clear"), ("color", "auto"), ("fill", "E6ECF5")):
        shade.set(qn(f"w:{key}"), value)
    properties.insert_element_before(shade, "w:tabs", "w:spacing", "w:ind")
    document.save(path)


def main() -> None:
    paper_sources = load(PAPER, checked=False)
    paper = Context(paper_sources, Numbered(paper_sources.statements))
    assert paper.results == json.loads((PAPER / "paper" / "results.json").read_text())
    draw(paper.results)
    text = fill((HERE / "outline.md").read_text(encoding="utf-8"), paper)
    with tempfile.TemporaryDirectory() as folder:
        styles = Path(folder) / "styles.docx"
        look(styles)
        subprocess.run(
            [
                "pandoc",
                "--from=markdown",
                "--citeproc",
                f"--bibliography={PAPER / 'paper' / 'refs.bib'}",
                f"--reference-doc={styles}",
                "--columns=1",
                f"--output={HERE / 'outline.docx'}",
            ],
            input=text,
            text=True,
            cwd=HERE,
            check=True,
        )
    print(f"wrote {HERE / 'outline.docx'} and five figures in {ARTWORK}")


if __name__ == "__main__":
    main()
