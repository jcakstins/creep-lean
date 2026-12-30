"""What the article takes from Part I: its numbers, three of its four tables and its five drawings.

Figures 4 and 5 are new. The curves of Figure 4 are computed here with the numerical package of the
paper, and Figure 5 plots results that the paper gives in a table.
"""

from __future__ import annotations

import math
from dataclasses import replace

import numpy as np
from articlekit import pipe_table
from paperkit import KIT, Context, hours, percent_less, percent_more, sig

import figures as drawings
import schematic
import tables as paper_tables
from part1 import Ductility, simulate_dwell, type_316h

FULL_LAW = "full law, primary creep restarted"
CHOICE = dict(start_stress=300.0, hours=1500.0, follow_up=3.0)  # the dwell of Figure 4
# The looks of the four ductility models there. Dashes and markers tell them apart without colour.
MODELS = (
    dict(color=drawings.MUTED, linestyle="--", marker="s"),
    dict(color=drawings.ACCENT, linestyle="-", marker="o"),
    dict(color=drawings.RAMP[3], linestyle="-.", marker="D"),
    dict(color=drawings.INK, linestyle=":", marker="^"),
)
NEW = {
    "band_excess": "computed here for the dwell of Figure 4",
    "band_lowest": "computed here for the dwell of Figure 4",
    "flat": "computed here for the dwell of Figure 4",
}
MATERIAL = ("Creep law at 550 °C", "Moduli", "Creep ductility, mean", "Creep-rate factor")
# What a table says in place of a reference to an equation that this document does not have.
ELSEWHERE = {"@eq:rccmr": "the RCC-MR law (Supplementary Material, Appendix B)"}
# Two equations that the technical paper writes for a general creep law, here with the strain rate.
EQUATIONS = {
    "eq:relax": r"\frac{d\sigma}{dt} = - \frac{E}{Z}\,\dot{\varepsilon}_c, "
    r"\quad \sigma(0) = \sigma_0",
    "eq:damage": r"d_c = \int_0^T \frac{\dot{\varepsilon}_c}"
    r"{\varepsilon_f(\dot{\varepsilon}_c, \sigma)}\, dt",
}


def numbers(paper: Context) -> dict[str, str]:
    """Every number that the draft and the checklist print, by the name it has there."""
    results = paper.results
    curve = results["master_curve"]
    bound_cases = curve["bound"]["summary"]
    variants = results["ductility_ranges"]["variants"]
    named = {row["constant"]: row for row in variants}
    base_curve = named["published curve"]  # its dwells are among those of the full law restarted
    counted = (*bound_cases.values(), *(row for row in variants if row is not base_curve))
    assert more_follow_up_can_give_less_damage()
    rows = paper_tables.bound_rows(results, model=FULL_LAW, follow_up=3.0, dwell=1500.0)
    below = [row["bound"] / row["lower_shelf_estimate"] for row in rows]
    over = [row["bound"] / row["mean_law_damage"] for row in rows]
    base = paper_tables.scatter_rows(results, "primary creep restarted")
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
        "cases": str(sum(row["cases"] for row in counted)),
        "norton_cases": str(bound_cases["Norton creep"]["cases"]),
        "closest_base": sig(
            max(row["largest_damage_over_bound"] for row in bound_cases.values()), 2
        ),
        "closest": sig(max(row["largest_damage_over_bound"] for row in variants), 2),
        "excess_z1": percent_more(paper_tables.largest_ratio(base, follow_up=1.0)),
        "excess_z3": percent_more(paper_tables.largest_ratio(base, follow_up=3.0)),
        "excess_modified": percent_more(
            named["cast BQ, stress-modified, shelved"]["largest_worst_over_fastest"]
        ),
        "ratio_m4": f"{steepest['largest_worst_over_fastest']:.2f}",
        "ratio_base": f"{base_curve['largest_worst_over_fastest']:.2f}",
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
        "z_above": str(growth["above_proportional"]),
        "z_cases": str(growth["cases"]),
        "z_range": percent_more(growth["largest_growth_over_proportional_in_the_range"]),
        "ratio_low": f"{min(ratios):.2f}",
        "ratio_high": f"{max(ratios):.2f}",
    } | choice_in_the_band(results)


def more_follow_up_can_give_less_damage() -> bool:
    """Whether a larger follow-up factor gives less damage in one Norton dwell with a held tensile
    mean stress, as the checklist says. The ductility has the factor exp(-a sigma_0 / sigma)."""
    creep, rate, held = 8.2, 0.28, 2.0

    def damage(follow_up: float) -> float:
        end = (1 + (0.15 ** (1 - creep) - 1) / follow_up) ** (-1 / (creep - 1))
        stress = np.linspace(end, 1.0, 20001)
        return follow_up * np.trapezoid(stress ** (-creep * rate) * np.exp(held / stress), stress)

    return damage(1) > 2 * damage(3) > 2 * damage(10)


def material_table(results: dict) -> str:
    """The rows of the paper's table on the material. The captions give the loading conditions."""
    table = paper_tables.material(results)
    kept = [row for row in table.rows if row[0] in MATERIAL]
    assert len(kept) == len(MATERIAL), "the table of the paper has these rows"
    return pipe_table(list(table.columns), kept, (18, 45, 45), ELSEWHERE)


def ductility_table(results: dict) -> str:
    """A selection from the two sensitivity tables of the technical paper."""
    varied = paper_tables.ductility_ranges(results)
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
    fig, panels = drawings._figure(0.52, 1, 2, sharey=True)
    rows = []
    for ax, (title, law) in zip(panels, laws.items(), strict=True):
        ax.axvspan(band[0], band[-1], **drawings.SHADED)
        for (name, ductility), look in zip(ductility_models().items(), MODELS, strict=True):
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
                linewidth=drawings.LINE,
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
        drawings._decades(ax.xaxis, 1e-2, 1e2)
        ax.set_xlabel("Creep rate ÷ mean creep rate")
    panels[0].set_ylabel("Damage ÷ largest damage")
    fig.get_layout_engine().set(wspace=0.08)
    drawings.legend_above(fig, panels[0].lines, columns=2)
    return fig, rows


def relaxation_tests(results: dict):
    """End stress over start stress in the published relaxation tests, computed against measured."""
    tests = results["relaxation_tests"]["rows"] + results["follow_up_tests"]["rows"]
    fig, ax = drawings._figure(1)
    fig.set_size_inches(4.4, 4.4)
    ax.plot([0.3, 1], [0.3, 1], **drawings.REFERENCE)
    for key, label, style in (
        (
            "secondary_creep_only_end_stress",
            "secondary creep only",
            dict(markerfacecolor="white", markeredgecolor=drawings.MUTED, markeredgewidth=1.0),
        ),
        (
            "model_end_stress",
            "with primary creep",
            dict(markerfacecolor=drawings.ACCENT, markeredgecolor="white", markeredgewidth=0.6),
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


def tables(paper: Context) -> dict[str, str]:
    bound = paper_tables.bound(paper.results)
    return {
        "material": material_table(paper.results),
        "bound": pipe_table(bound.columns, bound.rows, (16,) * 6),
        "ductility": ductility_table(paper.results),
    }


def figures(paper: Context) -> dict[str, object]:
    choice, rows = creep_law_choice(paper.results)
    head = ("panel", "ductility", "creep_rate_factor", "damage_over_largest", "end_stress_MPa")
    return {
        "fig-1": schematic.follow_up(KIT),
        "fig-2": drawings.master_curve(paper.results),
        "fig-3": drawings.exponent_map(paper.results),
        "fig-4": (choice, [head, *rows]),
        "fig-5": relaxation_tests(paper.results),
    }
