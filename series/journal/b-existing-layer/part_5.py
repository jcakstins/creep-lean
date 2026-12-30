"""What the article takes from the technical paper on cyclic loading with dwells: the limiting
strain ranges (Corollary 4) and their dependence on the data.

Figure 6 joins the stress-strain response and the map of the strain ranges, drawn so that they can
be read without colour. The response and the creep strains are for dwells of a length in hours. They
come from bar_runs.json, which bar_runs.py writes.
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import tabard as tb
from paperkit import KIT, Context, sig

import figures as drawings
import schematic
from facts import Facts, facts

# In the symbols of the article: tau for the ratio of the stresses at the start of the dwell, rho
# for the ratio of the creep strengths, which is k^(1/n) in the technical paper.
EQUATIONS = {
    "eq:criterion": r"\tau \leq \min\left(m, \rho\right) \quad \text{or} \quad "
    r"\tau \geq \max\left(m, \rho\right)",
    "eq:steady": r"\sigma_0^{\infty} = \max\left(0, \min\left(\sigma_y, "
    r"E \Delta\varepsilon - \sigma_y\right)\right)",
    "eq:ranges": r"\frac{\Delta\varepsilon_1}{\varepsilon_{yB}} = "
    r"\frac{s + \min\left(m, \rho\right)}{m}, \quad "
    r"\frac{\Delta\varepsilon_2}{\varepsilon_{yB}} = \frac{s + \max\left(m, \rho\right)}{m}",
}
OWN = json.loads(Path(__file__).with_name("bar_runs.json").read_text("utf-8"))["cycles"]
DWELL = "creep strain per steady cycle for a dwell in hours, computed by bar_runs.py"
NEW = {
    **dict.fromkeys(
        (
            "bulk_short",
            "bulk_long",
            "surface_short",
            "surface_long",
            "ratio_short",
            "ratio_long",
            "used_up_short",
            "used_up_long",
        ),
        DWELL,
    ),
    "first_dwell": "creep strain of the first dwell of 10 000 h, computed by bar_runs.py",
    **dict.fromkeys(
        ("primary_short", "primary_long"), "a dwell with primary creep, computed by bar_runs.py"
    ),
    **dict.fromkeys(
        ("primary_ratio_short", "primary_ratio_long"),
        "the elastic strain of the surface at yield over the creep strain with primary creep",
    ),
    "elastic_share": "the elastic strain at two yield strains over the ductility of 0.75 %",
    "second_low": "Corollary 4 with the creep strength ratio that the solid bars require",
    "second_high": "Corollary 4 with the creep strength ratio that the solid bars require",
    "six_percent": "a strain range of six bulk yield strains for the cast",
}
DUCTILITY = 0.75  # %, the bounding creep ductility of the layer at 550 °C [@chevalier2018]
BAR_STRENGTHS = (1.7533087, 2.2662837)  # from the bars with the deeper layer, technical paper II


def numbers(paper: Context) -> dict[str, str]:
    f = facts(paper)
    m, rho, s = f.stiffness_ratio, f.strength_ratio, f.surface_yield
    surface = f.surface
    assert np.isclose(surface["surface_behind_up_to"], (s + min(m, rho)) / m)
    assert np.isclose(surface["surface_ahead_from"], (s + max(m, rho)) / m)
    strain = 100 * f.yield_strain()
    highest = f.results["stiffness"]["rows"][-1]  # the highest modulus ratio
    for ratio in (m, highest["ratio"]):  # the text says that the condition of (a) is met
        depth = np.linspace(0, 1, 101)  # from the bulk to the surface, in a straight line
        modulus, strength = 1 + (ratio - 1) * depth, 1 + (rho - 1) * depth
        assert np.all(1 + (s - 1) * depth >= 2 * modulus - np.minimum(modulus, strength) - 1e-12)
    overtakes = f.results["hardening"]["surface_overtakes_at"]
    second = [f.percent((s + max(m, value)) / m) for value in BAR_STRENGTHS]
    for value in BAR_STRENGTHS:
        assert s >= value > m, "the conditions of Corollary 4 hold"
    assert 2 * m < s, "at two yield strains the surface is loaded elastically"
    at = {(row["hours"], row["range"]): row for row in OWN["rows"]}
    short, long = at[1000.0, 6.0], at[10000.0, 6.0]
    most = strain * s / m  # the elastic strain of the surface at its yield stress
    first, second_dwell = (row["bulk"] for row in OWN["with primary creep"])
    assert most / first < short["surface"] / short["bulk"], "primary creep lowers both ratios"
    assert most / second_dwell < long["surface"] / long["bulk"], "primary creep lowers both ratios"
    return {
        "primary_short": sig(first, 2),
        "primary_long": sig(second_dwell, 2),
        "primary_ratio_short": sig(most / first, 2),
        "primary_ratio_long": sig(most / second_dwell, 2),
        "rho": f"{rho:.2f}",
        "first_percent": f.percent(surface["surface_behind_up_to"]),
        "second_percent": f.percent(surface["surface_ahead_from"]),
        "second_low": second[0],
        "second_high": second[1],
        "both_ways": f.percent(f.steel["bulk_yields_both_ways"]),
        "high_first": f.percent(highest["surface_behind_up_to"]),
        "high_second": f.percent(highest["surface_ahead_from"]),
        "hard_low": f.percent(overtakes["0.9"]["hardening"]),
        "hard_high": f.percent(overtakes["0.7"]["hardening"]),
        "six_percent": f.percent(6.0),
        "bulk_short": sig(short["bulk"], 1),
        "bulk_long": sig(long["bulk"], 2),
        "surface_short": sig(short["surface"], 2),
        "surface_long": sig(long["surface"], 2),
        "ratio_short": sig(short["surface"] / short["bulk"], 2),
        "ratio_long": sig(long["surface"] / long["bulk"], 2),
        "used_up_short": f"{np.ceil(DUCTILITY / short['surface']):.0f}",
        "used_up_long": f"{np.ceil(DUCTILITY / long['surface']):.0f}",
        "first_dwell": sig(OWN["first dwell of the surface"], 2),
        "elastic_share": f"{100 * 2 * strain / DUCTILITY:.0f}",
    }


def _enlarged(ax) -> None:
    """The corner in which the dwells of the steady cycle of bulk and surface overlap."""
    corner = ax.inset_axes([0.76, 0.13, 0.22, 0.45])
    for line in list(ax.lines):
        corner.plot(
            *line.get_data(),
            linestyle=line.get_linestyle(),
            marker=line.get_marker(),
            color=line.get_color(),
            linewidth=line.get_linewidth(),
            markersize=line.get_markersize(),
        )
    corner.set_xlim(2.72, 3.12)
    corner.set_ylim(0.72, 1.27)
    corner.set_xticks([2.8, 3.0])
    corner.set_yticks([0.8, 1.0, 1.2])
    corner.grid(visible=False)
    ax.indicate_inset_zoom(corner, edgecolor=drawings.MUTED, alpha=1.0, linewidth=0.8, zorder=7)
    (later,) = (text for text in ax.texts if text.get_text() == "5")
    later.remove()
    schematic._step(corner, 3.055, 1.13, "5")


def cycles(f: Facts):
    """(a) The computed response of bulk and surface slice. (b) The regions of Corollary 4."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, 0.98 * width)
    upper, lower = fig.subplots(2, 1, height_ratios=[1.05, 1.0])
    schematic._loops(upper, OWN["loops"])
    for label in list(upper.texts):
        if label.get_text().startswith(("surface", "bulk")):
            label.remove()
    upper.set_title("(a) Stress–strain response", loc="left")
    upper.xaxis.set_label_coords(0.5, -0.12)
    upper.xaxis.label.set_horizontalalignment("center")
    zero, bulk, first, steady = (line for line in upper.lines if len(line.get_xdata()) > 1)
    upper.hlines(0.0, *zero.get_xdata(), color=drawings.MUTED, linewidth=0.6)
    zero.remove()
    bulk.set(linestyle="--", color=drawings.MUTED)
    first.set(linestyle=":", linewidth=1.8, color=drawings.ACCENT)
    steady.set(linewidth=1.3)
    points = [line for line in upper.lines if len(line.get_xdata()) == 1]
    for point, marker in zip(points, ("D", "o", "s"), strict=True):
        point.set(marker=marker, color=drawings.MUTED if marker == "s" else drawings.ACCENT)

    upper.set_xlim(right=4.6)
    _enlarged(upper)

    grid = f.results["map"]
    yields = np.array(grid["yields"])
    left, right = 0.0, 6.0
    lower.fill_betweenx(yields, 0.0, grid["behind_up_to"], color=drawings.BAND, linewidth=0)
    lower.fill_betweenx(
        yields,
        grid["ahead_from"],
        right,
        facecolor=drawings.ACCENT_LIGHT,
        edgecolor="white",
        hatch="///",
        linewidth=0,
    )
    lower.plot(grid["behind_up_to"], yields, color=drawings.MUTED, linewidth=1.2)
    lower.plot(grid["ahead_from"], yields, "--", color=drawings.ACCENT, linewidth=1.2)
    lower.axvline(2.0, color=drawings.MUTED, linewidth=0.9, linestyle=":")
    lower.axhline(f.surface_yield, color=drawings.MUTED, linewidth=0.8, linestyle="-.")
    white = {"facecolor": "white", "edgecolor": "none", "pad": 2.0}
    lower.text(0.15, 2.3, "homogeneous assessment\nconservative", color=drawings.MUTED, va="center")
    lower.text(4.5, 1.8, "homogeneous assessment\nnon-conservative", color=drawings.MUTED,
               ha="center", va="center", bbox=white)  # fmt: skip
    thin = {"arrowstyle": "-", "color": drawings.MUTED, "linewidth": 0.8}
    lower.annotate("depends on the\ndwell length", (3.02, 2.55), (3.75, 2.42), va="center",
                   color=drawings.MUTED, bbox=white, arrowprops=thin)  # fmt: skip
    lower.text(5.9, f.surface_yield + 0.04, "surface of the layer", color=drawings.MUTED,
               ha="right", va="bottom", bbox=white | {"pad": 1.0})  # fmt: skip
    lower.text(1.93, 1.06, "bulk yields in both\ndirections above", color=drawings.MUTED,
               ha="right", va="bottom")  # fmt: skip
    lower.set_xlim(left, right)
    lower.set_ylim(1.0, 3.0)
    lower.grid(visible=False)
    lower.set_xlabel(r"Strain range, $\Delta\varepsilon / \varepsilon_{yB}$")
    lower.set_ylabel(r"Yield stress ratio, $s$")
    lower.set_title("(b) Limiting strain ranges", loc="left")
    return fig


def figures(paper: Context) -> dict[str, object]:
    return {"fig-6": cycles(facts(paper))}
