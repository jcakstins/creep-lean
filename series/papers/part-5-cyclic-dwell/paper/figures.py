"""The paper's figures. Each takes the paper's facts and returns a matplotlib figure in the
look of the papers' kit.

One style throughout the series: the series the text is about takes the accent colour, what it
is compared with steps back to grey, and reference lines are thin, dashed and grey.
"""

from __future__ import annotations

from functools import partial
from operator import mul, truediv

import numpy as np
import tabard as tb
from matplotlib.lines import Line2D
from paperkit import (
    KIT,
)

from facts import Facts

ACCENT = "#1F5FB8"
ACCENT_LIGHT = "#C9DAF2"
CONTEXT = "#8E97A6"
MUTED = "#3F4650"
BAND = "#E6E9EE"

# The strain ranges drawn, in bulk yield strains, with the colour of each.
SHOWN = ((3.0, ACCENT), (4.0, MUTED), (6.0, CONTEXT))


def _range(strain_range: float) -> str:
    """The label of a strain range, in the symbols of the paper."""
    return rf"$\Delta\varepsilon = {strain_range:.0f}\,\varepsilon_{{yB}}$"


def _over(scale: float, value):
    return truediv(value, scale)


def _figure(height: float, columns: int = 1):
    """A figure as wide as the text and `height` times as tall."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    return fig, fig.subplots(1, columns)


def cycle(f: Facts, height: float = 0.44):
    """Left: the steady start-of-dwell stress of a slice against its yield stress, for three
    strain ranges. Right: its creep strain per cycle over the bulk's."""
    fig, (left, right) = _figure(height, 2)
    study = f.results["cycle"]
    yields, few = np.array(study["yields"]), np.array(study["solver_yields"])
    hardening = f.results["hardening"]
    for strain_range, colour in SHOWN:
        row = f.cycle_row(strain_range)
        left.plot(yields, row["steady_start"], color=colour, linewidth=2.0)
        left.plot(
            few,
            row["solver_start"],
            "o",
            color=colour,
            markersize=4.5,
            markeredgecolor="white",
            clip_on=False,
        )
        right.plot(yields, row["steady_creep_over_bulk"]["0.7"], color=colour, linewidth=2.0)
        solver = row["solver_creep_over_bulk"]
        right.plot(
            few, solver, "o", color=colour, markersize=4.5, markeredgecolor="white", clip_on=False
        )
        x, y = {3.0: (2.35, 0.95), 4.0: (2.95, 1.68), 6.0: (2.75, 3.2)}[strain_range]
        left.text(x, y, _range(strain_range), color=colour, ha="right", va="center")
        for other in hardening["rows"]:
            if other["strain_range"] == strain_range:
                left.plot(
                    hardening["yields"],
                    other["start"],
                    "s",
                    markerfacecolor="none",
                    markeredgecolor=colour,
                    markersize=5.5,
                    clip_on=False,
                )
    left.set_xlabel(r"Yield stress of the slice, $\sigma_y / \sigma_{yB}$")
    left.set_ylabel(r"Start-of-dwell stress, $\sigma_0^\infty / \sigma_{yB}$")
    left.set_xlim(1.0, 3.0)
    left.set_ylim(0.0, 3.7)
    key = [
        Line2D([], [], color=MUTED, linewidth=2.0, label="closed form"),
        Line2D([], [], color=MUTED, marker="o", linestyle="none", markersize=4.5, label="solver"),
        Line2D(
            [],
            [],
            markeredgecolor=MUTED,
            markerfacecolor="none",
            marker="s",
            linestyle="none",
            markersize=5.5,
            label="hardening law",
        ),
    ]
    left.legend(handles=key, loc="upper left", frameon=False, handlelength=1.4, borderaxespad=0.2)
    for (strain_range, colour), (x, y, align) in zip(
        SHOWN, ((2.2, 0.5, "right"), (2.95, 2.6, "right"), (2.2, 6.0, "right")), strict=True
    ):
        right.text(x, y, _range(strain_range), color=colour, ha=align, va="center")
    right.axhline(1.0, color=CONTEXT, linewidth=0.8, linestyle="--")
    right.text(1.05, 0.92, "the bulk", color=MUTED, ha="left", va="top")
    right.set_yscale("log")
    right.set_ylim(0.2, 10.0)
    right.set_yticks([0.3, 1.0, 3.0, 10.0], ["0.3", "1", "3", "10"])
    right.set_xlim(1.0, 3.0)
    right.set_xlabel(r"Yield stress of the slice, $\sigma_y / \sigma_{yB}$")
    right.set_ylabel("Creep strain per cycle, slice / bulk")
    return fig


def _regions(ax, f: Facts, right: float) -> None:
    """Draws the two regions of `regions` and the lines of equal creep strain on `ax`, up to the
    strain range `right`."""
    grid = f.results["map"]
    yields = np.array(grid["yields"])
    behind, ahead = np.array(grid["behind_up_to"]), np.array(grid["ahead_from"])
    ax.fill_betweenx(yields, 0.0, behind, color=BAND, linewidth=0)
    ax.fill_betweenx(yields, ahead, right, color=ACCENT_LIGHT, linewidth=0)
    for relaxed, style in (("0.9", ":"), ("0.7", "--")):
        ax.plot(grid["equal_at"][relaxed], yields, color=MUTED, linewidth=1.0, linestyle=style)
    ax.axhline(f.surface_yield, color=CONTEXT, linewidth=0.8, linestyle="--")


def regions(f: Facts, height: float = 0.66):
    """The plane of strain range and slice yield stress: where the steady cycle of a slice has
    less creep strain than the bulk for every dwell length, where it has more, and between
    them the line of equal creep strain for two dwell lengths. The inset shows the narrow band
    between the two at the surface of the layer."""
    fig, ax = _figure(height)
    left, right = 1.2, 6.0
    _regions(ax, f, right)
    # The slice whose yield stress is half its own elastic stress range, h = m(h) R / 2.
    ranges = np.linspace(2.0, right, 200)
    slope = (f.stiffness_ratio - 1) / (f.surface_yield - 1)
    ax.plot(ranges, (1 - slope) * ranges / (2 - slope * ranges), color=ACCENT, linewidth=1.2)
    ax.text(1.3, f.surface_yield + 0.03, "surface of the layer", color=MUTED, va="bottom")
    ax.text(1.3, 2.3, "less creep strain\nthan the bulk for\nevery dwell length", color=MUTED)
    ax.text(
        4.9,
        1.2,
        "more creep strain than the bulk\nfor every dwell length",
        color=ACCENT,
        ha="center",
    )
    ax.annotate(
        "slice with the highest\nstart-of-dwell stress",
        xy=(4.32, 2.9),
        xytext=(4.75, 2.86),
        color=ACCENT,
        va="center",
        arrowprops={"arrowstyle": "-", "color": ACCENT, "linewidth": 0.8},
    )
    inset = ax.inset_axes([4.3, 1.62, 1.55, 0.85], transform=ax.transData)
    inset.axhspan(1.0, 3.0, color="white", zorder=0)  # the kit makes the ground of axes clear
    _regions(inset, f, right)
    inset.set_xlim(2.95, 3.3)
    inset.set_ylim(2.55, 2.95)
    inset.set_xticks([3.0, 3.1, 3.2, 3.3])
    inset.set_yticks([2.6, 2.7, 2.8, 2.9])
    inset.tick_params(labelsize="small")
    ax.indicate_inset_zoom(inset, edgecolor=MUTED, linewidth=0.8)
    inset.annotate(
        "depends on the\ndwell length",
        xy=(3.045, 2.61),
        xytext=(3.14, 2.61),
        color=MUTED,
        fontsize="small",
        va="center",
        arrowprops={"arrowstyle": "-", "color": MUTED, "linewidth": 0.8},
    )
    key = [
        Line2D([], [], color=MUTED, linewidth=1.0, linestyle=style, label=label)
        for style, label in (
            (":", "short dwell (bulk relaxes to 0.9)"),
            ("--", "longer dwell (bulk relaxes to 0.7)"),
        )
    ]
    # A figure legend outside the axes: the layout makes room for it, which it does not do
    # reliably for an axes legend anchored below the plot.
    fig.legend(
        handles=key,
        title="Equal creep strain in slice and bulk",
        loc="outside lower center",
        ncol=2,
        frameon=False,
    )
    ax.set_xlim(left, right)
    ax.set_ylim(1.0, 3.0)
    ax.set_xlabel(r"Strain range, $\Delta\varepsilon / \varepsilon_{yB}$")
    ax.set_ylabel(r"Yield stress of the slice, $\sigma_y / \sigma_{yB}$")
    scale = 100 * f.yield_strain()
    # The figure is copied by pickling, so the two scale functions cannot be lambdas.
    top = ax.secondary_xaxis("top", functions=(partial(mul, scale), partial(_over, scale)))
    top.set_xlabel(r"Strain range $\Delta\varepsilon$ for the cast of the tests (%)")
    return fig
