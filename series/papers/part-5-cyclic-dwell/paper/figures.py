"""The paper's figures. Each takes the paper's facts and returns a matplotlib figure in the
look of the papers' kit.

One style throughout: the data that the text discusses take the accent colour, the data for
comparison are grey, and reference lines are thin, dashed and grey.
"""

from __future__ import annotations

from functools import partial
from operator import mul, truediv

import numpy as np
import tabard as tb
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle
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
    strain ranges. Right: its creep strain per cycle relative to that of the bulk."""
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
        Line2D(
            [], [], color=MUTED, marker="o", linestyle="none", markersize=4.5, label="numerical"
        ),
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
    right.text(1.05, 0.92, "bulk", color=MUTED, ha="left", va="top")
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
    ax.axhline(f.surface_yield, color=CONTEXT, linewidth=0.8)


def regions(f: Facts, height: float = 0.46):
    """The plane of strain range and slice yield stress: the regions in which the creep strain per
    steady cycle of a slice is at most or at least that of the bulk for every dwell length, and
    between them the lines of equal creep strain for two dwell lengths. The right panel enlarges
    the narrow band between the two at the surface of the layer."""
    fig, (ax, near) = _figure(height, 2)
    left, right = 1.2, 6.0
    _regions(ax, f, right)
    # The slice whose yield stress is half its own elastic stress range, h = m(h) R / 2.
    ranges = np.linspace(2.0, right, 200)
    slope = (f.stiffness_ratio - 1) / (f.surface_yield - 1)
    ax.plot(ranges, (1 - slope) * ranges / (2 - slope * ranges), color=ACCENT, linewidth=1.2)
    ax.text(1.35, 1.9, "lower creep\nstrain", color=MUTED, va="center")
    ax.text(4.6, 1.5, "higher creep\nstrain", color=ACCENT, va="center")
    _regions(near, f, right)
    window = (2.95, 3.3), (2.55, 2.95)
    near.set_xlim(*window[0])
    near.set_ylim(*window[1])
    near.set_xticks([3.0, 3.1, 3.2, 3.3])
    near.set_yticks([2.6, 2.7, 2.8, 2.9])
    near.text(2.96, f.surface_yield + 0.01, "surface of\nthe layer", color=MUTED, va="bottom")
    ax.add_patch(
        Rectangle(
            (window[0][0], window[1][0]),
            window[0][1] - window[0][0],
            window[1][1] - window[1][0],
            fill=False,
            edgecolor=MUTED,
            linewidth=0.8,
        )
    )
    ax.set_xlim(left, right)
    ax.set_ylim(1.0, 3.0)
    ax.set_ylabel(r"Yield stress of the slice, $\sigma_y / \sigma_{yB}$")
    scale = 100 * f.yield_strain()
    for panel in (ax, near):
        panel.set_xlabel(r"Strain range, $\Delta\varepsilon / \varepsilon_{yB}$")
        # The figure is copied by pickling, so the two scale functions cannot be lambdas.
        top = panel.secondary_xaxis("top", functions=(partial(mul, scale), partial(_over, scale)))
        top.set_xlabel(r"$\Delta\varepsilon$ for the tested cast (%)")
    return fig
