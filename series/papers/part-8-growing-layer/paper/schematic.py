"""The drawings of the paper: the section whose face hardens, the two ways a modulus can grow, and
the stresses in the section."""

from __future__ import annotations

import numpy as np
from matplotlib.axes import Axes
from matplotlib.figure import Figure
from paperkit.drawing import (
    AMBER,
    BLUE,
    CUT,
    GREY,
    INK,
    SMALL,
    THIN,
    area,
    arrow,
    blank,
    dimension,
    figure,
    line,
    plot_axes,
    point_to,
    write,
)

LAYER = "#C9DAF2"
WIDE, HIGH = 2.6, 2.7


def _box(left: float, right: float, low: float, high: float) -> np.ndarray:
    return np.array([(left, low), (right, low), (right, high), (left, high)])


def _strip(ax: Axes, depth: float) -> None:
    """A strip of the wall under the mean stress P, with a layer of this depth on its left face."""
    area(ax, _box(0, WIDE, -HIGH, HIGH), hatch="////")
    if depth:
        area(ax, _box(0, depth, -HIGH, HIGH), face=LAYER)
    for sign in (1, -1):
        for x in np.linspace(0.12, WIDE - 0.12, 6):
            arrow(ax, (x, sign * (HIGH + 0.08)), (x, sign * (HIGH + 1.0)), size=6, width=0.8)
        line(ax, (0, sign * (HIGH + 1.0)), (WIDE, sign * (HIGH + 1.0)), width=THIN)
    write(ax, WIDE / 2, HIGH + 1.45, "$P$")
    for y in (-1.8, -0.6, 0.6, 1.8):
        arrow(ax, (-1.35, y), (-0.12, y), size=6, width=0.7, color=GREY)
    write(ax, -0.75, 2.45, "gas", color=GREY)


def problem() -> Figure:
    """The strip when it is loaded and later, and the metal through its depth."""
    fig, (new, later, depth) = figure(0.44, (1.0, 1.0, 1.25))
    for ax, title in ((new, "(a) When it is loaded"), (later, "(b) After the time $t$")):
        blank(ax, (-1.6, 4.3), (-4.4, 4.8), title)
    _strip(new, 0.0)
    _strip(later, 0.55)
    point_to(new, "metal", (2.0, 0.4), (3.65, 1.2))
    point_to(later, "layer", (0.28, 1.2), (3.6, 2.3))
    point_to(later, "metal", (2.0, 0.4), (3.65, 1.2))
    dimension(later, (0, -1.9), (0.55, -1.9), "", offset=0.001)
    write(later, 0.72, -1.9, "$d(t)$", on=CUT, ha="left")
    x = np.linspace(0, 1, 200)
    for reached, style in ((0.16, ":"), (0.30, "--"), (0.42, "-")):
        degree = np.clip((reached * 1.12 - x) / 0.09, 0, 1)
        depth.plot(x, 0.12 + 0.72 * degree, color=BLUE, linewidth=1.4, linestyle=style)
    depth.set_xlim(0, 1.05)
    depth.set_ylim(0, 1.1)
    plot_axes(depth, "depth below the face", "", "(c) The metal through the depth")
    write(depth, 0.02, 0.93, "modulus, yield stress, 1/creep rate", ha="left")
    write(depth, 0.98, 0.20, "plain metal", ha="right")
    arrow(depth, (0.17, 0.50), (0.50, 0.50), size=7, width=0.8)
    write(depth, 0.54, 0.50, "time", ha="left")
    return fig


def two_forms() -> Figure:
    """A bar that is strained, stiffens with the strain held, and is let go, in the two forms."""
    fig, (total, rate) = figure(0.42, (1.0, 1.0))
    grown = 1.6
    for ax, title in ((total, "(a) Total form"), (rate, "(b) Rate form")):
        ax.set_xlim(0, 1.45)
        ax.set_ylim(0, 1.95)
        plot_axes(ax, r"strain $\varepsilon$", r"stress $\sigma$", title)
        line(ax, (1, 0), (1, 1), width=THIN, linestyle=":", color=GREY)
        write(ax, 1.0, -0.09, "$x$")
        arrow(ax, (0.45, 0.45), (0.56, 0.56), width=1.2, size=9)
        line(ax, (0, 0), (1, 1), width=1.4)
        write(ax, 0.50, 0.34, "$E$")
        ax.plot(1, 1, "o", color=INK, markersize=4, zorder=5)
    area(total, np.array([(0, 0), (1, 1), (1, grown)]), face="#F3E3BF", linewidth=0)
    line(total, (1, 1), (1, grown), width=1.4, color=AMBER)
    line(total, (1, grown), (0, 0), width=1.4, color=AMBER)
    arrow(total, (1, 1.2), (1, 1.42), width=1.2, size=9, color=AMBER)
    arrow(total, (0.62, 0.62 * grown), (0.5, 0.5 * grown), width=1.2, size=9, color=AMBER)
    write(total, 0.40, 0.92, "$E'$")
    point_to(total, "the stress jumps\nwith no load", (1.0, 1.32), (1.24, 1.62))
    point_to(total, "energy from\nnowhere", (0.80, 1.02), (1.24, 0.55))
    left = 1 - 1 / grown
    area(rate, np.array([(0, 0), (1, 1), (left, 0)]), face="#D5E3F5", linewidth=0)
    line(rate, (1, 1), (left, 0), width=1.4, color=BLUE)
    arrow(rate, (0.80, 1 - 0.20 * grown), (0.72, 1 - 0.28 * grown), width=1.2, size=9, color=BLUE)
    write(rate, 0.80, 0.46, "$E'$")
    write(rate, left, -0.09, r"$f$")
    point_to(rate, "the metal stiffens,\nthe stress stays", (1.0, 1.0), (0.78, 1.55))
    point_to(rate, "energy that the\nmetal has kept", (0.42, 0.30), (0.36, 1.15))
    for ax in (total, rate):
        ax.xaxis.set_label_coords(0.5, -0.09)
    return fig


def section_stress(steady: float, before: float) -> Figure:
    """The stress across the section, just loaded and in the end, for the two histories. The layer
    is drawn five times too thick; its stresses are those of a thin layer."""
    fig, panels = figure(0.40, (1.0, 1.0))
    titles = ("(a) Layer there before the load", "(b) Layer that forms under load")
    thick, height = 0.42, 1.55
    for ax, title, start, color in zip(panels, titles, (before, 1.0), (AMBER, BLUE), strict=True):
        blank(ax, (-1.3, 4.3), (-1.25, 2.95), title)
        area(ax, _box(0, WIDE, -0.95, 0), hatch="////")
        area(ax, _box(0, thick, -0.95, 0), face=LAYER)
        ax.fill_between([0, thick], 0, steady * height, color=CUT, linewidth=0)
        ax.fill_between([thick, WIDE], 0, 0.955 * height, color=CUT, linewidth=0)
        for x in (0.14, 0.28):
            arrow(ax, (x, 0), (x, steady * height), size=6, width=0.7)
        for x in np.linspace(thick + 0.18, WIDE - 0.15, 7):
            arrow(ax, (x, 0), (x, 0.955 * height), size=6, width=0.7)
        end = [(0, 0), (0, steady), (thick, steady), (thick, 0.955), (WIDE, 0.955), (WIDE, 0)]
        line(ax, *((x, y * height) for x, y in end), width=1.2)
        metal = 1.0 if start == 1 else (1 - 0.14 * before) / 0.86
        first = [(0, 0), (0, start), (thick, start), (thick, metal), (WIDE, metal), (WIDE, 0)]
        line(ax, *((x, y * height) for x, y in first), width=1.5, color=color, linestyle="--")
        line(ax, (-0.18, height), (WIDE + 0.25, height), width=THIN, color=GREY)
        write(ax, WIDE + 0.45, height, "$P$")
        point_to(ax, "just loaded", (1.7, metal * height), (3.3, 2.45))
        point_to(ax, "in the end", (thick, 1.26 * height), (1.5, 2.62))
        write(ax, -0.32, steady * height, "$s$", ha="right")
        write(ax, 1.6, -0.5, "metal", on=CUT)
        point_to(ax, "layer", (thick / 2, -0.6), (-0.8, -0.6))
        write(ax, -0.62, 0.75, r"$\sigma$", fontsize=SMALL + 1)
        arrow(ax, (-0.42, 0.15), (-0.42, 1.35), width=0.8, size=7)
    return fig
