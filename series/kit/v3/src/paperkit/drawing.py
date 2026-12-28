"""What the figures are made of. An engineering drawing has thick outlines, thin dimension lines,
hatched supports and cuts, load arrows and dash-dotted centre lines. A graph has two thin axes and
no grid."""

from __future__ import annotations

import matplotlib as mpl
import numpy as np
import tabard as tb
from matplotlib.axes import Axes
from matplotlib.figure import Figure
from matplotlib.patches import Polygon

from .typeset import KIT

mpl.rcParams["mathtext.fontset"] = "stix"  # the formulas of the text are set in STIX too

INK = "#1A1D22"
GREY = "#6B7280"
CUT = "#EEF0F3"
BLUE, AMBER, GREEN = "#1F5FB8", "#BD8000", "#189E6E"
OUTLINE, THIN = 1.2, 0.6
SMALL = 8.0
CENTRE = (0, (9, 2, 1.5, 2))


def figure(height: float, widths: tuple[float, ...] = (1.0,)) -> tuple[Figure, list[Axes]]:
    """A figure as wide as the text and `height` times as tall, with panels side by side."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    panels = fig.subplots(1, len(widths), width_ratios=list(widths), squeeze=False)
    return fig, list(panels[0])


def blank(ax: Axes, x: tuple[float, float], y: tuple[float, float], title: str = "") -> Axes:
    """A panel for a drawing: equal scales and no axes."""
    ax.set_aspect("equal")
    ax.set_anchor("N")
    ax.set_xlim(*x)
    ax.set_ylim(*y)
    ax.set_xticks([])
    ax.set_yticks([])
    ax.grid(False)
    for side in ax.spines.values():
        side.set_visible(False)
    if title:
        ax.set_title(title, loc="left", fontsize=SMALL + 1)
    return ax


def line(ax: Axes, *points: tuple[float, float], width: float = OUTLINE, **style) -> None:
    style = {"color": INK, "solid_capstyle": "round", "solid_joinstyle": "round", **style}
    ax.plot(*np.array(points).T, linewidth=width, **style)


def area(ax: Axes, points: np.ndarray, face: str = CUT, hatch: str = "", **style) -> None:
    """A part of a drawing. With a hatch it is one that the section cuts."""
    style = {"edgecolor": INK, "linewidth": OUTLINE, "joinstyle": "round", **style}
    if hatch:
        ax.add_patch(Polygon(points, facecolor=face, edgecolor="#A9B0BB", hatch=hatch, linewidth=0))
        ax.add_patch(Polygon(points, facecolor="none", **style))
    else:
        ax.add_patch(Polygon(points, facecolor=face, **style))


def arrow(
    ax: Axes,
    start: tuple[float, float],
    end: tuple[float, float],
    *,
    head: str = "-|>",
    width: float = 1.0,
    color: str = INK,
    size: float = 9,
) -> None:
    style = {"arrowstyle": head, "linewidth": width, "color": color, "mutation_scale": size}
    ax.annotate("", end, start, arrowprops={**style, "shrinkA": 0, "shrinkB": 0})


def write(ax: Axes, x: float, y: float, words: str, *, on: str = "", **style) -> None:
    """A label. With `on`, the colour of what is under it, it interrupts the lines it crosses."""
    if on:
        style["bbox"] = {"facecolor": on, "edgecolor": "none", "pad": 1.2}
    style = {"color": INK, "fontsize": SMALL, "ha": "center", "va": "center", **style}
    ax.text(x, y, words, **style)


def point_to(
    ax: Axes, words: str, at: tuple[float, float], place: tuple[float, float], **style
) -> None:
    """A label with a thin leader to the thing that it names."""
    style = {"color": INK, "fontsize": SMALL, "ha": "center", "va": "center", **style}
    leader = {"arrowstyle": "-", "linewidth": THIN, "color": GREY, "shrinkA": 1, "shrinkB": 0}
    ax.annotate(words, at, place, arrowprops=leader, **style)


def dimension(
    ax: Axes,
    start: tuple[float, float],
    end: tuple[float, float],
    words: str,
    *,
    offset: float,
    side: float = 1.0,
    gap: float = 0.0,
) -> None:
    """A dimension between two points, `offset` to the left of the way from start to end, with
    extension lines. The words stand on the far side, or on the near one with `side` -1."""
    a, b = np.array(start, float), np.array(end, float)
    along = (b - a) / np.linalg.norm(b - a)
    normal = np.array([-along[1], along[0]])
    sign = np.sign(offset)
    p, q = a + offset * normal, b + offset * normal
    reach = 0.02 * abs(np.subtract(*ax.get_xlim()))
    for foot, top in ((a, p), (b, q)):
        near = foot + sign * (gap or 0.4 * reach) * normal
        line(ax, tuple(near), tuple(top + sign * 0.6 * reach * normal), width=THIN)
    arrow(ax, tuple(p), tuple(q), head="<|-|>", width=THIN, size=6)
    angle = np.degrees(np.arctan2(along[1], along[0]))
    angle = angle - 180 if angle > 90 else angle + 180 if angle <= -90 else angle
    middle = (p + q) / 2 + side * sign * 1.5 * reach * normal
    write(ax, *middle, words, rotation=angle, rotation_mode="anchor")


def ground(
    ax: Axes, start: tuple[float, float], end: tuple[float, float], *, depth: float, teeth: int
) -> None:
    """A fixed support: a thick line with short strokes on its right-hand side."""
    a, b = np.array(start, float), np.array(end, float)
    along = (b - a) / np.linalg.norm(b - a)
    away = np.array([along[1], -along[0]])
    line(ax, start, end)
    for share in np.linspace(0, 1, teeth):
        foot = a + share * (b - a)
        line(ax, tuple(foot), tuple(foot + depth * (away - 0.8 * along)), width=THIN)


def axes_cross(
    ax: Axes, at: tuple[float, float], length: float, names: tuple[str, str], pad: float = 0.35
) -> None:
    """The two axes of a drawing."""
    x, y = at
    arrow(ax, at, (x + length, y), width=0.8, size=7)
    arrow(ax, at, (x, y + length), width=0.8, size=7)
    write(ax, x + length * (1 + pad), y, names[0])
    write(ax, x, y + length * (1 + pad), names[1])


def plot_axes(ax: Axes, x: str, y: str, title: str = "") -> None:
    """A graph with two arrows for axes and no numbers, for a sketch."""
    ax.set_xticks([])
    ax.set_yticks([])
    ax.grid(False)
    for name, side in ax.spines.items():
        side.set_visible(name in ("left", "bottom"))
        side.set_color(INK)
        side.set_linewidth(0.9)
    ax.plot(1, 0, ">", color=INK, markersize=4, transform=ax.transAxes, clip_on=False)
    ax.plot(0, 1, "^", color=INK, markersize=4, transform=ax.transAxes, clip_on=False)
    ax.set_xlabel(x, fontsize=SMALL + 1, color=INK)
    ax.set_ylabel(y, fontsize=SMALL + 1, color=INK)
    if title:
        ax.set_title(title, loc="left", fontsize=SMALL + 1)


def graph_axes(ax: Axes, title: str = "", x: str = "", y: str = "") -> None:
    """A graph with numbers on its two axes."""
    ax.tick_params(labelsize=SMALL, length=3)
    ax.grid(False)
    ax.set_xlabel(x, fontsize=SMALL + 0.5)
    ax.set_ylabel(y, fontsize=SMALL + 0.5)
    for name, side in ax.spines.items():
        side.set_visible(name in ("left", "bottom"))
        side.set_color(INK)
        side.set_linewidth(0.8)
    if title:
        ax.set_title(title, loc="left", fontsize=SMALL + 1)
