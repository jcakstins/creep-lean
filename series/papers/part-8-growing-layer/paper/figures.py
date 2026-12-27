"""The figures of the paper that show results. They draw what results.json and tube.json hold."""

from __future__ import annotations

import numpy as np
from matplotlib.axes import Axes
from matplotlib.collections import PolyCollection
from matplotlib.figure import Figure
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator
from paperkit.drawing import (
    AMBER,
    BLUE,
    CUT,
    GREEN,
    GREY,
    INK,
    THIN,
    arrow,
    blank,
    figure,
    graph_axes,
    line,
    point_to,
    write,
)

from facts import BEFORE, BENDS, FORMED, STRAIGHT, UNDER, Facts
from part7.regions import FLANK, FLANK_REACH, in_layer
from part8.thin import STIFFER
from part8.tube import model
from schematic import LAYER

RING = {"markeredgecolor": "white", "markeredgewidth": 0.7}


def _ticks(axis, places: tuple[float, ...]) -> None:
    axis.set_major_locator(FixedLocator(places))
    axis.set_minor_locator(NullLocator())
    axis.set_major_formatter(FuncFormatter(lambda value, _at: f"{value:g}"))


def thin_layer(f: Facts) -> Figure:
    """The thin layer without units: its stress and its creep strain."""
    r = f.results["thin layer"]
    crept = np.array(r["creep without a layer"])
    fig, (stress, strain) = figure(0.44, (1.0, 1.0))
    graph_axes(stress, "(a) Stress of the layer", "$x$", r"$\sigma_L / P$")
    graph_axes(
        strain, "(b) Its creep strain, plain metal = 1", "$x$", r"$c_L / c_{\mathrm{plain}}$"
    )
    for name, color in ((BEFORE, AMBER), (UNDER, BLUE)):
        stress.plot(crept, r[f"stress, {name}"], color=color, linewidth=1.6)
        strain.plot(crept, np.divide(r[name], crept), color=color, linewidth=1.6)
    for ax in (stress, strain):
        ax.set_xscale("log")
        ax.set_xlim(0.01, 30)
        _ticks(ax.xaxis, (0.01, 0.1, 1, 10))
    stress.axhline(r["steady stress"], color=GREY, linewidth=0.8, linestyle="--")
    write(stress, 0.012, r["steady stress"] + 0.013, "steady creep, $s/P$", ha="left")
    stress.set_ylim(0.98, 1.42)
    write(stress, 0.012, STIFFER - 0.035, "there before\nthe load", ha="left")
    write(stress, 0.35, 1.13, "formed under load", ha="left")
    strain.set_ylim(0, 1.08)
    write(strain, 0.012, 0.92, "there before the load", ha="left")
    write(strain, 0.75, 0.40, "formed under load", ha="left")
    for row in (f.wall(80.0, STRAIGHT), f.wall(100.0, STRAIGHT), f.wall(120.0, STRAIGHT)):
        at = row["plain"]["over the elastic strain"]
        if at > 0.01:
            line(strain, (at, 0), (at, 0.26), width=THIN, linestyle=":", color=GREY)
            write(strain, at, 0.30, f"{row['tension']:.0f} MPa", fontsize=7)
    return fig


def wall(f: Facts) -> Figure:
    """The straight wall at 120 MPa through its life, and the damage by the time of forming."""
    fig, (stress, strain, by_time) = figure(0.40, (1.0, 1.0, 1.1))
    graph_axes(stress, "(a) Stress of the face, MPa", "time, 1000 h")
    graph_axes(strain, "(b) Creep strain of the face, %", "time, 1000 h")
    graph_axes(by_time, "(c) Damage after 250 000 h", "time of forming, 1000 h")
    for name, color in (("before", AMBER), ("under load", BLUE)):
        run = f.results["histories"][name]
        hours = np.divide(run["hours"], 1000)
        stress.plot(hours, run["stress of the face"], color=color, linewidth=1.6)
        strain.plot(
            hours, np.multiply(100, run["creep strain of the face"]), color=color, linewidth=1.6
        )
    plain = 100 * f.wall(120.0, STRAIGHT)["plain"]["creep strain"]
    strain.plot([0, 250], [0, plain], color=GREY, linewidth=1.0, linestyle="--")
    write(strain, 170, 0.0096, "plain metal", ha="right")
    stress.axhline(120, color=GREY, linewidth=0.8, linestyle="--")
    write(stress, 245, 116.5, "$P$", ha="right")
    write(stress, 60, 160.5, "before the load", ha="left")
    write(stress, 130, 126.5, "under load", ha="left")
    stress.set_ylim(112, 164)
    for ax in (stress, strain):
        ax.set_xlim(0, 250)
        _ticks(ax.xaxis, (0, 100, 200))
    strain.set_ylim(0, 0.0125)
    for support, marker, style in ((STRAIGHT, "o", "-"), (BENDS, "s", "--")):
        row = f.wall(120.0, support)
        formed = [c["formed"] / 1000 for c in row["courses"] if c["formed"]]
        damage = [c["damage"] for c in row["courses"] if c["formed"]]
        by_time.plot(
            formed, damage, marker=marker, color=BLUE, linewidth=1.3, linestyle=style, **RING
        )
        by_time.plot(-12, row["courses"][0]["damage"], marker, color=AMBER, **RING)
        by_time.plot(FORMED / 1000, row["total form"]["damage"], marker, color=GREEN, **RING)
    by_time.set_yscale("log")
    by_time.set_ylim(8e-4, 2e-2)
    by_time.set_xlim(-25, 260)
    _ticks(by_time.xaxis, (0, 100, 200))
    _ticks(by_time.yaxis, (0.001, 0.003, 0.01))
    write(by_time, 32, 0.0095, "total form", ha="left")
    write(by_time, -18, 0.0135, "before", ha="left")
    write(by_time, 250, 0.0021, "straight", ha="right")
    write(by_time, 250, 0.00103, "free to bend", ha="right")
    return fig


def _cut_faces() -> tuple[np.ndarray, np.ndarray]:
    """The faces of the elements in the section across the tube, z = 0, and which are layer. Each
    face is a polygon that follows its three curved edges."""
    tube = model()
    nodes, cells = tube.solid.nodes, tube.solid.cells
    layer = in_layer(tube).reshape(len(cells), -1)[:, 0]
    middle = {(0, 1): 4, (1, 2): 5, (0, 2): 6, (0, 3): 7, (1, 3): 8, (2, 3): 9}
    way = np.linspace(0, 1, 7)[:-1, None]
    shares = np.hstack([(1 - way) * (1 - 2 * way), 4 * way * (1 - way), way * (2 * way - 1)])
    faces, kind = [], []
    for a, b, c in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
        flat = np.all(np.abs(nodes[cells[:, (a, b, c)]][..., 2]) < 1e-6, axis=1)
        edges = [
            nodes[cells[flat][:, (start, middle[min(start, end), max(start, end)], end)]]
            for start, end in ((a, b), (b, c), (c, a))
        ]
        faces.append(np.concatenate([shares @ edge for edge in edges], axis=1)[..., :2])
        kind.append(layer[flat])
    return np.concatenate(faces), np.concatenate(kind)


def _mesh(ax: Axes, faces: np.ndarray, layer: np.ndarray, width: float) -> None:
    fills = np.where(layer, LAYER, CUT)
    ax.add_collection(
        PolyCollection(faces, facecolors=list(fills), edgecolors=INK, linewidths=width)
    )


def tube_section() -> Figure:
    """The section across the tube through the axis of the branch, as the finite element model has
    it, and the flank at a larger scale. The branch stands upright."""
    fig, (whole, close) = figure(0.56, (0.9, 1.1))
    faces, layer = _cut_faces()
    upright = faces[..., ::-1]
    blank(whole, (-34, 40), (-31, 72), "(a) Section across the tube")
    for mirror in ([1, 1], [-1, 1]):
        _mesh(whole, upright * mirror, layer, 0.12)
    for angle in np.radians([-150, -115, -65, -30]):
        way = np.array([np.cos(angle), np.sin(angle)])
        arrow(whole, tuple(11 * way), tuple(19.6 * way), size=6, width=0.7, color=BLUE)
    write(whole, 0, -6, "$p$", color=BLUE)
    at = FLANK[[1, 0]]
    reach = 7.5
    corners = reach * np.array([(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)]) + at
    whole.plot(*corners.T, color=INK, linewidth=THIN)
    write(whole, at[0] + 9.5, at[1] + 7, "(b)", ha="left")
    point_to(whole, "branch", (17.5, 52), (31, 60))
    point_to(whole, "tube", (20, -14), (32, -24))
    blank(
        close,
        (at[0] - reach, at[0] + reach),
        (at[1] - reach, at[1] + 1.15 * reach),
        "(b) The flank",
    )
    _mesh(close, upright, layer, 0.35)
    close.plot(*at, "o", color=AMBER, markersize=5, zorder=5)
    turn = np.linspace(0, 2 * np.pi, 200)
    close.plot(
        at[0] + FLANK_REACH * np.cos(turn),
        at[1] + FLANK_REACH * np.sin(turn),
        color=AMBER,
        linewidth=1.4,
    )
    point_to(close, "flank", tuple(at), (at[0] + 4.6, at[1] + 5.2))
    point_to(
        close,
        "region of 4 mm",
        (at[0] + FLANK_REACH * np.cos(0.35), at[1] + FLANK_REACH * np.sin(0.35)),
        (at[0] + 5.4, at[1] + 2.9),
    )
    write(close, at[0] - 3.6, at[1] - 0.6, "metal", on=CUT)
    return fig


def tube(f: Facts) -> Figure:
    """The flank of the tube through its life, for each course of the layer."""
    fig, (stress, damage) = figure(0.44, (1.0, 1.1))
    graph_axes(stress, "(a) Stress of the layer at the flank, MPa", "time, 1000 h")
    graph_axes(damage, "(b) Creep damage of the layer there", "time, 1000 h")
    styles = {0.0: (AMBER, "-"), 2000.0: (BLUE, "-"), FORMED: (BLUE, "--"), 100000.0: (BLUE, ":")}
    for row in f.tube["courses"]:
        color, style = styles[row["formed"]]
        hours = np.divide(row["hours"], 1000)
        kept = hours >= 0.009
        stress.plot(
            hours[kept], np.array(row["stress"])[kept], color=color, linestyle=style, linewidth=1.6
        )
        damage.plot(hours, row["damage by then"], color=color, linestyle=style, linewidth=1.6)
    total = f.tube_total
    hours = np.divide(total["hours"], 1000)
    kept = hours >= 0.009
    stress.plot(hours[kept], np.array(total["stress"])[kept], color=GREEN, linewidth=1.3)
    damage.plot(hours, total["damage by then"], color=GREEN, linewidth=1.3)
    for ax in (stress, damage):
        ax.set_xlim(0, 250)
        _ticks(ax.xaxis, (0, 50, 100, 150, 200, 250))
    stress.set_ylim(108, 150)
    write(stress, 100, 146.5, "there before the load", ha="left")
    write(stress, 100, 133.5, "total form, 20 000 h", ha="left")
    write(stress, 100, 112, "formed under load", ha="left")
    write(damage, 150, 0.0056, "before the load", ha="right")
    write(damage, 185, 0.0030, "total form", ha="left")
    write(damage, 245, 0.0018, "formed under load in\n100 000, 20 000 and 2 000 h", ha="right")
    damage.set_ylim(0, 0.0072)
    return fig
