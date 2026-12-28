"""The figures of the paper that show results. They draw what results.json and pipe.json hold."""

from __future__ import annotations

import numpy as np
from matplotlib.collections import PolyCollection
from matplotlib.colors import to_rgba
from matplotlib.figure import Figure
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator
from paperkit import Context, drawing
from paperkit.drawing import (
    AMBER,
    BLUE,
    CUT,
    GREEN,
    GREY,
    INK,
    SMALL,
    THIN,
    figure,
    graph_axes,
    write,
)

import schematic
from facts import (
    AT_CORNER,
    BELOW,
    BENDS,
    BRITTLER,
    CREPT,
    EDGE,
    FLANK,
    QUANTITIES,
    REGIONS,
    STRAIGHT,
    Facts,
    facts,
    redistribution_time,
    share_that_matters,
    straight_rate,
)
from part7.calculix import Model
from part7.carburised import BULK_MODULUS, LAYER_SLOWER, amplification
from pipe import CORNER, faces, on_faces
from schematic import LAYER

RELATIVE_TIME = r"$t / t_{\mathrm{red}}$"
RING = {"markeredgecolor": "white", "markeredgewidth": 0.7}


def _plain_ticks(axis, places: tuple[float, ...]) -> None:
    axis.set_major_locator(FixedLocator(places))
    axis.set_minor_locator(NullLocator())
    axis.set_major_formatter(FuncFormatter(lambda value, _at: f"{value:g}"))


def _curved_faces(ax, model: Model, eye: np.ndarray, near: np.ndarray, reach: float) -> np.ndarray:
    """The outer faces of the elements within `reach` of a point as `eye` sees them, with their true
    curved shape. Returns what turns a place into one on the paper."""
    up = np.array([1.0, 0, 0]) - eye[0] * eye
    paper = np.stack([np.cross(up, eye), up], axis=1) / np.linalg.norm(up)
    sides = faces(model.solid.cells)
    _, first, number = np.unique(
        np.sort(sides[:, :3], axis=1), axis=0, return_index=True, return_counts=True
    )
    corners = model.solid.nodes[sides[first[number == 1]]]
    corners = corners[np.linalg.norm(corners - near, axis=-1).min(axis=1) < reach]
    # each face is drawn as nine flat pieces
    small = [[(i, j), (i + 1, j), (i, j + 1)] for i in range(3) for j in range(3 - i)]
    small += [[(i + 1, j), (i + 1, j + 1), (i, j + 1)] for i in range(2) for j in range(2 - i)]
    two = np.reshape(small, (-1, 2)) / 3
    shares = np.column_stack([two, 1 - two.sum(axis=1)])
    pieces = on_faces(corners, shares).reshape(len(corners), -1, 3, 3)
    normal = np.cross(pieces[:, :, 1] - pieces[:, :, 0], pieces[:, :, 2] - pieces[:, :, 0])
    normal /= np.linalg.norm(normal, axis=-1, keepdims=True)
    way = np.linspace(0, 1, 7)[:-1]
    around = np.stack([1 - way, way, 0 * way], axis=1)
    outline = on_faces(corners, np.concatenate([np.roll(around, k, axis=1) for k in range(3)]))
    light = np.array([-0.35, -0.5, -0.8]) / np.linalg.norm([0.35, 0.5, 0.8])
    # the two cuts, y = 0 and z = 0, lie in front of everything else
    cut = np.any(np.all(np.abs(corners[..., 1:]) < 1e-6, axis=1), axis=1)
    polygons, fills, lines = [], [], []
    for face in np.lexsort(((corners @ eye).mean(axis=1), cut)):
        if np.max(normal[face] @ eye) <= 0:
            continue
        for piece, bright in zip(pieces[face], normal[face] @ light, strict=True):
            shade = to_rgba(LAYER if cut[face] else str(0.70 + 0.28 * max(0, bright)))
            polygons.append(piece @ paper)
            fills.append(shade)
            lines.append(shade)
        polygons.append(outline[face] @ paper)
        fills.append((0, 0, 0, 0))
        lines.append(to_rgba(INK))
    ax.add_collection(PolyCollection(polygons, facecolors=fills, edgecolors=lines, linewidths=0.2))
    return paper


def mesh(paper: Context) -> Figure:
    """The mesh of the branched pipe, and the convergence of the strains with the element size."""
    model = Model.read(paper.sources.folder / "numerics/src/part7/pipe.inp")
    fig, (whole, close, graph) = figure(0.44, (1.05, 0.92, 1.0))
    eye = np.array([-0.25, -0.65, -0.70]) / np.linalg.norm([0.25, 0.65, 0.70])
    view = _curved_faces(whole, model, eye, CORNER, 1000.0)
    drawing.blank(whole, *_limits(model.solid.nodes @ view), "(a) Mesh")
    middle, half = np.array([84.0, 12, 20]) @ view, 36.0
    _curved_faces(close, model, eye, CORNER, 100.0)
    box = [(at - half, at + half) for at in middle]
    drawing.blank(close, *box, "(b) Corner")
    for ax, words, at, place in (
        (whole, "corner", CORNER, (0.02, 0.86)),
        (close, "corner", CORNER, (0.17, 0.16)),
    ):
        ax.plot(*(at @ view), "o", color=AMBER, markersize=4, **RING)
        ax.annotate(
            words,
            at @ view,
            place,
            textcoords="axes fraction",
            fontsize=SMALL,
            bbox={"facecolor": "white", "edgecolor": "none", "pad": 1.2},
            arrowprops={"arrowstyle": "-", "linewidth": THIN, "color": INK, "shrinkB": 2},
        )

    f = facts(paper)
    names = {AT_CORNER: ("hoop strain", BLUE), CREPT: ("creep strain", AMBER)}
    size = np.array([row["scale"] for row in f.meshes])
    for quantity, (name, color) in names.items():
        limit = f.converged[quantity].limit
        value = 100 * (np.array([r["middle run"][quantity] for r in f.meshes]) / limit - 1)
        graph.plot([*size, 0], [*value, 0], color=color, linewidth=1.3)
        graph.plot(size, value, "o", color=color, markersize=5, label=name, **RING)
    graph.plot(0, 0, "D", color=INK, markersize=5, clip_on=False, zorder=5, **RING)
    graph.annotate(
        "extrapolated",
        (0, 0),
        (0.28, 0.12),
        fontsize=SMALL,
        color=INK,
        va="center",
        arrowprops={"arrowstyle": "-", "linewidth": THIN, "color": GREY, "shrinkB": 4},
    )
    graph_axes(
        graph,
        "(c) Strain at the corner",
        "element size $h$, normalised",
        "difference from limit, %",
    )
    graph.set_xlim(0, 1.5)
    graph.set_ylim(None, 0.35)
    graph.legend(frameon=False, fontsize=SMALL, loc="lower left", handlelength=1)
    return fig


def _limits(points: np.ndarray) -> tuple[tuple[float, float], tuple[float, float]]:
    low, high = points.min(axis=0), points.max(axis=0)
    edge = 0.02 * (high - low)
    return tuple(zip(low - edge, high + edge, strict=True))


def bounds(f: Facts) -> Figure:
    """The computed strains of materials in the band and the bounds, for the three quantities."""
    names = ("(a) Hoop strain, corner", "(b) Creep strain, corner", "(c) Hoop strain, remote")
    fig, panels = figure(0.37, (1.0, 1.0, 1.0))
    for panel, quantity, title in zip(panels, QUANTITIES, names, strict=True):
        found = [f.row(factor, quantity) for factor in (1.2, 2.0)]
        most = max(row["bound"] / row["middle run"] for row in found)
        for level, factor in ((1.0, 1.2), (0.0, 2.0)):
            row = f.row(factor, quantity)
            unit = row["middle run"]
            bad, bound = row["worst material found"] / unit, row["bound"] / unit
            panel.fill_betweenx([level - 0.26, level + 0.26], bad, bound, color=CUT, linewidth=0)
            panel.plot([bound] * 2, [level - 0.3, level + 0.3], color=INK, linewidth=2)
            others = [value / unit for value in row["runs of CalculiX"].values()]
            panel.plot(others, [level - 0.13] * len(others), "x", color=GREY, markersize=4.5)
            panel.plot(1, level + 0.1, "o", color=BLUE, markersize=5.5, **RING)
            panel.plot(row["fast run"] / unit, level + 0.1, "s", color=BLUE, markersize=5.5, **RING)
            panel.plot(bad, level + 0.1, "D", color=AMBER, markersize=5.5, **RING)
        graph_axes(panel, title, "strain / reference solution")
        panel.set_yticks([1, 0], ["$F=1.2$", "$F=2$"] if panel is panels[0] else ["", ""])
        panel.set_ylim(-0.6, 1.6)
        panel.set_xlim(1 - 0.12 * (most - 1), most + 0.06 * (most - 1))
    handles = [
        Line2D([], [], marker="o", ls="", color=BLUE, label="reference"),
        Line2D([], [], marker="s", ls="", color=BLUE, label="fast solution"),
        Line2D([], [], marker="x", ls="", color=GREY, label="distributions, CalculiX"),
        Line2D([], [], marker="D", ls="", color=AMBER, label="most adverse found"),
        Line2D([], [], color=INK, linewidth=2, label="bound"),
    ]
    _legend(fig, handles)
    return fig


def _legend(fig: Figure, handles: list[Line2D]) -> None:
    fig.legend(
        handles=handles,
        loc="outside lower center",
        ncols=len(handles),
        frameon=False,
        fontsize=SMALL,
        handletextpad=0.4,
        columnspacing=1.4,
    )


def tubes(results: dict) -> Figure:
    """The strain at failure of each tube, normalised by that of its fast solution."""
    heats = results["published tests"]["strain at failure"]
    names = ("(a) Haynes 25, heat 1", "(b) Haynes 25, heat 2", "(c) N-155, thick")
    fig, panels = figure(0.42, (0.85, 1.6, 0.85))
    for panel, heat, title in zip(panels, heats, names, strict=True):
        each = {name: np.array(values) for name, values in heat["each tube"].items()}
        measured, among = each["measured over fast run"], each["among the tests"].astype(bool)
        order = np.lexsort((measured, ~among))
        place = np.arange(len(order))
        panel.vlines(place, each["slow run over fast run"][order], 1, color="#C9CED6", linewidth=2)
        panel.axhline(1, color=INK, linewidth=1.0)
        for inside in (True, False):
            chosen = among[order] == inside
            face = BLUE if inside else "white"
            panel.plot(
                place[chosen], measured[order][chosen], "o", color=BLUE, mfc=face, markersize=4
            )
        graph_axes(panel, title)
        panel.set_yscale("log")
        panel.set_ylim(0.03, 3.5)
        _plain_ticks(panel.yaxis, (0.05, 0.1, 0.2, 0.5, 1, 2))
        panel.set_xticks([])
        panel.spines["bottom"].set_visible(False)
    panels[0].set_ylabel("measured strain / fast solution", fontsize=SMALL + 0.5)
    for panel in panels[1:]:
        panel.tick_params(labelleft=False)
    _legend(
        fig,
        [
            Line2D([], [], marker="o", ls="", color=BLUE, ms=4, label="within range of tests"),
            Line2D([], [], marker="o", ls="", color=BLUE, mfc="white", ms=4, label="extrapolated"),
            Line2D([], [], color=INK, linewidth=1, label="fast solution"),
            Line2D([], [], color="#C9CED6", linewidth=2, label="slow to fast solution"),
        ],
    )
    return fig


def relaxation(results: dict) -> Figure:
    """Four relaxation tests with the limits from creep tests."""
    fig, panels = figure(0.42, (1.0,) * 4)
    for panel, letter, run in zip(
        panels, "abcd", results["relaxation tests"]["shown"], strict=True
    ):
        low, high = run["limits"]
        panel.fill_between(run["hours"], low, high, color=CUT, linewidth=0)
        for edge in (low, high):
            panel.plot(run["hours"], edge, color=INK, linewidth=1.0)
        if run["hours held before"] == 0:
            bare = run["lower limit without delayed strain"]
            panel.plot(run["hours"], bare, color=GREY, linewidth=1.0, linestyle=(0, (4, 2.5)))
        panel.plot(run["hours"], run["stress"], "o", color=BLUE, markersize=3.8, **RING)
        graph_axes(panel, f"({letter})", "time, h")
        panel.set_xscale("log")
        _plain_ticks(panel.xaxis, (0.001, 0.1, 10))
        panel.set_xlim(4e-4, 400)
        panel.set_ylim(140, 305)
        held = run["hours held before"]
        history = f"held {held:.0f} h,\nthen fixed" if held else "fixed\nimmediately"
        words = f"prior creep\n{run['creep strain before, %']:.2f} %; {history}"
        write(panel, 0.06, 0.05, words, ha="left", va="bottom", transform=panel.transAxes)
    panels[0].set_ylabel("stress, MPa", fontsize=SMALL + 0.5)
    for panel in panels[1:]:
        panel.tick_params(labelleft=False)
    return fig


def one_dwell(f: Facts) -> Figure:
    """The influence of the scatter in creep rate in one dwell, for three supports."""
    fig, (drawn, strain, spread) = figure(0.36, (0.95, 1.0, 1.0))
    schematic.supports(drawn)
    found = f.results["real loads"]["one dwell"]
    colors = {"dead load": AMBER, "Z = 3": GREEN, "Z = 1": BLUE}
    words = {"dead load": "dead load", "Z = 3": "$Z = 3$", "Z = 1": "$Z = 1$"}
    apart = {"dead load": 0, "Z = 3": 0.12, "Z = 1": -0.08}
    unit, elastic = redistribution_time(200.0), 200.0 / BULK_MODULUS
    time, last = np.array(found["hours"]) / unit, found["hours"][-1]
    dwell = [last / redistribution_time(stress) for stress in found["stress at the start"]]
    for name, color in colors.items():
        crept = np.array(found["creep strain at 200 MPa, %"][name]) / (100 * elastic)
        slow, middle, fast = crept
        strain.fill_between(time, slow, fast, color=color, alpha=0.18, linewidth=0)
        strain.plot(time, middle, color=color, linewidth=1.6)
        write(strain, 1.02 * time[-1], middle[-1], words[name], ha="left")
        ratio = found["fast over slow"][name]
        spread.plot(dwell, ratio, color=color, linewidth=1.6)
        write(spread, 1.15 * dwell[-1], ratio[-1] + apart[name], words[name], ha="left")
    graph_axes(strain, r"(b) Creep strain, $c E / \sigma_0$", RELATIVE_TIME)
    strain.set_xlim(0, 1.28 * time[-1])
    strain.set_ylim(0, None)
    graph_axes(spread, "(c) Ratio of creep strains", r"dwell time over $t_{\mathrm{red}}$")
    spread.set_xscale("log")
    spread.set_xlim(1e-3, 400)
    spread.set_ylim(1, 4.3)
    _plain_ticks(spread.xaxis, (0.001, 0.01, 0.1, 1, 10))
    return fig


TENSION = 100.0
"""The mean stress in MPa of the wall that is heated from one side."""


def heated_wall(f: Facts) -> Figure:
    """The creep damage in the carburised wall against the thermal stress."""
    fig, panels = figure(0.48, (1.0, 1.0))
    curves = (
        ("bound", {"color": INK, "linewidth": 1.8}, "bound"),
        ("worst material found", {"color": AMBER, "linewidth": 1.5}, "most adverse found"),
        (
            "middle run",
            {"color": GREY, "linewidth": 1.3, "linestyle": (0, (4, 2.5))},
            "reference rates",
        ),
    )
    for panel, where, title in zip(
        panels, ("the layer", "the far face"), ("(a) Layer", "(b) Opposite face"), strict=True
    ):
        for key, style, _ in curves:
            for dwells in (1, 25):
                rows = [row for part, row in f.heated_rows(dwells) if part == where]
                at = [row["thermal stress"] / TENSION for row in rows]
                look = style if dwells == 1 else {"color": style["color"], "ls": "", "marker": "o"}
                panel.plot(at, [row[key] for row in rows], **look, **(RING if dwells > 1 else {}))
        graph_axes(panel, title, r"thermal stress at the layer face, $\sigma_T / \sigma_N$")
        panel.set_yscale("log")
        panel.yaxis.set_minor_locator(NullLocator())
        panel.set_ylim(1e-5, 2)
        _plain_ticks(panel.xaxis, (-1, -0.5, 0, 0.5, 1))
    panels[0].set_ylabel("mean creep damage", fontsize=SMALL + 0.5)
    lines = [Line2D([], [], **style, label=label) for _, style, label in curves]
    lines.append(Line2D([], [], color=GREY, ls="", marker="o", label="25 dwells", **RING))
    panels[0].legend(handles=lines, fontsize=SMALL, frameon=False, loc="lower right")
    return fig


def damage(results: dict) -> Figure:
    """The creep damage in the carburised wall that is free to bend, against time."""
    wall = results["carburised wall"]
    rows = wall["at 200 MPa over time"] + [
        r for r in wall["rows"] if (r["tension"], r["wall"]) == (200.0, "is free to bend")
    ]
    fig, panels = figure(0.48, (1.0, 1.0))
    curves = (
        ("bound", {"color": INK, "linewidth": 1.8}, "bound"),
        ("worst material found", {"color": AMBER, "linewidth": 1.5}, "most adverse found"),
        ("all fast", {"color": BLUE, "linewidth": 1.5}, "upper-bound rates"),
        (
            "measured rates",
            {"color": GREY, "linewidth": 1.3, "linestyle": (0, (4, 2.5))},
            "measured layer, reference bulk",
        ),
    )
    for panel, where, title in zip(
        panels, ("the layer", "the far face"), ("(a) Layer", "(b) Opposite face"), strict=True
    ):
        chosen = sorted((r for r in rows if r["damage of"] == where), key=lambda r: r["hours"])
        time = np.array([0.0] + [r["hours"] / redistribution_time(200.0) for r in chosen])
        values = {key: np.array([0.0] + [r[key] for r in chosen]) for key, *_ in curves}
        panel.fill_between(
            time, values["worst material found"], values["bound"], color=CUT, linewidth=0
        )
        for key, style, _name in curves:
            panel.plot(time, values[key], **style)
        graph_axes(panel, title, RELATIVE_TIME)
        panel.set_xlim(0, 1.02 * time[-1])
        panel.set_ylim(0, None)
    panels[0].axhline(1, color=GREY, linewidth=THIN)
    write(panels[0], 0.07, 1.03, r"$\omega=1$, crack initiation", ha="left", va="bottom")
    panels[0].set_ylabel(r"mean creep damage $\omega$", fontsize=SMALL + 0.5)
    _legend(fig, [Line2D([], [], **style, label=name) for _key, style, name in curves])
    return fig


def by_share(f: Facts) -> Figure:
    """The creep damage in a wall against the area fraction of the layer."""
    fig, (bulk, layer) = figure(0.50, (1.0, 1.0))
    share = np.linspace(0, 0.45, 200)
    rows = {
        support: [
            r
            for r in f.shares["rows"]
            if (r["wall"], r["hours"], r["layer"]) == (support, 3e4, "all")
        ]
        for support in (STRAIGHT, BENDS)
    }
    bulk.axhspan(0.9, 1.1, color=CUT, linewidth=0)
    bulk.plot(100 * share, straight_rate(share), color=BLUE, linewidth=1.3)
    bulk.plot(
        100 * share, 1 + 1.5 * amplification(LAYER_SLOWER) * share, color=AMBER, linewidth=1.3
    )
    layer.plot(100 * share, BRITTLER * straight_rate(share), color=BLUE, linewidth=1.3)
    layer.axhline(1, color=GREY, linewidth=0.9)
    for support, color in ((STRAIGHT, BLUE), (BENDS, AMBER)):
        x = [100 * r["share"] for r in rows[support]]
        inside = [BRITTLER * r["in the layer"] for r in rows[support]]
        bulk.plot(x, [r["metal"] for r in rows[support]], "o", color=color, ms=4.5, **RING)
        layer.plot(x, inside, "o", color=color, ms=4.5, **RING)
    bent = [(100 * r["share"], BRITTLER * r["in the layer"]) for r in rows[BENDS]]
    layer.plot(*np.array(bent).T, color=AMBER, linewidth=0.9, linestyle=(0, (4, 2.5)), zorder=1)
    for ax, places, heights in (
        (bulk, f.bulk_threshold, {STRAIGHT: 0.23, BENDS: 0.11}),
        (layer, f.layer_threshold, {STRAIGHT: 0.15, BENDS: 0.13}),
    ):
        for support, color in ((STRAIGHT, BLUE), (BENDS, AMBER)):
            x = 100 * places[support]
            ax.annotate(
                f"{x:.1f} %",
                (x, 0),
                (x, heights[support]),
                xycoords=("data", "axes fraction"),
                textcoords=("data", "axes fraction"),
                fontsize=SMALL,
                color=INK,
                ha="center",
                arrowprops={"arrowstyle": "-|>", "color": color, "linewidth": 0.9, "shrinkB": 0},
            )
    write(bulk, 10.6, 1.0, "within 10 %", ha="center")
    write(layer, 22, 0.74, "uncarburised")
    fraction, ratio = "area fraction of the layer, %", "damage / uncarburised"
    graph_axes(bulk, "(a) Bulk, farthest sixth", fraction, ratio)
    graph_axes(layer, "(b) Layer", fraction, ratio)
    bulk.set_xlim(0, 13)
    bulk.set_ylim(0.5, 1.6)
    layer.set_xlim(0, 45)
    layer.set_ylim(0, 3.7)
    _legend(
        fig,
        [
            Line2D([], [], marker="o", color=AMBER, ms=4.5, label="free to bend"),
            Line2D([], [], marker="o", color=BLUE, ms=4.5, label="straight"),
            Line2D([], [], color=INK, linewidth=1.3, label="rule"),
            Line2D([], [], marker="o", ls="", color=INK, ms=4.5, label="transient solutions"),
        ],
    )
    return fig


def bar_tests(f: Facts) -> Figure:
    """The rule and published tests of bars, and the area fraction for a change of 10 %."""
    fig, (tests, chart) = figure(0.48, (1.0, 1.0))
    hollow, solid, thin = f.bar_groups
    range_ = [bar["amplification of the layer"] for bar in (hollow, *solid)]
    share = np.linspace(0, 0.6, 200)
    edges = [straight_rate(share, layer) for layer in (min(range_), max(range_))]
    tests.fill_between(100 * share, *edges, color=CUT, linewidth=0)
    for edge in edges:
        tests.plot(100 * share, edge, color=INK, linewidth=1.0)
    for bars, marker, face in (([hollow], "s", INK), (solid, "o", INK), ([thin], "o", "white")):
        x = [100 * bar["share"] for bar in bars]
        tests.plot(x, [1 / b["slower"] for b in bars], marker, color=INK, mfc=face, ms=5)
    tests.set_yscale("log")
    _plain_ticks(tests.yaxis, (0.1, 0.2, 0.5, 1))
    tests.set_xlim(0, 60)
    tests.set_ylim(0.08, 1.05)
    graph_axes(
        tests, "(a) Bars in tension", "area fraction of the layer, %", "creep rate / uncarburised"
    )
    point = 100 * hollow["share"], 1 / hollow["slower"]
    drawing.point_to(tests, "hollow bar", point, (47, 0.36))
    middle = solid[len(solid) // 2]
    point = 100 * middle["share"], 1 / middle["slower"]
    drawing.point_to(tests, "solid bars,\n0.138 mm", point, (22, 0.72))
    drawing.point_to(
        tests, "0.034 mm", (100 * thin["share"], 1 / thin["slower"]), (7.5, 0.16), ha="center"
    )

    layer = np.linspace(2.0, 14, 200)
    chart.axvspan(min(range_), max(range_), color=CUT, linewidth=0)
    for support, color in ((STRAIGHT, BLUE), (BENDS, AMBER)):
        chart.plot(layer, 100 * share_that_matters(layer, support), color=color, linewidth=1.4)
        for bars, marker in (([hollow], "s"), (solid, "o")):
            at = np.array([bar["amplification of the layer"] for bar in bars])
            y = 100 * share_that_matters(at, support)
            chart.plot(at, y, marker, color=color, ms=5, **RING)
    write(chart, 5.9, 2.35, "straight", ha="left")
    write(chart, 5.9, 0.42, "free to bend", ha="left")
    graph_axes(
        chart, "(b) Fraction for a change of 10 %", "$n(m-1)$ of the layer", "area fraction, %"
    )
    chart.set_xlim(2, 14)
    chart.set_ylim(0, 5)
    return fig


def by_depth(f: Facts) -> Figure:
    """The boiler tube with layers of several depths."""
    fig, (harm, creep) = figure(0.50, (1.0, 1.0))
    depth = [row["depth"] for row in f.depths]
    share = [100 * row["area share of the tube"] for row in f.depths]
    sites = ((FLANK, BLUE, "o"), (EDGE, AMBER, "s"), (BELOW, GREEN, "D"))
    for site, color, marker in sites:
        style = {"color": color, "marker": marker, "markersize": 5, "linewidth": 1.3, **RING}
        if site != BELOW:
            harm.plot(share, [r["with"]["damage"][site] for r in f.depths], **style)
        creep.plot(share, [f.tube_creep(r, site) for r in f.depths], **style)
    shares = np.linspace(0, 0.29, 100)
    creep.plot(100 * shares, straight_rate(shares), color=GREY, linewidth=1.3, zorder=1)
    harm.set_yscale("log")
    _plain_ticks(harm.yaxis, (0.001, 0.002, 0.005, 0.01, 0.02))
    graph_axes(harm, "", "area fraction of the layer, %", "mean creep damage")
    graph_axes(creep, "", "area fraction of the layer, %", "creep strain / uncarburised")
    for ax, title in ((harm, "(a) Damage after 250 000 h"), (creep, "(b) Creep strain")):
        ax.set_xlim(0, 29)
        top = ax.secondary_xaxis("top")
        top.set_xticks(share, ["", "", *(f"{x:g}" for x in depth[2:])])  # the first are too close
        top.tick_params(labelsize=SMALL, length=3)
        top.spines["top"].set_linewidth(0.8)
        top.set_xlabel("layer depth, mm", fontsize=SMALL + 0.5)
        ax.set_title(title, loc="left", fontsize=SMALL + 1, pad=8)
    creep.set_ylim(0, 1.1)
    _legend(
        fig,
        [
            Line2D([], [], color=color, marker=marker, ms=5, label=REGIONS[site])
            for site, color, marker in sites
        ]
        + [Line2D([], [], color=GREY, linewidth=1.3, label="rule, straight wall")],
    )
    return fig
