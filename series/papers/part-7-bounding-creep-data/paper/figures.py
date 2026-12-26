"""The figures of the paper that show results. They draw what results.json and pipe.json hold."""

from __future__ import annotations

import numpy as np
from matplotlib.collections import PolyCollection
from matplotlib.colors import to_rgba
from matplotlib.figure import Figure
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator
from paperkit import Context

import drawing
from drawing import AMBER, BLUE, CUT, GREY, INK, SMALL, THIN, figure, write
from facts import AT_CORNER, CREPT, QUANTITIES, Facts, facts
from part7.calculix import Model
from pipe import CORNER, faces, on_faces
from schematic import LAYER

RING = {"markeredgecolor": "white", "markeredgewidth": 0.7}


def _axes(ax, title: str = "", x: str = "", y: str = "") -> None:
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
    """The mesh of the pipe with a branch, and how its answers settle as the elements shrink."""
    model = Model.read(paper.sources.folder / "numerics/src/part7/branch.inp")
    fig, (whole, close, graph) = figure(0.44, (1.05, 0.92, 1.0))
    eye = np.array([-0.25, -0.65, -0.70]) / np.linalg.norm([0.25, 0.65, 0.70])
    view = _curved_faces(whole, model, eye, CORNER, 1000.0)
    drawing.blank(whole, *_limits(model.solid.nodes @ view), "(a) Mesh of the study")
    middle, half = np.array([84.0, 12, 20]) @ view, 36.0
    _curved_faces(close, model, eye, CORNER, 100.0)
    box = [(at - half, at + half) for at in middle]
    drawing.blank(close, *box, "(b) Where the bores meet")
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
    _axes(
        graph,
        "(c) Strain at the corner",
        "size $h$ of the elements, study = 1",
        "difference from the limit, %",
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
    """What a material can do and what the theorem allows, for the three quantities."""
    names = ("(a) Hoop strain, corner", "(b) Creep strain, corner", "(c) Hoop strain, far away")
    fig, panels = figure(0.37, (1.0, 1.0, 1.0))
    for panel, quantity, title in zip(panels, QUANTITIES, names, strict=True):
        most = max(f.row(factor, quantity)["bound"] for factor in (1.2, 2.0))
        for level, factor in ((1.0, 1.2), (0.0, 2.0)):
            row = f.row(factor, quantity)
            bad, bound = row["worst material found"], row["bound"]
            panel.fill_betweenx([level - 0.26, level + 0.26], bad, bound, color=CUT, linewidth=0)
            panel.plot([bound] * 2, [level - 0.3, level + 0.3], color=INK, linewidth=2)
            others = row["runs of CalculiX"].values()
            panel.plot(others, [level - 0.13] * len(others), "x", color=GREY, markersize=4.5)
            panel.plot(row["middle run"], level + 0.1, "o", color=BLUE, markersize=5.5, **RING)
            panel.plot(row["fast run"], level + 0.1, "s", color=BLUE, markersize=5.5, **RING)
            panel.plot(bad, level + 0.1, "D", color=AMBER, markersize=5.5, **RING)
        _axes(panel, title, "strain, %")
        panel.set_yticks([1, 0], ["$F=1.2$", "$F=2$"] if panel is panels[0] else ["", ""])
        panel.set_ylim(-0.6, 1.6)
        least = f.row(2.0, quantity)["middle run"]
        panel.set_xlim(least - 0.12 * (most - least), most + 0.06 * (most - least))
    handles = [
        Line2D([], [], marker="o", ls="", color=BLUE, label="middle run"),
        Line2D([], [], marker="s", ls="", color=BLUE, label="fast run"),
        Line2D([], [], marker="x", ls="", color=GREY, label="mixtures, CalculiX"),
        Line2D([], [], marker="D", ls="", color=AMBER, label="worst material found"),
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
    """The strain at failure of each tube over that of its fast run."""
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
        _axes(panel, title)
        panel.set_yscale("log")
        panel.set_ylim(0.03, 3.5)
        _plain_ticks(panel.yaxis, (0.05, 0.1, 0.2, 0.5, 1, 2))
        panel.set_xticks([])
        panel.spines["bottom"].set_visible(False)
    panels[0].set_ylabel("measured strain / fast run", fontsize=SMALL + 0.5)
    for panel in panels[1:]:
        panel.tick_params(labelleft=False)
    _legend(
        fig,
        [
            Line2D([], [], marker="o", ls="", color=BLUE, ms=4, label="tube, among the tests"),
            Line2D([], [], marker="o", ls="", color=BLUE, mfc="white", ms=4, label="tube, outside"),
            Line2D([], [], color=INK, linewidth=1, label="fast run"),
            Line2D([], [], color="#C9CED6", linewidth=2, label="from slow to fast run"),
        ],
    )
    return fig


def relaxation(results: dict) -> Figure:
    """Four relaxation runs with the limits from creep tests."""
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
        _axes(panel, f"({letter})", "time, h")
        panel.set_xscale("log")
        _plain_ticks(panel.xaxis, (0.001, 0.1, 10))
        panel.set_xlim(4e-4, 400)
        panel.set_ylim(140, 305)
        held = run["hours held before"]
        history = f"held {held:.0f} h,\nthen fixed" if held else "fixed at once"
        words = f"{run['creep strain before, %']:.2f} % creep\nbefore; {history}"
        write(panel, 0.06, 0.05, words, ha="left", va="bottom", transform=panel.transAxes)
    panels[0].set_ylabel("stress, MPa", fontsize=SMALL + 0.5)
    for panel in panels[1:]:
        panel.tick_params(labelleft=False)
    return fig


def damage(results: dict) -> Figure:
    """The creep damage in the carburised wall that can bend, against time."""
    wall = results["carburised wall"]
    rows = wall["at 200 MPa over time"] + [
        r for r in wall["rows"] if (r["tension"], r["wall"]) == (200.0, "is free to bend")
    ]
    fig, panels = figure(0.48, (1.0, 1.0))
    curves = (
        ("bound", {"color": INK, "linewidth": 1.8}, "bound"),
        ("worst material found", {"color": AMBER, "linewidth": 1.5}, "worst material found"),
        ("all fast", {"color": BLUE, "linewidth": 1.5}, "everything fast"),
        (
            "measured rates",
            {"color": GREY, "linewidth": 1.3, "linestyle": (0, (4, 2.5))},
            "measured layer, mean metal",
        ),
    )
    for panel, where, title in zip(
        panels, ("the layer", "the far face"), ("(a) Layer", "(b) Far face"), strict=True
    ):
        chosen = sorted((r for r in rows if r["damage of"] == where), key=lambda r: r["hours"])
        hours = np.array([0.0] + [r["hours"] / 1000 for r in chosen])
        values = {key: np.array([0.0] + [r[key] for r in chosen]) for key, *_ in curves}
        panel.fill_between(
            hours, values["worst material found"], values["bound"], color=CUT, linewidth=0
        )
        for key, style, _name in curves:
            panel.plot(hours, values[key], **style)
        _axes(panel, title, "time, 1000 h")
        panel.set_xlim(0, 51)
        panel.set_ylim(0, None)
    panels[0].axhline(1, color=GREY, linewidth=THIN)
    write(panels[0], 1.0, 1.03, r"$\omega=1$, a crack starts", ha="left", va="bottom")
    panels[0].set_ylabel(r"mean creep damage $\omega$", fontsize=SMALL + 0.5)
    _legend(fig, [Line2D([], [], **style, label=name) for _key, style, name in curves])
    return fig
