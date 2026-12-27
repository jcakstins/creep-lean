"""The drawings of the paper: the band, the body, the three fibres, the gap, the pipe with a branch,
the tube under pressure, the held bar and the carburised wall."""

from __future__ import annotations

from itertools import pairwise

import numpy as np
from matplotlib.axes import Axes
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.figure import Figure
from matplotlib.patches import Rectangle
from matplotlib.path import Path
from matplotlib.tri import Triangulation
from paperkit.drawing import (
    AMBER,
    BLUE,
    CENTRE,
    CUT,
    GREY,
    INK,
    OUTLINE,
    SMALL,
    THIN,
    area,
    arrow,
    axes_cross,
    blank,
    dimension,
    figure,
    ground,
    line,
    plot_axes,
    point_to,
    write,
)

from part7.tubes import steady_stress

LAYER = "#C9DAF2"


def scatter_band() -> Figure:
    """The band of creep data, and a structure whose points may lie anywhere in it."""
    fig, (graph, beam) = figure(0.40, (1.0, 1.25))
    x = np.linspace(0, 1, 50)
    low, high = 0.08 + 0.62 * x, 0.30 + 0.62 * x
    graph.fill_between(x, low, high, color=CUT, linewidth=0)
    graph.plot(x, high, color=INK, linewidth=1.3)
    graph.plot(x, low, color=INK, linewidth=1.3)
    rng = np.random.default_rng(3)
    tests = np.repeat(np.linspace(0.12, 0.9, 6), 3)
    place = rng.uniform(0.1, 0.9, 18)
    graph.plot(tests, 0.08 + 0.62 * tests + 0.22 * place, "o", color=BLUE, markersize=3.5)
    graph.plot(x, 0.19 + 0.62 * x + 0.075 * np.sin(11 * x), color=AMBER, linewidth=1.3)
    graph.set_xlim(0, 1.32)
    graph.set_ylim(0, 1.05)
    write(graph, 1.02, 0.93, r"$h(\sigma)$, fast", ha="left")
    write(graph, 1.02, 0.70, r"$g(\sigma)$, slow", ha="left")
    point_to(graph, "a material\nin the band", (0.55, 0.52), (0.30, 0.90))
    point_to(graph, "tests", (0.744, 0.65), (0.86, 0.30))
    plot_axes(graph, r"$\log\,\sigma$", r"$\log\,\dot{\varepsilon}^{\,c}$", "(a) Creep data")

    blank(beam, (-1.5, 11.0), (-3.4, 4.2), "(b) A structure made of that metal")
    top, bottom = 1.0, -1.0
    area(beam, np.array([(0, bottom), (8, bottom), (8, top), (0, top)]))
    ground(beam, (0, 1.6), (0, -1.6), depth=0.45, teeth=9)
    for place_ in np.linspace(0.4, 7.6, 10):
        arrow(beam, (place_, 2.1), (place_, 1.05), size=7, width=0.8)
    line(beam, (0.4, 2.1), (7.6, 2.1), width=0.8)
    write(beam, 4.0, 2.6, r"load $Q(t)$")
    line(beam, (0, 0), (8.6, 0), width=THIN, linestyle=CENTRE, color=GREY)
    for px, py in ((1.4, 0.55), (4.1, -0.5), (6.6, 0.45)):
        beam.plot(px, py, "o", color=BLUE, markersize=4)
    point_to(
        beam,
        "a point $i$ with the stress $\\sigma_i$\nand any creep rate from\n"
        r"$g(\sigma_i)$ to $h(\sigma_i)$",
        (4.1, -0.5),
        (4.6, -2.55),
    )
    line(beam, (8, 1.0), (9.0, 1.0), width=THIN, color=GREY)
    deflected = np.linspace(0, 8, 40)
    beam.plot(deflected, -0.9 * (deflected / 8) ** 2, color=AMBER, linewidth=1.1, linestyle="--")
    arrow(beam, (8.7, 0.0), (8.7, -0.9), size=7, width=0.9, color=AMBER)
    write(beam, 9.0, -0.5, r"$P(u)$", ha="left", color=INK)
    return fig


def move(point: np.ndarray, right: float, up: float) -> tuple[float, float]:
    return point[0] + right, point[1] + up


def body() -> Figure:
    """A body, its elements, and what is known at one integration point."""
    fig, (whole, element, cube) = figure(0.36, (1.35, 1.0, 1.0))
    blank(whole, (-1.6, 9.4), (-1.6, 7.4), "(a) Body")
    angle = np.linspace(0, 2 * np.pi, 200)
    radius = 1 + 0.10 * np.cos(2 * angle + 0.6) + 0.07 * np.sin(3 * angle)
    outline = np.column_stack([4 + 3.6 * radius * np.cos(angle), 3 + 2.6 * radius * np.sin(angle)])
    inner = [outline[::14]]
    for share in (0.68, 0.36):
        inner.append((outline[:: int(14 / share)] - [4, 3]) * share + [4, 3])
    nodes = np.concatenate([*inner, [[4, 3]]])
    mesh = Triangulation(*nodes.T)
    area(whole, outline)
    whole.triplot(mesh, color="#A9B0BB", linewidth=0.5)
    whole.plot(*np.vstack([outline, outline[:1]]).T, color=INK, linewidth=1.2)
    foot = outline[(outline[:, 1] < 1.0) & (np.abs(outline[:, 0] - 3.6) < 1.9)]
    low = foot[:, 1].min() - 0.05
    ground(whole, (5.4, low), (2.0, low), depth=-0.4, teeth=8)
    for share in (15, 24, 33):
        tip = outline[share]
        out = (tip - [4, 3]) / np.linalg.norm(tip - [4, 3])
        arrow(whole, tuple(tip), tuple(tip + 1.25 * out), size=8)
    write(whole, 8.7, 6.4, r"load $Q$")
    point_to(whole, r"volume $V$", (1.9, 3.6), (-0.4, 6.4))
    write(whole, 5.75, low - 0.2, "supports", ha="left")

    blank(element, (-1.3, 5.3), (-1.0, 5.2), "(b) Element")
    a, b, c, d = np.array([(0.2, 0.7), (3.0, 0.0), (4.7, 1.9), (2.0, 4.4)])
    area(element, np.array([a, b, d]))
    line(element, tuple(b), tuple(c), tuple(d), width=0.9)
    area(element, np.array([b, c, d]), face="#E1E5EA", linewidth=0.9)
    line(element, tuple(a), tuple(c), width=0.8, linestyle="--")
    corners = (a, b, c, d)
    for i in range(4):
        element.plot(*corners[i], "o", color=INK, markersize=3.5)
        for j in range(i):
            element.plot(*(corners[i] + corners[j]) / 2, "o", color=INK, markersize=2.6)
    for weights in np.full((4, 4), 0.14) + 0.45 * np.eye(4):
        element.plot(*(weights @ np.array(corners)), "x", color=BLUE, markersize=4.5)
    gauss = 0.14 * (a + b + c + d) + 0.45 * a
    point_to(
        element,
        "integration point $i$,\nweight $\\varphi_i$",
        tuple(gauss),
        (0.05, 4.6),
        ha="center",
    )
    point_to(element, "node", tuple(b), (4.0, -0.45))

    blank(cube, (-1.7, 4.6), (-1.6, 4.9), "(c) Point $i$")
    s, shift = 2.0, np.array([0.8, 0.7])
    low_right, high_right, high_left = np.array([(s, 0), (s, s), (0, s)])
    front = np.array([(0, 0), low_right, high_right, high_left])
    area(cube, front)
    area(
        cube,
        np.array([high_left, high_right, high_right + shift, high_left + shift]),
        face="#F6F7F9",
    )
    area(
        cube,
        np.array([low_right, high_right, high_right + shift, low_right + shift]),
        face="#E1E5EA",
    )
    side = np.array([s, s / 2]) + shift / 2
    arrow(cube, tuple(side), move(side, 1.1, 0))
    write(cube, *move(side, 1.45, 0), r"$\sigma_{xx}$")
    arrow(cube, move(side, 0.05, 0), move(side, 0.05, 0.75), width=0.8, size=7)
    write(cube, *move(side, 0.95, 0.85), r"$\sigma_{xy}$")
    up = np.array([s / 2, s]) + shift / 2
    arrow(cube, tuple(up), move(up, 0, 1.1))
    write(cube, *move(up, 0, 1.45), r"$\sigma_{yy}$")
    arrow(cube, move(up, 0, 0.03), move(up, 0.7, 0.03), width=0.8, size=7)
    face = np.array([s / 2, s / 2])
    arrow(cube, tuple(face), move(face, -0.95, -0.83))
    write(cube, *move(face, -1.35, -1.2), r"$\sigma_{zz}$")
    axes_cross(cube, (-1.4, -1.35), 0.7, ("$x$", "$y$"))
    return fig


def weak() -> Figure:
    """A body with a corner, tested with a displacement and with a weight."""
    fig, panels = figure(0.37, (1.0, 1.0))
    bend = np.linspace(np.pi, 3 * np.pi / 2, 20)
    corner = np.array([3.4, 2.6])
    fillet = corner + [0.5, 0.5] + 0.5 * np.column_stack([np.cos(bend), np.sin(bend)])
    outline = np.vstack([[(0, 0), (8, 0), (8, 2.6)], fillet[::-1], [(3.4, 6.4), (0, 6.4)]])

    for ax, title in zip(
        panels, ("(a) A test displacement $v$", "(b) A test weight $w$"), strict=True
    ):
        blank(ax, (-1.8, 10.4), (-1.5, 7.0), title)
        area(ax, outline)
        ground(ax, (0, 6.4), (0, 0), depth=0.45, teeth=14)
    test, weight = panels
    sides = [np.linspace(a, b, 25) for a, b in pairwise(outline)]
    shifted = np.vstack(sides)
    shifted[:, 1] -= 0.016 * shifted[:, 0] ** 1.9  # zero, with its slope, on the support
    test.plot(*shifted.T, color=BLUE, linewidth=1.2, linestyle=(0, (4, 2.2)))
    for x in np.linspace(4.6, 7.7, 5):
        arrow(test, (x, 3.75), (x, 2.65), size=7, width=0.9)
    line(test, (4.6, 3.75), (7.7, 3.75), width=0.9)
    write(test, 6.2, 4.25, r"traction $\bar{t}$ on $\Gamma_t$")
    arrow(test, (1.7, 5.2), (1.7, 4.1), size=7, width=0.9)
    write(test, 2.1, 4.6, "$f$", ha="left")
    write(test, 1.6, 1.3, r"$\Omega$")
    write(test, -1.0, 3.2, r"$\Gamma_u$", on="white")
    arrow(test, (8, 1.3), (9.3, 1.3), size=7, width=0.9)
    write(test, 9.65, 1.3, "$n$")
    arrow(test, (8, 0), tuple(shifted[24]), size=7, width=0.9, color=BLUE)
    write(test, 8.45, -0.5, "$v$", color=BLUE)

    grid = np.linspace(-2.2, 2.2, 160)
    x, y = np.meshgrid(corner[0] + grid, corner[1] + grid)
    height = np.maximum(1 - ((x - corner[0]) ** 2 + (y - corner[1]) ** 2) / 2.0**2, 0) ** 2
    inside = Path(outline).contains_points(np.column_stack([x.ravel(), y.ravel()]))
    height = np.where(inside.reshape(x.shape) & (height > 0), height, np.nan)
    shades = LinearSegmentedColormap.from_list("weight", [CUT, AMBER])
    weight.contourf(x, y, height, levels=np.linspace(0, 1, 12), cmap=shades, zorder=1.5)
    line(weight, *map(tuple, outline[2:-1]), width=OUTLINE, zorder=3)
    circle = corner + 2.0 * np.column_stack(
        [np.cos(np.linspace(0, 2 * np.pi, 200)), np.sin(np.linspace(0, 2 * np.pi, 200))]
    )
    within = Path(outline).contains_points(circle)
    rim = np.where(within[:, None], circle, np.nan)
    weight.plot(*rim.T, color=INK, linewidth=THIN, linestyle=(0, (4, 2.5)), zorder=3)
    point_to(weight, "$w$ largest\nat the corner", (3.35, 2.5), (6.6, 5.0))
    point_to(weight, "$w=0$ from here on", (3.4, 0.62), (4.6, -1.0))
    write(weight, 1.0, 5.4, r"$\omega(x,t)$")
    return fig


def three_fibres(slow: float) -> Figure:
    """Three fibres in tension, free to bend, in steady linear creep. The last creeps `slow` times
    as fast as the others: balance of force and moment and a plane section give its stresses."""
    outer = 6 / (5 + slow)
    stress = (outer, 3 - 2 * outer, outer)
    rate = (outer, 3 - 2 * outer, slow * outer)
    fig, (sketch, strain, tension) = figure(0.36, (1.5, 1.0, 1.0))
    blank(sketch, (-2.4, 10.4), (-2.6, 2.9), "(a) Three equal fibres")
    names = {1.0: "fibre 1", 0.0: "fibre 2", -1.0: "fibre 3, slow"}
    line(sketch, (-0.9, 0), (7.6, 0), width=THIN, linestyle=CENTRE, color=GREY)
    for y in names:
        area(
            sketch,
            np.array([(0, y - 0.24), (6, y - 0.24), (6, y + 0.24), (0, y + 0.24)]),
            face=LAYER if y < 0 else CUT,
        )
    for x in (-0.25, 6.0):
        area(sketch, np.array([(x, -1.5), (x + 0.25, -1.5), (x + 0.25, 1.5), (x, 1.5)]), face=GREY)
    arrow(sketch, (6.25, 0), (8.2, 0))
    arrow(sketch, (-0.25, 0), (-2.1, 0))
    write(sketch, 8.7, 0, "$N$")
    for y, name in names.items():
        write(sketch, 3.0, y, name, on=LAYER if y < 0 else CUT)
    dimension(sketch, (6.25, 0), (6.25, 1.0), "$b$", offset=-0.95, side=1)
    dimension(sketch, (6.25, -1.0), (6.25, 0), "$b$", offset=-0.95, side=1)
    write(sketch, 3.0, -2.1, "end plates stay flat, and may turn")

    for ax, title, values, label in (
        (strain, "(b) Creep rate", rate, r"$\dot{\varepsilon}\,/\,\dot{\varepsilon}_N$"),
        (tension, "(c) Stress", stress, r"$\sigma\,/\,\sigma_N$"),
    ):
        blank(ax, (-0.35, 2.25), (-1.75, 1.95), title)
        ax.set_aspect("auto")
        arrow(ax, (0, -1.5), (0, 1.7), width=0.8, size=7)
        write(ax, -0.14, 1.62, "$y$")
        for y, value in zip(names, values, strict=True):
            arrow(ax, (0, y), (value, y), width=1.1, size=8, color=BLUE if y < 0 else INK)
        write(ax, 1.0, -1.62, label)
        line(ax, (1, 1.3), (1, -1.3), width=0.8, linestyle="--", color=GREY)
        write(ax, 1.0, 1.5, "all three alike", color=GREY)
        for y, value in zip(names, values, strict=True):
            write(ax, max(value, 1) + 0.08, y, f"{value:.2f}", ha="left")
    line(strain, (rate[0], 1), (rate[2], -1), width=0.9)
    return fig


def gap() -> Figure:
    """The gap between one point of the trial run and the band, for one stress."""
    fig, (ax, words) = figure(0.44, (1.25, 1.0))
    x = np.linspace(0, 1.45, 200)
    slow, fast = 0.28 * x**3, 0.85 * x**3
    ax.fill_between(x, slow, fast, color=CUT, linewidth=0)
    ax.plot(x, slow, color=INK, linewidth=1.3)
    ax.plot(x, fast, color=INK, linewidth=1.3)
    trial = (1.18, 0.34)
    grid = np.linspace(0, 1.5, 3000)
    found = max(
        ((trial[0] - g) * (f * g**3 - trial[1]), g, f * g**3) for g in grid for f in (0.28, 0.85)
    )
    _, sx, sy = found
    ax.add_patch(
        Rectangle(
            (sx, trial[1]), trial[0] - sx, sy - trial[1], facecolor="#F3D9A4", edgecolor=AMBER
        )
    )
    ax.plot(*trial, "o", color=BLUE, markersize=6)
    ax.plot(sx, sy, "o", color=AMBER, markersize=6)
    for px, py in (trial, (sx, sy)):
        ax.plot([px, px], [0, py], color=GREY, linewidth=THIN, linestyle=(0, (4, 3)))
        ax.plot([0, px], [py, py], color=GREY, linewidth=THIN, linestyle=(0, (4, 3)))
    ax.set_xlim(0, 1.5)
    ax.set_ylim(0, 1.5)
    plot_axes(ax, "stress", "creep rate", "(a) One stress")
    ax.set_xticks([sx, trial[0]], ["$x$", r"$\hat\sigma$"], fontsize=SMALL + 1)
    ax.set_yticks([trial[1], sy], [r"$\hat r$", "$y$"], fontsize=SMALL + 1)
    ax.tick_params(length=0)
    write(ax, (sx + trial[0]) / 2, (sy + trial[1]) / 2, r"$\Phi$", fontsize=SMALL + 2)
    write(ax, 1.17, 1.40, "$h$", ha="right")
    write(ax, 1.42, 0.92, "$g$", ha="left")
    point_to(ax, "trial run", trial, (1.36, 0.16))
    point_to(ax, "worst partner\nin the band", (sx, sy), (0.42, 1.05))

    blank(words, (-1.7, 3.9), (-2.0, 3.1), "(b) Von Mises creep")
    ground_ = np.array([0.0, 0.0])
    p, q = np.array([2.6, 0.55]), np.array([0.7, 1.9])
    arrow(words, tuple(ground_), tuple(p), width=1.3)
    arrow(words, tuple(ground_), tuple(q), width=1.3, color=BLUE)
    both = p + q
    line(words, tuple(p), tuple(both), width=THIN, linestyle="--", color=GREY)
    line(words, tuple(q), tuple(both), width=THIN, linestyle="--", color=GREY)
    arrow(words, tuple(ground_), tuple(both), width=1.3, color=AMBER)
    write(words, 2.0, 0.1, r"$y\,\hat s$")
    write(words, -0.05, 1.45, r"$p\,\hat r$", ha="right")
    write(words, 1.55, 2.62, r"$y\,\hat s+p\,\hat r$")
    write(
        words, 1.1, -0.95, "The worst stress of size $p$ and rate of\nsize $y$ lie along this sum."
    )
    return fig


def ring(radius: float, start: float, stop: float) -> np.ndarray:
    """Points on a circle about the origin between two angles."""
    angle = np.linspace(start, stop, 120)
    return radius * np.column_stack([np.cos(angle), np.sin(angle)])


def spokes(ax: Axes, radius: float, length: float, angles: np.ndarray) -> None:
    """The pressure on a bore: arrows that end on it at right angles."""
    for angle in angles:
        out = np.array([np.cos(angle), np.sin(angle)])
        arrow(
            ax,
            tuple((radius - length) * out),
            tuple(0.995 * radius * out),
            size=6,
            width=0.7,
            color=BLUE,
        )


def wall_element(ax: Axes, title: str) -> None:
    """A small piece of the wall of a pipe, with the stresses along the wall, through it and along
    the pipe. The axis of the pipe is below it and runs away from the reader."""
    blank(ax, (-2.45, 3.0), (-2.75, 3.95), title)
    shift, half = np.array([0.85, 0.75]), 0.20
    inner, outer = 5.0, 6.8
    centre = np.array([0.0, -inner])
    low = ring(inner, np.pi / 2 + half, np.pi / 2 - half) + centre
    high = ring(outer, np.pi / 2 - half, np.pi / 2 + half) + centre
    area(ax, np.vstack([low, high]))
    area(ax, np.vstack([high, high[::-1] + shift]), face="#F6F7F9")
    side = np.array([low[-1], high[0], high[0] + shift, low[-1] + shift])
    area(ax, side, face="#E1E5EA")
    along = np.array([np.cos(half), -np.sin(half)])
    right, left = side.mean(axis=0), (low[0] + high[-1]) / 2
    arrow(ax, tuple(right), tuple(right + 1.15 * along))
    write(ax, *(right + 1.5 * along + [0, 0.02]), r"$\sigma_\theta$")
    arrow(ax, tuple(left), tuple(left + 1.0 * along * [-1, 1]))
    top = np.array([0, outer - inner]) + shift / 2
    arrow(ax, tuple(top), move(top, 0, 1.1))
    write(ax, *move(top, 0, 1.45), r"$\sigma_r$")
    face = np.array([0.0, (outer - inner) / 2])
    arrow(ax, tuple(face), tuple(face - 1.15 * shift))
    write(ax, *(face - 1.5 * shift), r"$\sigma_z$")
    for x in (-0.55, 0.0, 0.55):
        foot = np.array([x, np.sqrt(inner**2 - x**2) - inner])
        arrow(ax, move(foot, -0.14 * x, -0.9), tuple(foot), size=6, width=0.7, color=BLUE)
    write(ax, 0.75, -0.75, "$p$", color=BLUE)


def _along(shape: dict, depth: float = 0.0) -> np.ndarray:
    """The left half of the upper wall in the section through both axes, without a layer of this
    depth on its outer face."""
    pipe, leg, fillet = shape["pipe"], shape["branch"], shape["fillet"] + depth
    outer, b_outer = pipe["outside"] - depth, leg["outside"] - depth
    bend = np.linspace(0, np.pi / 2, 12)
    low = -b_outer - fillet
    rounded = np.column_stack([low + fillet * np.sin(bend), outer + fillet * (1 - np.cos(bend))])
    return np.vstack(
        [
            [(-pipe["half_length"], outer)],
            rounded,
            [(-b_outer, leg["end"]), (-leg["inside"], leg["end"])],
            [(-leg["inside"], pipe["inside"]), (-pipe["half_length"], pipe["inside"])],
        ]
    )


def _across(shape: dict, depth: float = 0.0) -> np.ndarray:
    """The section across the pipe through the axis of the branch, without a layer of this depth.

    The rounded corner touches the branch at the height of its centre and the pipe on the line from
    the axis to its centre."""
    pipe, leg, fillet = shape["pipe"], shape["branch"], shape["fillet"] + depth
    outer, b_outer, top = pipe["outside"] - depth, leg["outside"] - depth, leg["end"]
    start = np.arcsin((b_outer + fillet) / (outer + fillet))
    stop = np.arcsin(leg["inside"] / pipe["inside"])
    centre = (outer + fillet) * np.array([np.sin(start), np.cos(start)])
    right = ring(fillet, 3 * np.pi / 2 - start, np.pi) + centre
    return np.vstack(
        [
            ring(outer, np.pi / 2 + start, 5 * np.pi / 2 - start),
            right,
            [(b_outer, top), (leg["inside"], top)],
            ring(pipe["inside"], 5 * np.pi / 2 - stop, np.pi / 2 + stop),
            [(-leg["inside"], top), (-b_outer, top)],
            right[::-1] * [-1, 1],
        ]
    )


def branch(shape: dict) -> Figure:
    """The pipe with a branch, in section and end view, with its dimensions in mm, and a piece of
    its wall."""
    fig, (side, end, piece) = figure(0.40, (1.5, 0.84, 0.86))
    pipe, leg = shape["pipe"], shape["branch"]
    outer, inner, long = pipe["outside"], pipe["inside"], pipe["half_length"]
    b_outer, b_inner, top = leg["outside"], leg["inside"], leg["end"]
    blank(side, (-275, 300), (-152, 262), "(a) Section along the pipe")
    fillet, wall_side = shape["fillet"], _along(shape)
    area(side, wall_side, hatch="////")
    area(side, wall_side * [-1, 1], hatch="////")
    area(
        side,
        np.array([(-long, -outer), (long, -outer), (long, -inner), (-long, -inner)]),
        hatch="////",
    )
    line(side, (-b_inner, top), (b_inner, top), width=THIN)
    for x in (-long, long):
        line(side, (x, inner), (x, -inner), width=THIN)
    line(side, (-long - 18, 0), (long + 18, 0), width=THIN, linestyle=CENTRE, color=GREY)
    line(side, (0, -outer - 14), (0, top + 14), width=THIN, linestyle=CENTRE, color=GREY)
    for x in (-170, -80, 115, 190):
        arrow(side, (x, inner - 34), (x, inner - 1), size=6, width=0.7, color=BLUE)
        arrow(side, (x, 34 - inner), (x, 1 - inner), size=6, width=0.7, color=BLUE)
    for y in (120, 155):
        arrow(side, (6, y), (b_inner - 1, y), size=6, width=0.7, color=BLUE)
        arrow(side, (-6, y), (1 - b_inner, y), size=6, width=0.7, color=BLUE)
    write(side, 122, 20, "$p$ = 30 MPa inside", color=BLUE)
    for y in (90, -90):
        arrow(side, (long, y), (long + 34, y), size=7, width=0.9)
        arrow(side, (-long, y), (-long - 34, y), size=7, width=0.9)
    for x in (-38.5, 38.5):
        arrow(side, (x, top), (x, top + 34), size=7, width=0.9)
    point_to(side, "corner", (b_inner, inner), (58, 44))
    point_to(side, f"R{fillet:.0f}", (b_outer + 2.5, outer + 2.5), (88, 126))
    dimension(side, (-long, -outer), (long, -outer), f"{2 * long:.0f}", offset=-34, side=1)
    dimension(side, (long, 0), (long, top), f"{top:.0f}", offset=-56, side=1, gap=1)

    blank(end, (-150, 130), (-152, 262), "(b) Section across")
    area(end, _across(shape), hatch="////")
    spokes(end, inner, 27, np.radians([-160, -110, -70, -20, 15, 45, 135, 160]))
    for y in (120, 155):
        arrow(end, (6, y), (b_inner - 1, y), size=6, width=0.7, color=BLUE)
        arrow(end, (-6, y), (1 - b_inner, y), size=6, width=0.7, color=BLUE)
    piece_of_wall = np.vstack([ring(inner, 3.02, 3.26), ring(outer, 3.26, 3.02)])
    area(end, piece_of_wall, face=LAYER, linewidth=0.9)
    point_to(end, "(c)", (-(inner + outer) / 2, 0), (-128, 60))
    line(end, (-b_inner, top), (b_inner, top), width=THIN)
    line(end, (-outer - 14, 0), (outer + 14, 0), width=THIN, linestyle=CENTRE, color=GREY)
    line(end, (0, -outer - 14), (0, top + 14), width=THIN, linestyle=CENTRE, color=GREY)
    for size_, angle in ((outer, -0.72), (inner, -2.4)):
        tip = size_ * np.array([np.cos(angle), np.sin(angle)])
        arrow(end, (0, 0), tuple(tip), width=THIN, size=6)
        write(end, *(0.47 * tip), f"R{size_:.0f}", on="white")
    dimension(end, (-b_outer, top), (b_outer, top), f"Ø{2 * b_outer:.0f}", offset=42, side=1)
    dimension(end, (-b_inner, top), (b_inner, top), f"Ø{2 * b_inner:.0f}", offset=13, side=1)
    wall_element(piece, "(c) Piece of the wall")
    return fig


def thin_tube(shape: dict, flank: np.ndarray, reach: float) -> Figure:
    """The boiler tube with a branch and a layer outside, and the layer beside the branch at a
    larger scale. `flank` and `reach` are the region there whose damage is asked for."""
    fig, (side, end, close) = figure(0.47, (1.25, 0.92, 0.88))
    pipe, leg, depth = shape["pipe"], shape["branch"], shape["layer"]["depth"]
    outer, inner, long = pipe["outside"], pipe["inside"], pipe["half_length"]
    b_outer, b_inner, top = leg["outside"], leg["inside"], leg["end"]
    drawn = 4 * depth  # the layer would be thinner than its outline
    blank(side, (-86, 95), (-47, 100), "(a) Section along the tube")
    for mirror in ([1, 1], [-1, 1]):
        area(side, _along(shape) * mirror, face=BLUE, linewidth=0.8)
        area(side, _along(shape, drawn) * mirror, hatch="////", linewidth=0.5)
    for low, high, style in (
        (-outer, -inner, {"face": BLUE}),
        (drawn - outer, -inner, {"hatch": "////"}),
    ):
        box = np.array([(-long, low), (long, low), (long, high), (-long, high)])
        area(side, box, linewidth=0.8 if "face" in style else 0.5, **style)
    line(side, (-b_inner, top), (b_inner, top), width=THIN)
    for x in (-long, long):
        line(side, (x, inner), (x, -inner), width=THIN)
    line(side, (-long - 7, 0), (long + 7, 0), width=THIN, linestyle=CENTRE, color=GREY)
    line(side, (0, -outer - 6), (0, top + 6), width=THIN, linestyle=CENTRE, color=GREY)
    for x in (-54, -32, 32, 54):
        arrow(side, (x, 9), (x, inner - 0.4), size=6, width=0.7, color=BLUE)
        arrow(side, (x, -9), (x, 0.4 - inner), size=6, width=0.7, color=BLUE)
    write(side, 43, 4.5, "$p$", color=BLUE)
    for x, y, right, up in ((long, 22.7, 11, 0), (-long, 22.7, -11, 0), (long, -22.7, 11, 0)):
        arrow(side, (x, y), (x + right, y + up), size=7, width=0.9)
    arrow(side, (-long, -22.7), (-long - 11, -22.7), size=7, width=0.9)
    for x in (-17, 17):
        arrow(side, (x, top), (x, top + 11), size=7, width=0.9)
    side.plot(b_inner, inner, "o", color=AMBER, markersize=5, zorder=5)
    point_to(side, "edge of\nthe bores", (b_inner, inner), (52, 62))
    point_to(side, "layer", (-45, outer), (-52, 47))
    dimension(side, (-long, -outer), (long, -outer), f"{2 * long:.0f}", offset=-12, side=1)
    dimension(side, (long, 0), (long, top), f"{top:.0f}", offset=-18, side=1, gap=1)

    blank(end, (-40, 40), (-47, 100), "(b) Section across")
    area(end, _across(shape), face=BLUE, linewidth=0.8)
    area(end, _across(shape, drawn), hatch="////", linewidth=0.5)
    spokes(end, inner, 9, np.radians([-150, -115, -65, -30, 20, 160]))
    line(end, (-b_inner, top), (b_inner, top), width=THIN)
    line(end, (-outer - 6, 0), (outer + 6, 0), width=THIN, linestyle=CENTRE, color=GREY)
    line(end, (0, -outer - 6), (0, top + 6), width=THIN, linestyle=CENTRE, color=GREY)
    dimension(end, (-b_outer, top), (b_outer, top), f"Ø{2 * b_outer:g}", offset=13, side=1)
    dimension(end, (-b_inner, top), (b_inner, top), f"Ø{2 * b_inner:g}", offset=4, side=1)
    for size_, angle in ((outer, -0.62), (inner, -2.35)):
        tip = size_ * np.array([np.cos(angle), np.sin(angle)])
        arrow(end, (0, 0), tuple(tip), width=THIN, size=6)
        write(end, *(0.62 * tip), f"R{size_:g}", on="white")
    window = 6.4
    x, y = flank[1], flank[0]  # the branch stands upright here
    corners = window * np.array([(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)]) + [x, y]
    end.plot(*corners.T, color=INK, linewidth=THIN)
    write(end, x + 10.5, y + 7, "(c)", ha="left")

    blank(close, (x - window, x + window), (y - 1.35 * window, y + 1.5 * window), "(c) The flank")
    area(close, _across(shape), face=BLUE, linewidth=0.9)
    area(close, _across(shape, depth), hatch="////", linewidth=0.7)
    turn = np.linspace(0, 2 * np.pi, 200)
    circle = np.array([x, y]) + reach * np.column_stack([np.cos(turn), np.sin(turn)])
    in_wall = Path(_across(shape)).contains_points(circle)
    close.plot(*np.where(in_wall[:, None], circle, np.nan).T, color=AMBER, linewidth=1.4)
    close.plot(x, y, "o", color=AMBER, markersize=5, zorder=5)
    point_to(close, "flank", (x, y), (x + 4.3, y + 4.6))
    point_to(close, f"R{shape['fillet']:g}", (x + 0.35, y - 1.0), (x + 4.6, y + 0.6))
    on_pipe = pipe["outside"] - depth / 2
    height = y - 6.0
    point_to(
        close,
        f"layer,\n{depth:g} mm",
        (float(np.sqrt(on_pipe**2 - height**2)), height),
        (x + 5.0, y - 3.0),
    )
    write(close, x - 1.2, y - 6.6, "metal", on=CUT)
    arrow(close, (x, y), (x - 0.72 * reach, y - 0.69 * reach), width=THIN, size=6)
    write(close, x - 1.3, y - 1.3, f"{reach:g} mm", on=CUT)
    return fig


def _along_tube(ax: Axes, ratio: float, reach: float) -> None:
    """The section along the axis of a long tube with closed ends, broken in the middle. Its axis
    lies level with the centre of the section across, at the same scale."""
    half, cap = 2.6, 0.45
    blank(ax, (-half - 0.12, half + 0.12), (-reach, reach), "(b) Section along the axis")
    through = np.linspace(ratio, 1, 30)
    wave = 0.07 * np.sin(2 * np.pi * (through - 1) / (ratio - 1))
    for sign in (1, -1):
        upper = np.column_stack([0.10 * sign + wave, through])
        lower = np.column_stack([0.10 * sign + wave[::-1], -through[::-1]])
        end, bore = half * sign, (half - cap) * sign
        outline = [upper, [(bore, 1), (bore, -1)], lower, [(end, -ratio), (end, ratio)]]
        area(ax, np.vstack(outline), hatch="////", linewidth=0)
        line(ax, *upper, width=THIN)
        line(ax, *lower, width=THIN)
        line(ax, tuple(upper[0]), (end, ratio), (end, -ratio), tuple(lower[-1]))
        line(ax, tuple(upper[-1]), (bore, 1), (bore, -1), tuple(lower[0]))
        for x in (0.55, 1.1, 1.65):
            for up in (1, -1):
                foot, tip = (x * sign, 0.64 * up), (x * sign, 0.995 * up)
                arrow(ax, foot, tip, size=6, width=0.7, color=BLUE)
        for y in (-0.45, 0.45):
            arrow(ax, (bore - 0.36 * sign, y), (bore, y), size=6, width=0.7, color=BLUE)
    write(ax, 0.55, 0.30, "$p$", color=BLUE)
    line(ax, (-half - 0.12, 0), (half + 0.12, 0), width=THIN, linestyle=CENTRE, color=GREY)
    centre, at = (1 + ratio) / 2, 1.1
    box = np.array([(-1, -1), (1, -1), (1, 1), (-1, 1)]) * 0.14 + np.array([at, centre])
    area(ax, box, face=LAYER, linewidth=0.9)
    for sign in (1, -1):
        arrow(ax, (at + 0.14 * sign, centre), (at + 0.62 * sign, centre), size=8)
    write(ax, at + 0.82, centre, r"$\sigma_z$", on=CUT)
    plug = (half - cap / 2, -0.75)
    ax.plot(*plug, "o", color=INK, markersize=2.5)
    line(ax, plug, (half - cap / 2, -1.74), width=THIN)
    write(ax, half + 0.05, -1.88, "closed end", ha="right")
    cut = -1.38
    for sign in (1, -1):
        line(ax, (cut, 1.72 * sign), (cut, 1.95 * sign), width=1.6)
        arrow(ax, (cut, 1.9 * sign), (cut + 0.4, 1.9 * sign), size=7, width=0.9)
        write(ax, cut - 0.2, 1.88 * sign, "A")
    line(ax, (cut, -1.72), (cut, 1.72), width=THIN, linestyle=CENTRE, color=GREY)


def thick_tube(ratio: float, exponent: float) -> Figure:
    """A thick tube under pressure, and its stresses at the first loading and in steady creep."""
    reach = ratio + 0.42
    fig, (across, along, graph) = figure(0.36, (2 * reach, 5.44, 4.6))
    blank(across, (-reach, reach), (-reach, reach), "(a) Section A–A")
    area(
        across,
        np.vstack([ring(ratio, 0, 2 * np.pi), ring(1, 2 * np.pi, 0)]),
        hatch="////",
        linewidth=0,
    )
    for size_ in (ratio, 1):
        line(across, *ring(size_, 0, 2 * np.pi))
    line(across, (-reach, 0), (reach, 0), width=THIN, linestyle=CENTRE, color=GREY)
    line(across, (0, -reach), (0, reach), width=THIN, linestyle=CENTRE, color=GREY)
    spokes(across, 1, 0.36, np.radians([20, 45, 70, 110, 135, 160, 180 + 70, -70, 180]))
    write(across, -0.32, 0.30, "$p$", color=BLUE)
    for size_, angle, name in ((ratio, -0.45, "$b$"), (1, -2.55, "$a$")):
        tip = ring(size_, angle, angle)[0]
        arrow(across, (0, 0), tuple(tip), width=THIN, size=6)
        write(across, *(0.6 * tip), name, on="white")
    middle, half, deep = np.radians(45), 0.11, 0.14
    centre = (1 + ratio) / 2
    piece = [
        ring(centre - deep, middle - half, middle + half),
        ring(centre + deep, middle + half, middle - half),
    ]
    area(across, np.vstack(piece), face=LAYER, linewidth=0.9)
    out = np.array([np.cos(middle), np.sin(middle)])
    turn = np.array([-out[1], out[0]])
    at = centre * out
    for sign in (1, -1):
        arrow(across, tuple(at + sign * deep * out), tuple(at + sign * (deep + 0.33) * out), size=8)
        tip = at + sign * (0.14 + 0.36) * turn
        arrow(across, tuple(at + sign * 0.14 * turn), tuple(tip), size=8)
    write(across, *(at + 0.62 * out), r"$\sigma_r$")
    write(across, *(at + 0.55 * turn + 0.44 * out), r"$\sigma_\theta$")

    _along_tube(along, ratio, reach)

    radius = np.linspace(1, ratio, 100)
    names = (r"$\sigma_\theta$", r"$\sigma_z$", r"$\sigma_r$")
    steady = steady_stress(ratio, exponent, radius)
    first = steady_stress(ratio, 1.0, radius)
    for name, creeping, elastic, color in zip(
        names, steady, first, (BLUE, INK, AMBER), strict=True
    ):
        graph.plot(radius, elastic, color=color, linewidth=1.0, linestyle="--")
        graph.plot(radius, creeping, color=color, linewidth=1.5)
        write(graph, ratio + 0.02, creeping[-1], name, ha="left")
    graph.axhline(0, color=GREY, linewidth=THIN)
    graph.set_xlim(1, ratio)
    graph.tick_params(labelsize=SMALL)
    graph.set_xticks([1, 1.2, 1.4, ratio], ["1", "1.2", "1.4", f"{ratio:.2f}"])
    graph.grid(False)
    graph.set_xlabel(r"radius $r/a$", fontsize=SMALL + 1)
    graph.set_ylabel(r"stress $\sigma/p$", fontsize=SMALL + 1)
    graph.set_title(f"(c) Stress, $b/a={ratio:.2f}$", loc="left", fontsize=SMALL + 1)
    return fig


def wall(thickness: float, layer: float) -> Figure:
    """The carburised wall: its section with the layer, the two supports, and the band by depth."""
    fig, (straight, bent, rates) = figure(0.46, (1.0, 1.0, 1.05))
    scale = 1.0
    for ax, title in ((straight, "(a) Stays straight"), (bent, "(b) Free to bend")):
        blank(ax, (-1.7, 5.3), (-4.6, 4.6), title)
    deep, thin = 2.6 * scale, 0.42
    area(straight, np.array([(0, -2.8), (deep, -2.8), (deep, 2.8), (0, 2.8)]))
    area(straight, np.array([(0, -2.8), (thin, -2.8), (thin, 2.8), (0, 2.8)]), face=LAYER)
    for y, sign in ((2.8, 1), (-2.8, -1)):
        area(
            straight,
            np.array(
                [
                    (-0.15, y),
                    (deep + 0.15, y),
                    (deep + 0.15, y + 0.28 * sign),
                    (-0.15, y + 0.28 * sign),
                ]
            ),
            face=GREY,
        )
        arrow(straight, (deep / 2, y + 0.28 * sign), (deep / 2, y + 1.35 * sign))
        for x in (-0.45, deep + 0.45):
            line(straight, (x, y - 0.35), (x, y + 0.6), width=1.0)
            straight.plot(
                x + (0.14 if x < 0 else -0.14),
                y + 0.14 * sign,
                "o",
                markersize=3.6,
                markerfacecolor="white",
                markeredgecolor=INK,
                markeredgewidth=0.8,
            )
    write(straight, deep / 2 + 0.3, 4.35, r"$\sigma_N$", ha="left")
    dimension(straight, (0, -1.7), (deep, -1.7), f"{thickness:g} mm", offset=0.001, side=1)
    point_to(straight, f"layer,\n{layer:g} mm", (thin / 2, 1.6), (-1.05, 0.7))
    point_to(straight, "metal", (1.6, 0.9), (4.2, 1.5))

    turn = np.linspace(-0.42, 0.42, 60)
    middle = 6.8
    centre = np.array([deep / 2 - middle, 0.0])

    def at(radius: float, angle: np.ndarray | float) -> np.ndarray:
        return centre + radius * np.column_stack(
            [np.cos(np.atleast_1d(angle)), np.sin(np.atleast_1d(angle))]
        )

    inner, outer = middle - deep / 2, middle + deep / 2
    for r_in, r_out, face in ((inner, outer, CUT), (inner, inner + thin, LAYER)):
        area(bent, np.vstack([at(r_in, turn), at(r_out, turn[::-1])]), face=face)
    for sign in (1, -1):
        end = 0.42 * sign
        cap = np.vstack(
            [
                at(inner - 0.15, end),
                at(outer + 0.15, end),
                at(outer + 0.15, end + 0.04 * sign),
                at(inner - 0.15, end + 0.04 * sign),
            ]
        )
        area(bent, cap, face=GREY)
        tip = at(middle, end + 0.04 * sign)[0]
        arrow(bent, tuple(tip), (tip[0], tip[1] + 1.2 * sign))
    write(bent, 1.4, 4.35, r"$\sigma_N$")
    point_to(bent, "far face:\nstretched\nmore", (deep - 0.05, 0.0), (4.35, 0.2))
    point_to(bent, "layer", (0.2, 0.3), (-1.05, 0.9))

    depth = [0, layer, layer, thickness]
    rates.set_yscale("log")
    top, low = [2.0, 2.0, 2.0, 2.0], [1 / 968, 1 / 968, 0.5, 0.5]
    rates.fill_between(depth, low, top, color=CUT, linewidth=0)
    rates.fill_between(depth[:2], low[:2], top[:2], color=LAYER, linewidth=0)
    rates.plot(depth, top, color=INK, linewidth=1.3)
    rates.plot(depth, low, color=INK, linewidth=1.3)
    rates.plot([0, layer], [1 / 22] * 2, color=BLUE, linewidth=1.6)
    rates.plot([layer, thickness], [1, 1], color=BLUE, linewidth=1.6)
    rates.set_xlim(0, thickness)
    rates.set_ylim(3e-4, 8)
    rates.set_yticks([1e-3, 1e-2, 1e-1, 1], ["1/1000", "1/100", "1/10", "1"])
    rates.minorticks_off()
    rates.set_xticks([0, 1, 2, 3])
    rates.tick_params(labelsize=SMALL)
    rates.set_xlabel("depth, mm", fontsize=SMALL + 1)
    rates.set_ylabel("creep rate at one stress,\nmetal = 1", fontsize=SMALL + 1)
    rates.set_title("(c) What the data allow", loc="left", fontsize=SMALL + 1)
    point_to(rates, "one test\nof a layer", (0.18, 1 / 22), (1.15, 0.05))
    point_to(rates, "band", (0.12, 0.004), (1.0, 0.003))
    write(rates, 1.75, 4.2, "band of the metal, factor 2")
    return fig


def supports(ax: Axes) -> None:
    """A bar in tension under a dead load, held by an elastic structure, and held rigidly."""
    blank(ax, (-1.6, 15.5), (-12.6, 3.4), "(a) Three supports")
    for name, y in (
        ("dead load", 0.0),
        ("held by a spring, $Z > 1$", -5.0),
        ("fixed, $Z = 1$", -10),
    ):
        ground(ax, (0, y + 1.2), (0, y - 1.2), depth=0.6, teeth=6)
        area(ax, np.array([(0, y - 0.45), (8, y - 0.45), (8, y + 0.45), (0, y + 0.45)]))
        write(ax, 0.3, y + 1.75, name, ha="left")
        if y == 0:
            arrow(ax, (8, y), (11.4, y))
            write(ax, 12.4, y, r"$F$")
            continue
        end = 8.0
        if "spring" in name:
            end = 13.0
            turns = np.linspace(8.7, 12.3, 12)
            coil = [(x, y + 0.55 * (-1) ** i) for i, x in enumerate(turns)]
            line(ax, (8, y), (8.4, y), *coil, (12.6, y), (end, y), width=0.9)
        ground(ax, (end, y - 1.2), (end, y + 1.2), depth=0.6, teeth=6)


def held_bar() -> Figure:
    """A bar held at a fixed length, and what its stress does."""
    fig, (bar, graph) = figure(0.30, (1.15, 1.0))
    blank(bar, (-1.2, 11.5), (-2.4, 2.4), "(a) A bar held at a fixed length")
    ground(bar, (0, 1.4), (0, -1.4), depth=0.45, teeth=7)
    ground(bar, (9, -1.4), (9, 1.4), depth=0.45, teeth=7)
    area(bar, np.array([(0, -0.42), (9, -0.42), (9, 0.42), (0, 0.42)]))
    line(bar, (-0.6, 0), (9.6, 0), width=THIN, linestyle=CENTRE, color=GREY)
    write(bar, 4.5, 0.95, r"$\sigma(t)/E+c(t)+a(t)=\mathrm{const.}$")
    dimension(bar, (0, -0.42), (9, -0.42), "length fixed", offset=-0.9, side=1)
    time = np.linspace(0, 1, 100)
    for rate, color in ((2.0, INK), (30.0, INK), (7.0, AMBER)):
        graph.plot(time, (1 + rate * time) ** -0.25, color=color, linewidth=1.3)
    graph.set_xlim(0, 1.25)
    graph.set_ylim(0.25, 1.1)
    write(graph, 1.02, 0.76, "slow edge", ha="left")
    write(graph, 1.02, 0.42, "fast edge", ha="left")
    write(graph, 1.02, 0.595, "test", ha="left")
    plot_axes(graph, "$t$", r"$\sigma$", "(b) Its stress")
    return fig
