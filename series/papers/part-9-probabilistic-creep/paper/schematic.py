"""The drawing of the paper: the two ratios of a cast, and its damage from the reference curve."""

from __future__ import annotations

import numpy as np
from matplotlib.figure import Figure
from paperkit.drawing import AMBER, BLUE, GREY, THIN, arrow, figure, line, plot_axes, write

LIFE, DUCTILITY = 0.55, 0.75
"""The two ratios of the cast that is drawn."""


def _damage(time: np.ndarray | float) -> np.ndarray:
    """A damage curve whose rate falls to a constant."""
    return 0.17 * np.asarray(time) + 0.30 * (1 - np.exp(-np.asarray(time) / 0.45))


def model() -> Figure:
    fig, (test, part) = figure(0.46, (1.0, 1.0))
    plot_axes(test, "time", "creep strain", "(a) Creep test")
    for life, ductility, color, end, side in (
        (1.0, 1.0, BLUE, r"$L_0,\ \delta_0$", "left"),
        (LIFE, DUCTILITY, AMBER, r"$k L_0,\ y \delta_0$", "right"),
    ):
        line(test, (0, 0), (life, ductility), width=1.6, color=color)
        line(
            test,
            (life, 0),
            (life, ductility),
            (0, ductility),
            width=THIN,
            linestyle=":",
            color=GREY,
        )
        test.plot(life, ductility, "o", color=color, markersize=5, clip_on=False)
        shift = 0.03 if side == "left" else -0.03
        write(test, life + shift, ductility + 0.06, end, ha=side)
    write(test, 0.29, 0.50, r"cast, $\frac{y}{k} v_0$", ha="right")
    write(test, 0.60, 0.50, r"reference, $v_0$", ha="left")
    test.set_xlim(0, 1.32)
    test.set_ylim(0, 1.2)

    plot_axes(part, "time", "damage", "(b) Component")
    now = 0.8
    read = DUCTILITY / LIFE * now
    time = np.linspace(0, 1.55, 300)
    part.plot(time, _damage(time), color=BLUE, linewidth=1.6)
    value = float(_damage(read))
    line(part, (0, 0), (read, value), width=0.8, linestyle="--", color=GREY)
    slope = 0.17 + 0.30 / 0.45 * np.exp(-read / 0.45)
    line(part, (read - 0.42, value - 0.42 * slope), (read + 0.42, value + 0.42 * slope), width=0.9)
    for x, y in ((now, float(_damage(now))), (read, value)):
        line(part, (x, 0), (x, y), width=THIN, linestyle=":", color=GREY)
    part.plot(read, value, "o", color=BLUE, markersize=5)
    damage = value / DUCTILITY
    arrow(part, (read, value + 0.015), (read, damage - 0.01), size=7, width=0.8)
    part.plot(read, damage, "o", color=AMBER, markersize=5)
    write(part, read + 0.03, damage + 0.02, r"$D_{k,y}(T)$", ha="left")
    write(part, read + 0.03, (value + damage) / 2 + 0.01, r"$\div\ y$", ha="left")
    write(part, 1.5, float(_damage(1.5)) - 0.05, "$D(t)$")
    write(part, now, -0.035, "$T$")
    write(part, read, -0.035, r"$\frac{y}{k} T$")
    write(part, 0.50, 0.12, "chord", ha="left", color=GREY)
    write(part, 0.55, 0.45, "tangent", ha="right")
    part.set_xlim(0, 1.62)
    part.set_ylim(0, 0.76)
    part.xaxis.labelpad = 14
    return fig
