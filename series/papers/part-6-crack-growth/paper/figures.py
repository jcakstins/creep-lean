"""The paper's figures, each drawn from the stored results."""

from __future__ import annotations

import numpy as np
from matplotlib.ticker import FixedLocator, NullLocator, ScalarFormatter

from facts import Facts
from look import (
    ACCENT,
    BAND,
    CONTEXT,
    LAYER_SHADE,
    MUTED,
    area,
    figure,
    key,
    line,
    mark,
)

DOT = {"markeredgecolor": "white", "markeredgewidth": 0.8, "clip_on": False}


def _ticks(axis, values) -> None:
    """Plain numbers at `values` on a logarithmic axis."""
    axis.set_major_locator(FixedLocator(list(values)))
    axis.set_minor_locator(NullLocator())
    axis.set_major_formatter(ScalarFormatter())


def dwell(f: Facts, height: float = 0.62):
    """Growth load of a dwell against how far the stress relaxes, for Norton creep, under the
    bound that holds for any creep law."""
    fig, ax = figure(height)
    q, x = f.q, np.linspace(0.02, 0.9995, 800)
    place = {3.0: (0.045, 0.475), 5.0: (0.27, 0.345), f.results["exponent"]: (0.41, 0.285)}
    for n, colour in ((3.0, CONTEXT), (5.0, MUTED), (f.results["exponent"], ACCENT)):
        power = (n + 1) * q - n + 1
        curve = ((n - 1) / (x ** (1 - n) - 1)) ** (1 - q) * (1 - x**power) / power
        ax.plot(x, curve, color=colour, linewidth=2.0)
        worst = f.worst(n)
        ax.plot(worst["ratio"], worst["value"], "o", color=colour, markersize=7, **DOT)
        ax.text(*place[n], f"Norton, $n = {n:g}$", color=colour)
    ax.plot(x, ((1 - x**2) / 2) ** q, color=MUTED, linewidth=1.2, linestyle=":")
    ax.axhline(0.5**q, color=CONTEXT, linewidth=1.2, linestyle="--", zorder=1)
    key(
        ax,
        line("solid: Norton creep, by $n$", MUTED),
        mark("filled circle: the most growth", MUTED),
        line("dotted: bound for any creep law, this relaxation", MUTED, ":", 1.2),
        line("dashed: bound for any creep law, any relaxation", CONTEXT, "--", 1.2),
        ncols=2,
        columnspacing=1.5,
    )
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 0.65)
    ax.set_xlabel(r"Stress at the end of the dwell over the start, $\sigma(T)/\sigma_0$")
    ax.set_ylabel(r"$\Lambda \, / \, [(\sigma_0^2/E)^q \, T^{1-q}]$")
    return fig


def driving(f: Facts, height: float = 0.56):
    """Left: a single shallow crack against the creep exponent. Right: equal cracks against
    their spacing."""
    fig, (left, right) = figure(height, 2)
    single = f.cracks["single"]
    n = np.linspace(1, 12.5, 100)
    left.plot(n, f.cracks["reference_factor"] * n**0.46, color=ACCENT, linewidth=2.0)
    left.plot(
        [r["n"] for r in single],
        [r["factor"] for r in single],
        "o",
        color=ACCENT,
        markersize=7,
        **DOT,
    )
    left.axhline(f.cracks["reference_factor"], color=CONTEXT, linewidth=1.2, linestyle="--")
    key(
        left,
        mark("filled circle: finite elements", ACCENT),
        line("solid: fit, $3.95\\,n^{0.46}$", ACCENT),
        line("dashed: elastic value, $(K/\\sigma)^2/a$", CONTEXT, "--", 1.2),
    )
    left.set_xlim(0, 12.8)
    left.set_ylim(0, 14)
    left.set_xlabel("Creep exponent, $n$")
    left.set_ylabel("Driving length over depth, $R/a$")
    left.set_title("(a) One crack", loc="left")

    top = f.results["exponent"]
    rows = [r for r in f.cracks["spaced"] if r["n"] == top]
    grid = np.geomspace(0.8, 60, 300)
    shallow = f.cracks["reference_factor"] * top**0.46
    right.plot(grid, np.minimum(shallow, top / (top + 1) * grid), color=CONTEXT, linewidth=1.4)
    right.plot(
        [r["spacing_over_depth"] for r in rows],
        [r["length_over_depth"] for r in rows],
        "o",
        color=ACCENT,
        markersize=7,
        **DOT,
    )
    right.text(4.6, 2.5, "set by the\nspacing", color=MUTED, ha="left", va="center")
    right.text(9.5, 13.4, "set by the depth", color=MUTED, ha="left", va="center")
    right.set_xscale("log")
    right.set_yscale("log")
    right.set_xlim(0.8, 60)
    right.set_ylim(0.7, 17)
    _ticks(right.xaxis, (1, 2, 4, 8, 16, 48))
    _ticks(right.yaxis, (1, 2, 4, 8, 16))
    right.set_xlabel("Spacing over depth, $s/a$")
    key(
        right,
        mark("filled circle: finite elements", ACCENT),
        line("solid: the smaller of the two limits", CONTEXT, width=1.4),
    )
    right.set_title(f"(b) Equal cracks, $n = {top:g}$", loc="left")
    return fig


def layer(f: Facts, height: float = 0.5):
    """C* of a crack through the layer, over what the local creep power gives."""
    fig, ax = figure(height)
    rows = f.cracks["layered"]
    for inside in (True, False):
        part = [r for r in rows if (r["depth_over_layer"] < 1) == inside]
        ax.plot(
            [r["depth_over_layer"] for r in part],
            [r["over_uniform"] for r in part],
            "o-",
            color=ACCENT,
            linewidth=2.0,
            markersize=6,
            **DOT,
        )
    ax.axvspan(0, 1, color=LAYER_SHADE, linewidth=0)
    ax.text(0.5, 1.63, "tip in the layer", color=ACCENT, ha="center")
    ax.text(1.35, 1.63, "tip in the bulk", color=MUTED, ha="left")
    ax.axhline(1.0, color=CONTEXT, linewidth=1.2, linestyle="--", zorder=1)
    key(
        ax,
        mark("filled circle: finite elements", ACCENT),
        line("solid: joins the circles", ACCENT),
        area("shaded: crack tip in the layer", LAYER_SHADE),
        line("dashed: creep power at the depth of the tip", CONTEXT, "--", 1.2),
        ncols=2,
        columnspacing=1.5,
    )
    ax.set_xlim(0, 4.05)
    ax.set_ylim(0.85, 1.75)
    ax.set_xlabel("Depth of the crack over the layer, $a/t_L$")
    ax.set_ylabel(r"$C^* / (p \, R)$")
    return fig


def tests(f: Facts, height: float = 0.74):
    """Left: predicted against measured depth. Right: depth against growth load."""
    fig, (left, right) = figure(height, 2)
    t = f.tests
    deepest = np.array(t["deepest"])
    first, second = t["prediction"]["crowded"]
    equal = np.array([0.03, 9.0])
    left.fill_between(equal, equal / 2, equal * 2, color=BAND, linewidth=0)
    left.plot(equal, equal, color=CONTEXT, linewidth=0.9, linestyle="--")
    left.plot(deepest, t["prediction"]["single"], "^", color=CONTEXT, markersize=5.5, **DOT)
    for predicted, face in ((second, "white"), (first, ACCENT)):
        left.plot(
            deepest,
            predicted,
            "o",
            markersize=6,
            markerfacecolor=face,
            markeredgecolor=ACCENT,
            markeredgewidth=1.1,
        )
    key(
        left,
        mark("filled circle: neighbours at 0.42 mm", ACCENT),
        mark("empty circle: neighbours at 0.83 mm", ACCENT, empty=True),
        mark("triangle: one crack alone", CONTEXT, "^"),
        line("dashed: predicted equals measured", CONTEXT, "--", 1.2),
        area("shaded: within a factor of two", BAND),
    )
    left.set_xlim(0.045, 0.5)
    left.set_ylim(0.06, 9)
    left.set_xlabel("Deepest crack measured (mm)")
    left.set_ylabel("Depth predicted (mm)")
    left.set_title("(a) Predicted and measured", loc="left")

    load = np.array(t["loads"])
    unit = load.min()
    thick = np.array(t["thick"])
    grid = np.array(t["curves"]["load"]) / unit
    for row in t["curves"]["rows"]:
        if row["layer"] > 0.1:
            style = "-" if row["spacing"] == "crowded" else ":"
            right.plot(grid, row["depth"], style, color=ACCENT, linewidth=1.6)
    fit = t["line"]["thick"]
    right.plot(
        [0, 8.6],
        [fit["start"], fit["start"] + fit["slope"] * 8.6 * unit],
        color=MUTED,
        linewidth=1.1,
        linestyle="--",
    )
    right.plot(load[thick] / unit, deepest[thick], "o", color=ACCENT, markersize=6, **DOT)
    right.plot(load[~thick] / unit, deepest[~thick], "s", color=CONTEXT, markersize=5.5, **DOT)
    key(
        right,
        mark("circle: tests, 0.14 mm layers", ACCENT),
        mark("square: tests, thinner layers", CONTEXT, "s"),
        line("solid: predicted, neighbours", ACCENT, width=1.6),
        line("dotted: predicted, one crack alone", ACCENT, ":", 1.6),
        line("dashed: line fitted to the circles", MUTED, "--", 1.1),
    )
    right.set_xlim(0, 8.7)
    right.set_ylim(0, 0.5)
    right.set_xlabel(r"Growth load over the smallest, $\Lambda/\Lambda_{\min}$")
    right.set_ylabel("Depth of the deepest crack (mm)")
    right.set_title("(b) Depth and growth load", loc="left")
    left.set_xscale("log")
    left.set_yscale("log")
    _ticks(left.xaxis, (0.05, 0.1, 0.2, 0.4))
    _ticks(left.yaxis, (0.1, 0.2, 0.5, 1, 2, 5))
    return fig
