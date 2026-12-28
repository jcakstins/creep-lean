"""The paper's figures, each drawn from the stored results."""

from __future__ import annotations

import numpy as np
from matplotlib.ticker import FixedLocator, NullLocator, ScalarFormatter

from facts import Facts
from look import (
    ACCENT,
    ACCENT_LIGHT,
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
    """Growth load of a dwell against the relaxation ratio, for Norton creep, with the bound for
    any creep law."""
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
        line("solid: Norton creep", MUTED),
        mark("filled circle: maximum", MUTED),
        line("dotted: bound for any creep law, given final stress", MUTED, ":", 1.2),
        line("dashed: bound for any creep law, any final stress", CONTEXT, "--", 1.2),
        ncols=2,
        columnspacing=1.5,
    )
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 0.65)
    ax.set_xlabel(r"Stress at the end of the dwell over the initial stress, $\sigma(T)/\sigma_0$")
    ax.set_ylabel(r"$\Lambda \, / \, [(\sigma_0^2/E)^q \, T^{1-q}]$")
    return fig


def driving(f: Facts, height: float = 0.56):
    """Left: a single shallow crack against the creep exponent. Right: equal cracks against
    their spacing."""
    fig, (left, right) = figure(height, 2)
    single = f.cracks["single"]
    n = np.linspace(1, 12.5, 100)
    elastic, power = f.cracks["reference_factor"], f.cracks["exponent_power"]
    left.plot(n, elastic * n**power, color=ACCENT, linewidth=2.0)
    left.plot(
        [r["n"] for r in single],
        [r["factor"] for r in single],
        "o",
        color=ACCENT,
        markersize=7,
        **DOT,
    )
    left.axhline(elastic, color=CONTEXT, linewidth=1.2, linestyle="--")
    key(
        left,
        mark("filled circle: finite element analysis", ACCENT),
        line(f"solid: fit, ${elastic:.2f}\\,n^{{{power:g}}}$", ACCENT),
        line("dashed: elastic value, $(K/\\sigma)^2/a$", CONTEXT, "--", 1.2),
    )
    left.set_xlim(0, 12.8)
    left.set_ylim(0, 14)
    left.set_xlabel("Creep exponent, $n$")
    left.set_ylabel("Relative driving length, $R/a$")
    left.set_title("(a) Single crack", loc="left")

    top = f.results["exponent"]
    rows = [r for r in f.cracks["spaced"] if r["n"] == top]
    grid = np.geomspace(0.8, 60, 300)
    shallow = elastic * top**power
    right.plot(grid, np.minimum(shallow, top / (top + 1) * grid), color=CONTEXT, linewidth=1.4)
    right.plot(
        [r["spacing_over_depth"] for r in rows],
        [r["length_over_depth"] for r in rows],
        "o",
        color=ACCENT,
        markersize=7,
        **DOT,
    )
    right.text(4.6, 2.5, "governed by\nthe spacing", color=MUTED, ha="left", va="center")
    right.text(9.5, 13.4, "governed by the depth", color=MUTED, ha="left", va="center")
    right.set_xscale("log")
    right.set_yscale("log")
    right.set_xlim(0.8, 60)
    right.set_ylim(0.7, 17)
    _ticks(right.xaxis, (1, 2, 4, 8, 16, 48))
    _ticks(right.yaxis, (1, 2, 4, 8, 16))
    right.set_xlabel("Relative spacing, $s/a$")
    key(
        right,
        mark("filled circle: finite element analysis", ACCENT),
        line("solid: smaller of the two limits", CONTEXT, width=1.4),
    )
    right.set_title(f"(b) Array of cracks, $n = {top:g}$", loc="left")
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
        mark("filled circle: finite element analysis", ACCENT),
        line("solid: linear interpolation", ACCENT),
        area("shaded: crack tip in the layer", LAYER_SHADE),
        line("dashed: creep power at the depth of the tip", CONTEXT, "--", 1.2),
        ncols=2,
        columnspacing=1.5,
    )
    ax.set_xlim(0, 4.05)
    ax.set_ylim(0.85, 1.75)
    ax.set_xlabel("Relative depth of the crack, $a/t_L$")
    ax.set_ylabel(r"$C^* / (p \, R)$")
    return fig


def ending(f: Facts, height: float = 0.64):
    """Left: the critical depth against the thickness of the wall. Right: the life lost."""
    fig, (left, right) = figure(height, 2)
    end = f.results["fracture"]
    critical, lost = end["critical"], end["lost"]["walls"]
    colours = (CONTEXT, MUTED, ACCENT)
    names = ("1/3", "1/2", "2/3")
    for stress, depths, colour in zip(
        critical["stresses"], critical["depths"], colours, strict=True
    ):
        left.plot(critical["walls"], depths, color=colour, linewidth=2.0)
        left.axhline(1 - stress, color=colour, linewidth=1.2, linestyle="--", zorder=1)
    left.set_ylim(0, 0.8)
    left.set_ylabel("Critical depth, $a/T_w$")
    left.set_title("(a) Critical depth", loc="left")
    key(
        left,
        *(
            line(f"solid: $\\sigma/\\sigma_y$ = {name}", colour)
            for name, colour in zip(names, colours, strict=True)
        ),
        line("dashed: yield of the ligament", MUTED, "--", 1.2),
        area("shaded: collapse before fracture", LAYER_SHADE),
    )
    walls = [row["wall"] for row in lost]
    low, single, high = (
        [100 * row[name] for row in lost] for name in ("logarithms", "single", "lengths")
    )
    right.fill_between(walls, low, high, color=ACCENT_LIGHT, linewidth=0)
    right.plot(walls, high, color=ACCENT, linewidth=2.0)
    right.plot(walls, single, color=MUTED, linewidth=1.6, linestyle="--")
    right.set_ylim(0, 80)
    right.set_ylabel("Life lost by fracture (%)")
    right.set_title("(b) Life lost, $\\sigma/\\sigma_y$ = 1/2", loc="left")
    key(
        right,
        line("solid: upper limit", ACCENT),
        area("blue band: range between the limits", ACCENT_LIGHT),
        line("dashed: single shallow crack", MUTED, "--", 1.6),
        area("shaded: collapse before fracture", LAYER_SHADE),
    )
    for ax in (left, right):
        ax.axvspan(0.5, 1, color=LAYER_SHADE, linewidth=0, zorder=0)
        ax.set_xscale("log")
        ax.set_xlim(0.5, 20)
        _ticks(ax.xaxis, (0.5, 1, 2, 5, 10, 20))
        ax.set_xlabel("Relative wall thickness, $T_w/T^*$")
    return fig


def strong(f: Facts, height: float = 0.56):
    """K with a layer of higher strength over K without it."""
    fig, ax = figure(height)
    end = f.results["fracture"]
    strength = end["strength_ratio"]
    x = np.linspace(1, 4.05, 200)
    creep = f.layer["stress_ratio"]
    beyond = [r for r in f.cracks["layered"] if r["depth_over_layer"] > 1]
    for m, colour, points in (
        (strength, ACCENT, [(r["depth_over_layer"], r["over_bulk"]) for r in end["strong_layer"]]),
        (creep, CONTEXT, [(r["depth_over_layer"], r["over_uniform"]) for r in beyond]),
    ):
        ax.plot(x, 1 + (m - 1) / x, color=colour, linewidth=2.0)
        share = [(r["depth_over_layer"], 1 + (m - 1) * r["share"]) for r in end["layer_share"]]
        ax.plot(*zip(*share, strict=True), color=colour, linewidth=1.4, linestyle=":")
        ax.plot(
            [a for a, _ in points],
            [ratio**0.5 for _, ratio in points],
            "o",
            color=colour,
            markersize=6,
            **DOT,
        )
    ax.set_xlim(1, 4.1)
    ax.set_ylim(0.95, 2.85)
    ax.set_xlabel("Relative depth of the crack, $a/t_L$")
    ax.set_ylabel(r"$K / (Y \sigma \sqrt{\pi a})$")
    key(
        ax,
        area(f"blue: $M = {strength:.1f}$, at yield", ACCENT),
        area(f"grey: $M = {creep:.2f}$, in creep", CONTEXT),
        line("solid: bound, $1 + \\delta/a$", MUTED),
        line("dotted: exact, elastic edge crack", MUTED, ":", 1.4),
        mark("filled circle: finite element analysis", MUTED),
        ncols=2,
        columnspacing=1.5,
    )
    return fig


def implied(f: Facts, height: float = 0.56):
    """The bulk ductility that each crack past the layer implies, against the creep rate."""
    fig, ax = figure(height)
    rate = np.array(f.tests["implied"]["rate"])
    near, far = (f.implied(spacing) for spacing in (0, 1))
    first, second = f.tests["spacings"]
    measured, low = (100 * v for v in (f.results["ductility"]["bulk"], f.tests["low_ductility"]))
    for row, face in ((far, "white"), (near, ACCENT)):
        ax.plot(
            rate,
            100 * np.array(row["values"]),
            "o",
            markersize=6.5,
            markerfacecolor=face,
            markeredgecolor=ACCENT,
            markeredgewidth=1.1,
        )
    ax.axhline(measured, color=MUTED, linewidth=1.2, zorder=1)
    ax.axhline(low, color=MUTED, linewidth=1.2, linestyle="--")
    key(
        ax,
        mark(f"filled circle: crack spacing {first:.2g} mm", ACCENT),
        mark(f"empty circle: crack spacing {second:.2g} mm", ACCENT, empty=True),
        line(f"solid: measured value, {measured:.0f} %", MUTED, width=1.2),
        line(f"dashed: value for low creep rates, {low:.2g} %", MUTED, "--", 1.2),
        ncols=2,
        columnspacing=1.5,
    )
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(3e-7, 2e-4)
    ax.set_ylim(1.5, 200)
    _ticks(ax.yaxis, (2, 5, 10, 20, 50, 100))
    ax.set_xlabel(r"Mean creep rate of the test, $\varepsilon^c/t$ (1/h)")
    ax.set_ylabel(r"Implied bulk ductility, $\varepsilon_f$ (%)")
    return fig


def tests(f: Facts, height: float = 0.74):
    """Left: predicted against measured depth. Right: depth against growth load."""
    fig, (left, right) = figure(height, 2)
    t = f.tests
    deepest = np.array(t["deepest"])
    first, second = t["prediction"]["crowded"]
    closer, wider = t["spacings"]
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
        mark(f"filled circle: crack spacing {closer:.2g} mm", ACCENT),
        mark(f"empty circle: crack spacing {wider:.2g} mm", ACCENT, empty=True),
        mark("triangle: single crack", CONTEXT, "^"),
        line("dashed: predicted equals measured", CONTEXT, "--", 1.2),
        area("shaded: within a factor of two", BAND),
    )
    left.set_xlim(0.045, 0.5)
    left.set_ylim(0.06, 9)
    left.set_xlabel("Measured depth of the deepest crack (mm)")
    left.set_ylabel("Predicted depth (mm)")
    left.set_title("(a) Predicted and measured depth", loc="left")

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
        line("solid: predicted, crack array", ACCENT, width=1.6),
        line("dotted: predicted, single crack", ACCENT, ":", 1.6),
        line("dashed: linear fit to the circles", MUTED, "--", 1.1),
    )
    right.set_xlim(0, 8.7)
    right.set_ylim(0, 0.5)
    right.set_xlabel(r"Relative growth load, $\Lambda/\Lambda_{\min}$")
    right.set_ylabel("Depth of the deepest crack (mm)")
    right.set_title("(b) Depth against growth load", loc="left")
    left.set_xscale("log")
    left.set_yscale("log")
    _ticks(left.xaxis, (0.05, 0.1, 0.2, 0.4))
    _ticks(left.yaxis, (0.1, 0.2, 0.5, 1, 2, 5))
    return fig
