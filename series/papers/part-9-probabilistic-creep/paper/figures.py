"""The figures of the paper that show results. They draw what results.json and the data hold."""

from __future__ import annotations

import numpy as np
from matplotlib.figure import Figure
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator
from paperkit.drawing import (
    AMBER,
    BLUE,
    GREEN,
    GREY,
    INK,
    THIN,
    arrow,
    figure,
    graph_axes,
    line,
    write,
)

from facts import CONSTANT, HELD, PLATE, TUBE, Facts
from part9 import steel

RING = {"markeredgecolor": "white", "markeredgewidth": 0.7}
SHORT = {CONSTANT: "constant stress", TUBE: "tube", PLATE: "plate", HELD: "constant strain"}
COLORS = {CONSTANT: INK, TUBE: BLUE, PLATE: AMBER, HELD: GREEN}


def _ticks(axis, places: tuple[float, ...], words: tuple[str, ...] | None = None) -> None:
    axis.set_major_locator(FixedLocator(places))
    axis.set_minor_locator(NullLocator())
    names = dict(zip(places, words or [f"{place:g}" for place in places], strict=True))
    axis.set_major_formatter(FuncFormatter(lambda value, _at: names.get(value, "")))


def scatter(f: Facts) -> Figure:
    fig, (history, spread) = figure(0.50, (1.0, 1.0))
    graph_axes(history, "(a) Damage of the reference material", "time, h", "$D$")
    history.set_xscale("log")
    history.set_yscale("log")
    for name, color in COLORS.items():
        case = f.component(name)
        history.plot(case["hours"], case["history"], color=color, linewidth=1.6)
    for name, at, up in (
        (CONSTANT, 6, 0.42),
        (TUBE, 1.3, 0.50),
        (PLATE, 1.3, 1.9),
        (HELD, 9e4, 0.45),
    ):
        case = f.component(name)
        value = np.interp(np.log(at), np.log(case["hours"]), np.log(case["history"]))
        side = "right" if name == HELD else "left"
        write(history, at, np.exp(value) * up, SHORT[name], ha=side, color=INK)
    history.set_xlim(1, 1e5)
    history.set_ylim(1e-4, 10)
    _ticks(
        history.xaxis, (1, 10, 100, 1e3, 1e4, 1e5), ("1", "10", "100", "$10^3$", "$10^4$", "$10^5$")
    )
    _ticks(
        history.yaxis,
        (1e-4, 1e-3, 1e-2, 0.1, 1, 10),
        ("$10^{-4}$", "$10^{-3}$", "0.01", "0.1", "1", "10"),
    )

    graph_axes(spread, "(b) Standard deviation of $\\ln D$", r"weight of life, $\kappa$")
    weight = np.linspace(0, 1, 200)
    limit = f.scatter(CONSTANT)["limit"]
    spread.plot(weight, f.deviation(weight), color=INK, linewidth=1.4)
    spread.plot(weight, f.deviation_of_strength(weight), color=GREY, linewidth=1.2, linestyle="--")
    spread.axhline(limit, color=GREY, linewidth=1.0, linestyle=":")
    write(spread, 0.02, limit + 0.045, "upper limit", ha="left")
    write(spread, 0.60, 0.72, "power of time", ha="right")
    write(spread, 0.62, 0.30, "single strength", ha="left")
    for name, color in COLORS.items():
        row = f.scatter(name)
        spread.plot(row["weight of life"], row["deviation"], "o", color=color, markersize=7, **RING)
    for name, dx, dy, side in (
        (CONSTANT, -0.03, 0.0, "right"),
        (TUBE, -0.02, 0.08, "right"),
        (PLATE, 0.035, -0.03, "left"),
        (HELD, 0.0, -0.09, "center"),
    ):
        row = f.scatter(name)
        write(spread, row["weight of life"] + dx, row["deviation"] + dy, SHORT[name], ha=side)
    spread.set_xlim(0, 1.03)
    spread.set_ylim(0, 1.3)
    _ticks(spread.xaxis, (0, 0.25, 0.5, 0.75, 1))
    return fig


def tests(f: Facts) -> Figure:
    fig, (casts, factors) = figure(0.50, (1.0, 1.0))
    life, rate = steel.cast_factors()
    graph_axes(casts, "(a) Life ratio $k$", "creep rate ratio, $v / v_0$")
    casts.set_xscale("log")
    casts.set_yscale("log")
    span = np.array([0.03, 9.0])
    casts.plot(span, span ** -(steel.LIFE_EXPONENT / steel.RATE_EXPONENT), color=INK, linewidth=1.2)
    casts.plot(rate, life, "o", color=BLUE, markersize=6.5, **RING)
    write(casts, 0.5, 3.6, "single strength", ha="left")
    casts.set_xlim(0.02, 12)
    casts.set_ylim(0.1, 20)
    _ticks(casts.xaxis, (0.03, 0.1, 0.3, 1, 3, 10))
    _ticks(casts.yaxis, (0.1, 0.3, 1, 3, 10))

    tubes = f.results["tests"]["tubes"]
    others = [bar.scatter_factor for bar in steel.bars() if bar.cast != steel.REFERENCE_TUBE]
    groups = (
        ("bars, other casts", others, BLUE),
        ("bars, cast 796", tubes["of the bars of the same cast"], GREEN),
        ("tubes, cast 796", list(tubes["factors"].values()), AMBER),
    )
    graph_axes(factors, "(b) Scatter factor")
    factors.set_yscale("log")
    for place, (_, values, color) in enumerate(groups):
        values = np.sort(values)
        aside = 0.62 * ((np.arange(len(values)) * 0.618034) % 1 - 0.5) if len(values) > 12 else 0
        aside = aside if len(values) > 12 else np.linspace(-0.15, 0.15, len(values))
        factors.plot(place + aside, values, "o", color=color, markersize=5.5, **RING)
    factors.axhline(tubes["highest of bars"], color=GREY, linewidth=1.0, linestyle="--")
    factors.set_xlim(-0.5, 2.5)
    factors.set_ylim(0.5, 6)
    _ticks(factors.xaxis, (0, 1, 2), ("bars,\nother casts", "bars,\ncast 796", "tubes,\ncast 796"))
    _ticks(factors.yaxis, (0.5, 1, 2, 4))
    return fig


def holds(f: Facts) -> Figure:
    fig, (ax,) = figure(0.44)
    graph_axes(ax, "", "creep damage per cycle, cast 796 / other cast")
    ax.set_xscale("log")
    rows = sorted(f.results["tests"]["holds"], key=lambda row: (-row["hold"], row["cast"]))
    end, names = 60.0, []
    for place, row in enumerate(rows):
        ends = sorted((row["ratio of lives"], row["ratio of ductilities"]))
        line(
            ax, (ends[0], place), (ends[1], place), width=7, color="#C9DAF2", solid_capstyle="butt"
        )
        for name, key in (("L", "ratio of lives"), ("D", "ratio of ductilities")):
            outer = 1 / 1.09 if row[key] == ends[0] else 1.09
            write(ax, row[key] * outer, place, name, fontsize=7, color=GREY)
        if row["to"] is None or row["to"] > end:
            arrow(ax, (row["from"], place), (end, place), size=7, width=1.0, color=INK)
        else:
            line(ax, (row["from"], place), (row["to"], place), width=1.0)
        ax.plot(row["damage ratio"], place, "o", color=AMBER, markersize=6.5, **RING)
        minutes = f"{row['hold']:g} min"
        names.append(f"cast {row['cast']}, {minutes}")
    ax.axvline(1, color=GREY, linewidth=THIN, linestyle=":")
    ax.set_xlim(0.2, 70)
    ax.set_ylim(-0.6, len(rows) - 0.4)
    _ticks(ax.xaxis, (0.2, 0.5, 1, 2, 5, 10, 20, 50))
    _ticks(ax.yaxis, tuple(range(len(rows))), tuple(names))
    return fig
