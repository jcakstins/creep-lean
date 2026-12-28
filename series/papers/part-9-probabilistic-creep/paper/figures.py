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


DECADES = (1e-3, 1e-2, 0.1, 1, 10)


def _against_time(axis, title: str, name: str) -> None:
    graph_axes(axis, title, r"$t\,/\,t_{\mathrm{red}}$", name)
    axis.set_xscale("log")
    axis.set_xlim(DECADES[0], DECADES[-1])
    _ticks(axis.xaxis, DECADES, ("$10^{-3}$", "0.01", "0.1", "1", "10"))


def _curves(f: Facts, axis, key: str, words: dict[str, tuple[float, float]]) -> None:
    """A curve for each component against the time, with its name at a time and a height."""
    for name, color in COLORS.items():
        case = f.component(name)
        axis.plot(case["relative times"], case[key], color=color, linewidth=1.6)
        at, height = words[name]
        write(axis, at, height, SHORT[name], ha="left")


def history(f: Facts) -> Figure:
    fig, (stress, weight) = figure(0.50, (1.0, 1.0))
    _against_time(stress, "(a) Stress", r"$\sigma\,/\,\sigma_{\mathrm{ref}}$")
    _curves(
        f,
        stress,
        "stress",
        {CONSTANT: (1.4e-3, 0.80), TUBE: (1.8e-3, 1.27), PLATE: (6e-3, 1.82), HELD: (0.09, 0.52)},
    )
    stress.set_ylim(0, 2.2)
    _against_time(weight, "(b) Weight of life", r"$\kappa$")
    _curves(
        f,
        weight,
        "weights",
        {CONSTANT: (1.4e-3, 1.07), TUBE: (4e-3, 0.68), PLATE: (1.4e-3, 0.34), HELD: (0.06, 0.30)},
    )
    weight.set_ylim(0, 1.2)
    _ticks(weight.yaxis, (0, 0.25, 0.5, 0.75, 1))
    return fig


def scatter(f: Facts) -> Figure:
    fig, (course, spread) = figure(0.50, (1.0, 1.0))
    limit = f.scatter(CONSTANT)["limit"]
    _against_time(course, "(a) Against time", r"standard deviation of $\ln D$")
    _curves(
        f,
        course,
        "deviations",
        {CONSTANT: (1.4e-3, 0.99), TUBE: (6e-3, 0.72), PLATE: (1.4e-3, 0.32), HELD: (0.15, 0.90)},
    )
    for name, others in f.results["other loads"].items():
        for other, marker, size in zip(others, ("o", "x"), (6.5, 4.0), strict=True):
            course.plot(
                f.relative_times,
                other["deviations"],
                marker,
                color=COLORS[name],
                markerfacecolor="white",
                markersize=size,
                clip_on=False,
            )

    graph_axes(spread, "(b) Against the weight of life", r"$\kappa$")
    weight = np.linspace(0, 1, 200)
    spread.plot(weight, f.deviation(weight), color=INK, linewidth=1.4)
    spread.plot(weight, f.deviation_of_strength(weight), color=GREY, linewidth=1.2, linestyle="--")
    for name, color in COLORS.items():
        rows = [f.scatter(name, at) for at in f.relative_times]
        places = [row["weight of life"] for row in rows], [row["deviation"] for row in rows]
        spread.plot(*places, "o", color=color, markersize=6.5, **RING)
    for axis, at in ((course, 1.4e-3), (spread, 0.02)):
        axis.axhline(limit, color=GREY, linewidth=1.0, linestyle=":")
        write(axis, at, limit + 0.045, "upper limit", ha="left")
        axis.set_ylim(0, 1.3)
    write(spread, 0.56, 0.72, "power of time", ha="right")
    write(spread, 0.66, 0.34, "single strength", ha="left")
    spread.set_xlim(0, 1.03)
    _ticks(spread.xaxis, (0, 0.25, 0.5, 0.75, 1))
    return fig


def in_calculix(f: Facts) -> Figure:
    fig, (each, spread) = figure(0.50, (1.0, 1.0))
    design, higher = f.results["casts in calculix"]
    _against_time(each, "(a) Damage of each cast", "$D$")
    each.set_yscale("log")
    for curve, points in zip(design["damage"], design["damage in calculix"], strict=True):
        each.plot(design["relative times"], curve, color=INK, linewidth=0.8)
        each.plot(
            design["relative times in calculix"],
            points,
            "o",
            color=AMBER,
            markersize=4.2,
            clip_on=False,
            **RING,
        )
    each.axhline(1, color=GREY, linewidth=1.0, linestyle=":")
    write(each, 1.4e-3, 1.2, "failure", ha="left")
    _ticks(each.yaxis, (0.01, 0.1, 1))
    _against_time(spread, "(b) Scatter", r"standard deviation of $\ln D$")
    spread.plot(design["relative times"], design["deviations"], color=INK, linewidth=1.4)
    for load, size, color, edge in ((higher, 9.0, "white", AMBER), (design, 5.0, AMBER, "white")):
        spread.plot(
            load["relative times in calculix"],
            load["deviations in calculix"],
            "o",
            color=color,
            markeredgecolor=edge,
            markersize=size,
            clip_on=False,
        )
    of_test = f.results["casts"]["deviation of life"]
    spread.axhline(of_test, color=GREY, linewidth=1.0, linestyle=":")
    write(spread, 1.4e-3, of_test + 0.045, "constant stress", ha="left")
    spread.set_ylim(0, 1.3)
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
