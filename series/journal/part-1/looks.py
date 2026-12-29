"""How the graphs of the article look: told apart without colour, as they are when printed in black.

Lines that share a graph differ in their dashes, and markers in their shape or filling. Colour is
only a second cue, and every line is dark enough for a printer without colour. A shaded band has an
outline, because a printer can lose its pale grey. Figures 1 to 3 are those of the technical paper
with these looks, so that no curve is drawn from other numbers than there.
"""

from __future__ import annotations

from paperkit import KIT

import figures
import schematic

DARK, BLUE, GREY, BLACK = figures.RAMP[3], figures.ACCENT, figures.MUTED, figures.INK
FOLLOW_UPS = (  # Z = 1, 3 and 10
    dict(color=DARK, linestyle="-"),
    dict(color=BLUE, linestyle="--"),
    dict(color=GREY, linestyle="-."),
)
EXPONENTS = (  # n = 5, 8.2 and 11, then n = 8.2 with m1 = 1
    dict(color=GREY, linestyle="--"),
    dict(color=BLUE, linestyle="-"),
    dict(color=DARK, linestyle="-."),
    dict(color=BLACK, linestyle=":"),
)
MODELS = (  # the four ductility models of Figure 4, with a marker at the maximum
    dict(color=GREY, linestyle="--", marker="s"),
    dict(color=BLUE, linestyle="-", marker="o"),
    dict(color=DARK, linestyle="-.", marker="D"),
    dict(color=BLACK, linestyle=":", marker="^"),
)
BAND = dict(facecolor=figures.BAND, edgecolor=GREY, linewidth=0.6)
CROSS = dict(marker="x", markersize=3.4, markeredgewidth=0.9, markeredgecolor=GREY)


def follow_up():
    """Figure 1: the follow-up model and the relaxation of the stress."""
    fig = schematic.follow_up(KIT)
    _, relaxation = fig.axes
    for line, look in zip(relaxation.lines, FOLLOW_UPS, strict=True):
        line.set(**look)
    return fig


def master_curve(results: dict):
    """Figure 2: the master curve, with crosses for the dwells that no theorem covers."""
    fig = figures.master_curve(results)
    (ax,) = fig.axes
    (band,) = ax.patches
    band.set(**BAND)
    lines = {line.get_label(): line for line in ax.lines}
    lines["computed, full creep law"].set(**CROSS)
    names = ("master curve Φ(x)", "computed, Norton creep", "computed, full creep law")
    legend(fig, [lines[name] for name in names], columns=3)
    return fig


def exponent_map(results: dict):
    """Figure 3: the relaxation ratio at maximum damage and the maximum of the master curve."""
    fig = figures.exponent_map(results)
    for ax in fig.axes:
        for line, look in zip(ax.lines, EXPONENTS, strict=True):
            line.set(**look)
    legend(fig, fig.axes[1].lines, columns=4)
    return fig


def legend(fig, lines: list, columns: int) -> None:
    """Put a legend of `lines` above the graphs, in place of the one that is there."""
    for old in list(fig.legends):
        old.remove()
    fig.legend(
        handles=lines, loc="outside upper center", ncols=columns, frameon=False, handlelength=3.2
    )


def check_without_colour(fig) -> None:
    """Stop if two series of a graph differ in nothing but colour, shade or width."""
    for ax in fig.axes:
        seen = [
            (
                line.get_linestyle() if len(line.get_xdata()) > 1 else "one point",
                line.get_marker(),
                line.get_markerfacecolor() == "white",
            )
            for line in ax.lines
        ]
        assert len(set(seen)) == len(seen), f"told apart by colour only: {seen}"
