"""The paper's figure. It takes the paper's facts and returns a matplotlib figure in the look
of the papers' kit.

One style throughout the series: the series the text is about takes the accent colour, what it
is compared with steps back to grey, and reference lines are thin, dashed and grey.
"""

from __future__ import annotations

import tabard as tb
from paperkit import (
    KIT,
)

from facts import SPINDLER_LOW, Facts

ACCENT = "#1F5FB8"
CONTEXT = "#8E97A6"
MUTED = "#3F4650"
BAND = "#E6E9EE"


def _figure(height: float):
    """A figure as wide as the text and `height` times as tall, with one pair of axes."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    return fig, fig.subplots()


def prediction(f: Facts, height: float = 0.42):
    """The hoop creep strain at which a damage of one reaches the carburised depth in a tube:
    one row for each published multiaxial ductility factor (its range over the tubes and
    treatments), beside the creep strain for the same in the uniaxial tests."""
    fig, ax = _figure(height)
    ax.axvspan(min(f.uniaxial_strain), max(f.uniaxial_strain), color=BAND, linewidth=0)
    names = []
    for row, factor in enumerate(f.factors):
        advised = factor.key == SPINDLER_LOW
        colour = ACCENT if advised else CONTEXT
        low, high = min(factor.hoop_strain), max(factor.hoop_strain)
        ax.plot([low, high], [row, row], color=colour, linewidth=3.0, solid_capstyle="round")
        ax.text(high + 0.02, row, f"F = {factor.value:.2f}", color=MUTED, va="center", ha="left")
        names.append(factor.name.replace("$", ""))
    ax.set_yticks(range(len(names)), names)
    ax.set_ylim(len(names) - 0.4, -1.3)
    ax.set_xlim(0.0, max(f.uniaxial_strain) + 0.12)
    ax.set_xlabel("Hoop creep strain at a creep damage of one through the layer (%)")
    ax.text(
        min(f.uniaxial_strain) - 0.02, -0.75, "uniaxial tests", color=MUTED, ha="right", va="center"
    )
    ax.tick_params(axis="y", length=0)
    return fig
