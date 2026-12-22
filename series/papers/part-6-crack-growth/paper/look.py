"""The colours of this paper's figures and the helpers they share.

What the text is about takes the accent colour, what it is compared with steps back to grey, and
reference lines are thin, dashed and grey.
"""

from __future__ import annotations

import tabard as tb
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
from matplotlib.transforms import ScaledTranslation
from paperkit import KIT

ACCENT = "#1F5FB8"
ACCENT_LIGHT = "#C9DAF2"
CONTEXT = "#8E97A6"
MUTED = "#3F4650"
BULK = "#DDE1E7"
BAND = "#E6E9EE"
LAYER_SHADE = "#E4ECF8"


def figure(height: float, columns: int = 1, **options):
    """A figure as wide as the text and `height` times as tall."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    return fig, fig.subplots(1, columns, **options)


def line(label: str, colour: str, style: str = "-", width: float = 2.0) -> Line2D:
    """The entry of a line in a key."""
    return Line2D([], [], color=colour, linestyle=style, linewidth=width, label=label)


def mark(label: str, colour: str, shape: str = "o", empty: bool = False) -> Line2D:
    """The entry of a kind of point in a key."""
    return Line2D(
        [],
        [],
        linestyle="none",
        marker=shape,
        markersize=6,
        markerfacecolor="white" if empty else colour,
        markeredgecolor=colour,
        label=label,
    )


def area(label: str, colour: str) -> Patch:
    """The entry of a shaded area in a key."""
    return Patch(facecolor=colour, edgecolor="none", label=label)


def key(ax, *entries, below: float = 40, **options) -> None:
    """What every line, point and shade of a figure stands for, `below` points under the axes."""
    down = ScaledTranslation(0, -below / 72, ax.figure.dpi_scale_trans)
    ax.legend(
        handles=entries,
        loc="upper left",
        bbox_to_anchor=(0, 0),
        bbox_transform=ax.transAxes + down,
        frameon=False,
        handlelength=1.9,
        labelspacing=0.35,
        borderaxespad=0,
        borderpad=0,
        **options,
    )
