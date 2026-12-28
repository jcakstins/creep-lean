"""The parallel-slice model and the stress distribution in the layer, as schematics."""

from __future__ import annotations

import numpy as np
import tabard as tb
from matplotlib.patches import FancyArrowPatch, Rectangle

ACCENT = "#1F5FB8"
CONTEXT = "#8E97A6"
MUTED = "#3F4650"
BULK = "#DDE1E7"
LAYER = ("#C9DAF2", "#9DBBE8", "#6E99DB", "#1F5FB8")  # one hue, darker towards the surface


def _canvas(brand, height: float, widths=(1.0, 1.0)):
    """A figure as wide as the text with the drawing on the left and the sketch on the right."""
    fig, _ = tb.chart(brand=brand)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    panels = fig.subplot_mosaic([["model", "sketch"]], width_ratios=list(widths))
    return fig, panels["model"], panels["sketch"]


def _bare(ax, xlabel: str, ylabel: str) -> None:
    """Axes for a sketch: labels, no numbers, no grid."""
    ax.set_xticks([])
    ax.set_yticks([])
    ax.grid(False)
    ax.set_xlabel(xlabel)
    ax.set_ylabel(ylabel)


def _arrow(ax, start, end, colour=MUTED, style="-|>") -> None:
    ax.add_patch(
        FancyArrowPatch(
            start, end, arrowstyle=style, mutation_scale=11, color=colour, linewidth=1.2
        )
    )


def _bars(ax, slices: int) -> None:
    """Bars joined at their ends under a constant load: the bulk and `slices` of the layer."""
    ax.set_xlim(0.0, 10.0)
    ax.set_ylim(0.0, 4.4)
    ax.set(xticks=[], yticks=[])
    ax.axis("off")
    left, right = 0.9, 6.2
    ax.add_patch(Rectangle((left - 0.18, 0.75), 0.18, 3.0, facecolor=CONTEXT, edgecolor="none"))
    ax.add_patch(Rectangle((right, 0.75), 0.18, 3.0, facecolor=MUTED, edgecolor="none"))
    ax.add_patch(Rectangle((left, 0.85), right - left, 1.5, facecolor=BULK, edgecolor="white"))
    colours = LAYER if slices > 1 else LAYER[2:3]
    thickness = 1.3 / len(colours)
    for index, colour in enumerate(colours):
        ax.add_patch(
            Rectangle(
                (left, 2.4 + thickness * index),
                right - left,
                thickness - 0.03,
                facecolor=colour,
                edgecolor="white",
            )
        )
    _arrow(ax, (right + 0.3, 2.25), (right + 1.9, 2.25))
    ax.text(right + 2.05, 2.25, "constant\nload", color=MUTED, va="center")
    ax.text(
        (left + right) / 2,
        0.62,
        r"common total strain $\varepsilon$",
        color=MUTED,
        ha="center",
        va="top",
    )


def graded_bar(brand, height: float = 0.36):
    """A section divided into slices with a graded layer, and the steady-state stress through the
    layer compared with that of a uniform layer."""
    fig, model, sketch = _canvas(brand, height)
    _bars(model, 4)
    model.text(3.55, 1.6, "bulk", color=MUTED, ha="center", va="center")
    model.text(0.9, 3.85, "layer: hardness increasing to the surface", color=ACCENT, va="bottom")
    model.set_title("(a) Parallel-slice model", loc="left")

    depth = np.linspace(0.0, 1.0, 200)
    graded = 1.0 + 0.9 * (np.exp(-3.0 * depth) - np.exp(-3.0)) / (1 - np.exp(-3.0))
    average = float(np.mean(graded))
    sketch.plot(
        [0, 1, 1, 1.6], [average, average, 1.0, 1.0], color=MUTED, linewidth=1.6, linestyle="--"
    )
    sketch.plot([*depth, 1.6], [*graded, 1.0], color=ACCENT, linewidth=2.2)
    sketch.text(0.08, graded[0], "graded layer", color=ACCENT, va="center")
    sketch.text(
        0.42, average + 0.03, "uniform layer with\nmean creep strength", color=MUTED, va="bottom"
    )
    sketch.text(1.3, 1.03, "bulk", color=MUTED, ha="center", va="bottom")
    sketch.set_xlim(0.0, 1.6)
    sketch.set_ylim(0.8, 2.05)
    _bare(sketch, "Depth below the surface", r"Steady-state stress, $\sigma_i^*$")
    sketch.set_xticks([0.0, 1.0], ["surface", "layer depth"])
    sketch.set_title("(b) Steady-state stress", loc="left")
    return fig


GRADED_BAR = (
    "Parallel-slice model of a carburised uniaxial specimen, not to scale. (a) Slices of the "
    "cross-section, joined at their ends and under a constant load. The hardness of the slices of "
    "the carburised layer increases towards the surface. (b) Schematic distribution of the "
    "steady-state stress through the depth, without measured values, for a creep strength that "
    "increases with hardness. The stress of a uniform layer with the mean creep strength is lower "
    "than that of the graded layer at the surface."
)
