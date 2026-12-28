"""Schematic of the two-bar model and of the stress redistribution in it."""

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
    """Bars joined at their ends under a constant load: a bulk and `slices` bars of layer."""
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
    ax.text((left + right) / 2, 0.62, "common strain", color=MUTED, ha="center", va="top")


def two_bars(brand, height: float = 0.36):
    """Two bars connected at their ends, and the redistribution of stress to the layer."""
    fig, model, sketch = _canvas(brand, height)
    _bars(model, 1)
    model.text(3.55, 1.6, "bar 1: bulk", color=MUTED, ha="center", va="center")
    model.text(0.9, 3.85, "bar 2: layer (lower creep rate)", color=ACCENT, va="bottom")
    model.set_title("(a) Two-bar model", loc="left")

    # Two Norton bars of equal modulus under a constant mean stress, integrated by small steps.
    share, slower, exponent = np.array([0.85, 0.15]), np.array([1.0, 20.0]), 5.0
    stress, history = np.array([1.0, 1.0]), []
    for _ in range(1500):
        history.append(stress.copy())
        rate = stress**exponent / slower
        stress = stress + 0.002 * (share @ rate - rate)
    history = np.array(history)
    time = np.arange(len(history))
    steady = slower ** (1 / exponent) / (share @ slower ** (1 / exponent))
    for level in steady:
        sketch.plot(
            [0, time[-1] * 1.02], [level, level], color=CONTEXT, linewidth=0.8, linestyle="--"
        )
    sketch.plot(time, history[:, 1], color=ACCENT, linewidth=2.0)
    sketch.plot(time, history[:, 0], color=MUTED, linewidth=2.0)
    sketch.text(time[-1] * 0.7, history[-1, 1] - 0.05, "layer", color=ACCENT, va="top")
    sketch.text(time[-1] * 0.7, history[-1, 0] + 0.04, "bulk", color=MUTED, va="bottom")
    sketch.text(time[-1], steady[1] + 0.03, "steady state", color=MUTED, ha="right", va="bottom")
    sketch.annotate(
        "initial stress equal\nto the mean stress",
        xy=(0.0, 1.0),
        xytext=(time[-1] * 0.3, 1.22),
        color=MUTED,
        va="center",
        arrowprops={"arrowstyle": "-", "color": MUTED, "linewidth": 0.6},
    )
    sketch.set_ylim(0.75, steady[1] + 0.2)
    _bare(sketch, r"Time since loading, $t$", r"Stress, $\sigma_i$")
    sketch.set_title("(b) Stress redistribution (schematic)", loc="left")
    return fig


TWO_BARS = (
    "Two-bar model. (a) Two bars connected at their ends under a constant load, with a common "
    "total strain. The creep rate of bar 2, the layer, is lower than that of bar 1, the bulk, at "
    "equal stress. (b) Schematic evolution of the stresses after elastic loading with equal "
    "moduli, not based on measured values: stress is redistributed from the bulk to the layer, "
    "and the two creep rates approach a common value."
)
