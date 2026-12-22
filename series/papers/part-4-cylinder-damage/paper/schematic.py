"""The model of Part IV as a schematic: what the model is, and what the paper asks of it."""

from __future__ import annotations

import numpy as np
import tabard as tb
from matplotlib.patches import Circle, FancyArrowPatch, Rectangle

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
    ax.text((left + right) / 2, 0.62, "one strain for all", color=MUTED, ha="center", va="top")


def tube(brand, height: float = 0.4):
    """Part IV: a pressurised tube with a layer at its outer surface, and the creep strain
    rate through the wall that the hoop strain rate of the outer surface fixes."""
    fig, model, sketch = _canvas(brand, height, widths=(0.9, 1.1))
    inner, layer = 0.6, 0.84
    model.set_xlim(-1.45, 1.45)
    model.set_ylim(-1.25, 1.4)
    model.set_aspect("equal")
    model.axis("off")
    rings = np.linspace(1.0, layer, len(LAYER) + 1)
    for outer, colour in zip(rings[:-1], reversed(LAYER), strict=True):
        model.add_patch(Circle((0, 0), outer, facecolor=colour, edgecolor="white", linewidth=0.5))
    model.add_patch(Circle((0, 0), rings[-1], facecolor=BULK, edgecolor="white", linewidth=0.5))
    model.add_patch(Circle((0, 0), inner, facecolor="white", edgecolor="none"))
    for angle in np.deg2rad(np.arange(0, 360, 45)):
        way = np.array([np.cos(angle), np.sin(angle)])
        _arrow(model, tuple(0.3 * way), tuple(0.56 * way))
    model.text(0, 0, "pressure", color=MUTED, ha="center", va="center", fontsize="small")
    model.text(
        0, 1.08, "carburised layer at the outer surface", color=ACCENT, ha="center", va="bottom"
    )
    model.text(0, -1.06, "bulk of the wall", color=MUTED, ha="center", va="top")
    model.set_title("(a) The model (not to scale)", loc="left")

    radius = np.linspace(inner, 1.0, 200)
    sketch.axvspan(layer, 1.0, color=LAYER[0], linewidth=0)
    sketch.plot(radius, 1 / radius**2, color=ACCENT, linewidth=2.2)
    sketch.text((layer + 1) / 2, 2.72, "layer", color=ACCENT, ha="center", va="top")
    sketch.text(
        0.99,
        2.15,
        "fixed by the hoop strain\nrate of the outer surface,\nwhatever the wall is made of",
        color=MUTED,
        ha="right",
        va="center",
    )
    sketch.set_xlim(inner, 1.0)
    sketch.set_ylim(0.85, 2.85)
    sketch.grid(False)
    sketch.set_xticks([inner, 1.0], ["bore, $a$", "outer surface, $b$"])
    sketch.set_yticks([1.0], ["1"])
    sketch.set_xlabel(r"Radius, $r$")
    sketch.set_ylabel(
        "Equivalent creep strain rate,\n"
        + r"$\dot{\bar{\varepsilon}}^c(r) \,/\, \dot{\bar{\varepsilon}}^c(b)$"
    )
    sketch.set_title("(b) Steady creep", loc="left")
    return fig


TUBE = (
    "The model and the question. (a) A long tube with closed ends carries an internal "
    "pressure. Its creep strength rises towards the outer surface, where the carburised layer "
    "is. (b) In steady creep the equivalent creep strain rate at each radius follows from the "
    "hoop strain rate of the outer surface, whatever the wall is made of. The curve is drawn "
    "for a bore of 0.6 of the outer radius, chosen for illustration. The paper asks what the "
    "stress state is at the free surface and in the layer, and what hoop strain the tube can "
    "take before creep damage reaches through the layer."
)
