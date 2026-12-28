"""The schematic of the model."""

from __future__ import annotations

import numpy as np
import tabard as tb
from matplotlib.patches import Circle, FancyArrowPatch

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


def _arrow(ax, start, end, colour=MUTED, style="-|>") -> None:
    ax.add_patch(
        FancyArrowPatch(
            start, end, arrowstyle=style, mutation_scale=11, color=colour, linewidth=1.2
        )
    )


def tube(brand, height: float = 0.4):
    """A pressurised tube with a layer at its outer surface, and the creep strain rate through the
    wall as determined by the hoop strain rate of the outer surface."""
    fig, model, sketch = _canvas(brand, height, widths=(0.9, 1.1))
    inner, layer = 0.6, 0.84
    model.set_xlim(-1.45, 1.45)
    model.set_ylim(-1.25, 1.4)
    model.set_aspect("equal")
    model.set(xticks=[], yticks=[])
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
    model.text(0, -1.06, "bulk material", color=MUTED, ha="center", va="top")
    model.set_title("(a) Cross-section (not to scale)", loc="left")

    radius = np.linspace(inner, 1.0, 200)
    sketch.axvspan(layer, 1.0, color=LAYER[0], linewidth=0)
    sketch.plot(radius, 1 / radius**2, color=ACCENT, linewidth=2.2)
    sketch.text((layer + 1) / 2, 2.72, "layer", color=ACCENT, ha="center", va="top")
    sketch.text(
        0.99,
        2.15,
        "determined by the hoop strain\nrate of the outer surface\n"
        r"for any strength $\kappa(r)$",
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
    sketch.set_title("(b) Creep strain rate in steady creep", loc="left")
    return fig


TUBE = (
    "Model of the carburised tube. (a) Cross-section of a long tube with closed ends under "
    "internal pressure. The creep strength increases towards the outer surface, where the "
    "carburised layer is located. (b) Equivalent creep strain rate through the wall in steady "
    "creep, determined by the hoop strain rate of the outer surface for any distribution of the "
    "creep strength through the wall. The curve is drawn for a bore radius of 0.6 times the "
    "outer radius, chosen for illustration."
)
