"""Schematic of the model: the cracked section, the load history and the material.

Panel (a) is a drawing. In (b) and (c) the curves are simple shapes chosen for the drawing, and
the two shaded areas are equal by calculation, as required by Proposition 1.
"""

from __future__ import annotations

import numpy as np
from matplotlib.patches import FancyArrowPatch, Polygon, Rectangle

from look import ACCENT, ACCENT_LIGHT, BULK, CONTEXT, MUTED, area, figure, key, line, mark

CAPTION = (
    "Crack growth model. (a) Cracks of depth a and spacing s that grow from the surface through "
    "the layer into the bulk. The stress σ and the creep rate ε̇ are those of the uncracked body "
    "at the location of the crack. (b) Load history with three dwells. The area under the curve "
    "is the growth load Λ. (c) Resistance. The area under 1/g from the initial depth to "
    "a is the resistance. The curve is low in a brittle layer and high in a ductile bulk. The "
    "crack is at the depth at which the two shaded areas are equal."
)


def _arrow(ax, start, end, style="<->", colour=MUTED) -> None:
    ax.add_patch(
        FancyArrowPatch(
            start,
            end,
            arrowstyle=style,
            mutation_scale=9,
            color=colour,
            linewidth=1.0,
            shrinkA=0,
            shrinkB=0,
        )
    )


def _section(ax) -> None:
    ax.set_xlim(-1.3, 11.3)
    ax.set_ylim(-1.2, 8.6)
    ax.set(xticks=[], yticks=[])
    ax.axis("off")
    ax.add_patch(Rectangle((0, 0), 10, 4.4, facecolor=BULK, edgecolor="none"))
    ax.add_patch(Rectangle((0, 4.4), 10, 1.8, facecolor=ACCENT_LIGHT, edgecolor="none"))
    for x in (1.6, 5.0, 8.4):
        ax.add_patch(
            Polygon(
                [(x - 0.17, 6.22), (x + 0.17, 6.22), (x, 3.3)],
                facecolor="white",
                edgecolor=MUTED,
                linewidth=1.0,
            )
        )
    ax.text(3.3, 5.3, "layer", color=ACCENT, ha="center", va="center")
    ax.text(3.3, 1.5, "bulk", color=MUTED, ha="center", va="center")
    _arrow(ax, (1.6, 6.75), (5.0, 6.75))
    ax.text(3.3, 6.95, "$s$", color=MUTED, ha="center", va="bottom")
    _arrow(ax, (5.75, 6.2), (5.75, 3.3))
    ax.plot([5.05, 5.95], [3.3, 3.3], color=MUTED, linewidth=0.6)
    ax.text(6.08, 3.75, "$a$", color=MUTED, ha="left", va="center")
    _arrow(ax, (6.75, 6.2), (6.75, 4.4), colour=ACCENT)
    ax.text(6.9, 5.3, "$t_L$", color=ACCENT, ha="left", va="center")
    for y in (1.0, 3.0, 5.2):
        _arrow(ax, (10.1, y), (11.2, y), "-|>")
        _arrow(ax, (-0.1, y), (-1.2, y), "-|>")
    ax.text(
        5.0,
        -0.25,
        "arrows: stress $\\sigma$, creep rate $\\dot{\\varepsilon}$",
        color=MUTED,
        ha="center",
        va="top",
    )
    ax.text(8.4, 6.5, "crack", color=MUTED, ha="center", va="bottom")
    ax.set_title("(a) Cracked section", loc="left")


def _load(ax) -> float:
    """Three relaxing dwells. Returns the area under the curve."""
    area = 0.0
    for start in (0.0, 1.0, 2.0):
        t = np.linspace(0, 0.86, 80)
        power = 1.0 / (1 + 4 * t)
        ax.fill_between(start + t, power, color=ACCENT_LIGHT, linewidth=0)
        ax.plot(start + t, power, color=ACCENT, linewidth=1.8)
        ax.plot([start, start], [0, 1], color=ACCENT, linewidth=0.8)
        area += float(np.trapezoid(power, t))
    ax.text(1.5, 1.12, r"shaded area $= \Lambda$", color=ACCENT, ha="center", va="bottom")
    ax.set_xlim(0, 3)
    ax.set_ylim(0, 1.35)
    ax.set_xlabel("Time, $t$")
    ax.set_ylabel(r"$p^{\,q}$")
    ax.set_title("(b) Load history", loc="left")
    return area


def _material(ax, area: float) -> None:
    """1/g decreases from a small crack to a constant and jumps at the interface."""
    x = np.linspace(0.06, 2.0, 1500)
    resistance = np.where(x < 1, 0.35, 1.5) * (1 + 0.12 / x)
    total = np.concatenate([[0], np.cumsum((resistance[1:] + resistance[:-1]) / 2 * np.diff(x))])
    here = int(np.searchsorted(total, area))
    ax.fill_between(x[: here + 1], resistance[: here + 1], color=ACCENT_LIGHT, linewidth=0)
    ax.plot(x, resistance, color=ACCENT, linewidth=1.8)
    ax.axvline(1.0, color=CONTEXT, linewidth=0.9, linestyle="--", zorder=1)
    ax.text(0.95, 1.95, "layer", color=MUTED, ha="right")
    ax.text(1.05, 1.95, "bulk", color=MUTED, ha="left")
    ax.text(
        (1 + x[here]) / 2,
        0.75,
        r"$\Lambda$",
        color=ACCENT,
        ha="center",
        va="center",
    )
    ax.set_xlim(0, 2.0)
    ax.set_ylim(0, 2.2)
    ax.set_xlabel("Depth")
    ax.set_ylabel(r"$1/g$")
    ax.set_xticks([0.06, 1.0, x[here]], ["$a_0$", "$t_L$", "$a$"])
    ax.set_title("(c) Resistance", loc="left")


def model():
    fig, (section, load, material) = figure(0.48, 3, width_ratios=(1.25, 1, 1))
    _section(section)
    _material(material, _load(load))
    load.set_xticks([])
    for ax in (load, material):
        ax.set_yticks([])
        ax.grid(False)
    key(
        section,
        area("blue: layer", ACCENT_LIGHT),
        area("grey: bulk", BULK),
        mark("white wedge: crack", MUTED, "v", empty=True),
        below=6,
    )
    key(
        load,
        line("solid: $p^{\\,q}$, with $p$ the creep power", ACCENT, width=1.8),
        area("shaded: growth load, $\\Lambda$", ACCENT_LIGHT),
        below=50,
    )
    key(
        material,
        line("solid: $1/g$", ACCENT, width=1.8),
        area("shaded: equal area, $\\Lambda$", ACCENT_LIGHT),
        line("dashed: interface", CONTEXT, "--", 0.9),
        below=50,
    )
    return fig
