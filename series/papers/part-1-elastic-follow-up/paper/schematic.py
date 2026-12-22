"""The model of Part I as a schematic: what the model is, and what the paper asks of it.

Part (a) is a drawing. Part (b) is drawn from the closed form of Norton relaxation with
elastic follow-up, in dimensionless time; it has no measured numbers in it.
"""

from __future__ import annotations

import numpy as np
import tabard as tb
from matplotlib.patches import Rectangle

ACCENT = "#1F5FB8"
CONTEXT = "#8E97A6"
MUTED = "#3F4650"
REGION = "#9DBBE8"
SHOWN = ((1.0, "#0F2C59"), (3.0, "#1F5FB8"), (10.0, "#7AADE9"))  # follow-up factor, colour


def _spring(ax, left: float, right: float, height: float, coils: int = 6) -> None:
    lead = 0.1 * (right - left)
    across = np.linspace(left + lead, right - lead, 2 * coils + 1)
    up = height + 0.16 * np.array([0, *([1, -1] * coils)][: 2 * coils + 1])
    up[-1] = height
    ax.plot([left, *across, right], [height, *up, height], color=MUTED, linewidth=1.2)


def follow_up(brand, height: float = 0.36):
    """A region that creeps, held by an elastic structure, and how its stress relaxes."""
    fig, _ = tb.chart(brand=brand)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    panels = fig.subplot_mosaic([["model", "sketch"]])
    model, sketch = panels["model"], panels["sketch"]

    model.set_xlim(0.0, 10.0)
    model.set_ylim(0.0, 4.6)
    model.axis("off")
    for wall in (0.6, 9.2):
        model.add_patch(Rectangle((wall, 1.4), 0.18, 1.6, facecolor=MUTED, edgecolor="none"))
    model.add_patch(Rectangle((0.78, 1.75), 3.3, 0.9, facecolor=REGION, edgecolor="white"))
    _spring(model, 4.08, 9.2, 2.2)
    model.text(2.43, 2.2, "creeps", color=MUTED, ha="center", va="center")
    model.text(
        0.6, 3.25, "the region assessed:\nstress $\\sigma$, modulus $E$", color=ACCENT, va="bottom"
    )
    model.text(
        6.64,
        1.75,
        "the rest of the structure:\nelastic, follow-up $Z$",
        color=MUTED,
        ha="center",
        va="top",
    )
    model.text(4.99, 0.55, "ends held during the dwell", color=MUTED, ha="center", va="top")
    model.set_title("(a) The model", loc="left")

    exponent = 5.0
    time = np.linspace(0.0, 4.0, 300)
    for factor, colour in SHOWN:
        stress = (1 + (exponent - 1) * time / factor) ** (-1 / (exponent - 1))
        sketch.plot(time, stress, color=colour, linewidth=2.0)
        sketch.text(4.08, stress[-1], f"$Z = {factor:.0f}$", color=MUTED, va="center")
    sketch.set_xlim(0.0, 4.9)
    sketch.set_ylim(0.0, 1.08)
    sketch.set_xticks([])
    sketch.set_yticks([0.0, 1.0], ["0", r"$\sigma_0$"])
    sketch.grid(False)
    sketch.set_xlabel(r"Time in the dwell, $t$")
    sketch.set_ylabel(r"Stress, $\sigma(t)$")
    sketch.set_title("(b) The dwell", loc="left")
    return fig


FOLLOW_UP = (
    "The model and the question. (a) A region that creeps is held by the rest of the "
    "structure, which is elastic. The elastic follow-up factor Z measures how much strain the "
    "structure feeds into the region as its stress relaxes: the creep strain is Z times the "
    "stress drop over the modulus. (b) Relaxation of the stress for three values of Z, from "
    "the closed form for Norton creep with exponent 5, in dimensionless time. Z = 1 is "
    "relaxation at fixed strain. A larger Z relaxes more slowly and accumulates more creep "
    "strain for the same stress drop. The paper asks how much creep damage such a dwell does, "
    "and for which creep rate the damage is greatest."
)
