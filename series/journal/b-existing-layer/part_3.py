"""What the article takes from the technical paper on the damage of a carburised layer: the creep
strains by which the published cracks had crossed the layer. Figure 1 is new. It has the model of
that paper, with one slice for the layer, and the ratio of the stresses of layer and bulk that
decides on the assessment."""

from __future__ import annotations

import numpy as np
import tabard as tb
from paperkit import KIT, Context

import schematic
from facts import facts


def numbers(paper: Context) -> dict[str, str]:
    f = facts(paper)
    return {
        "through_low": f"{min(f.deepest_through):.2f}",
        "through_high": f"{max(f.deepest_through):.2f}",
    }


def _ratio_axes(ax, title: str) -> None:
    schematic._bare(ax, "Time", "")
    ax.set_title(title, loc="left")
    ax.set_xlim(0.0, 3.3)
    ax.set_ylim(0.8, 3.2)
    ax.axhline(1.7, color=schematic.MUTED, linewidth=1.0, linestyle="--")
    ax.text(3.25, 1.64, r"$\rho$", color=schematic.MUTED, ha="right", va="top")


def criterion():
    """(a) The section. (b) The stress ratio under constant load, started above and below its value
    in the steady state. (c) The stress ratio in cycles above and below the limiting ranges."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, 0.40 * width)
    model, load, cycle = fig.subplots(1, 3, width_ratios=[1.0, 0.95, 0.95])
    schematic._bars(model, 1)
    model.set_xlim(0.4, 7.9)
    model.text(3.55, 1.6, "bulk", color=schematic.MUTED, ha="center", va="center")
    model.text(3.55, 3.04, "layer", color="white", ha="center", va="center")
    model.set_title("(a) Section", loc="left")

    time = np.linspace(0.0, 3.3, 200)
    look = {"color": schematic.ACCENT, "linewidth": 2.0}
    _ratio_axes(load, "(b) Constant load")
    load.set_ylabel(r"Stress ratio of layer and bulk")
    load.plot(time, 1.7 + 1.1 * np.exp(-2.0 * time), **look)
    load.plot(time, 1.7 - 0.45 * np.exp(-1.2 * time), linestyle=":", **look)
    load.text(
        0.45, 2.42, "bulk has yielded:\ncan be exceeded, once", color=schematic.MUTED, va="bottom"
    )
    load.text(0.45, 1.27, "elastic loading:\nconservative", color=schematic.MUTED, va="top")

    _ratio_axes(cycle, "(c) Cycles with dwells")
    for start in range(3):
        within = np.linspace(0.0, 1.0, 60)
        cycle.plot(start + 1.05 * within, 1.72 + 1.05 * np.exp(-3.0 * within), **look)
        cycle.plot(
            start + 1.05 * within, 1.20 + 0.12 * (1 - np.exp(-2.0 * within)), linestyle=":", **look
        )
    cycle.text(0.1, 2.88, "large strain range:\nexceeded, every cycle", color=schematic.MUTED,
               va="bottom", linespacing=1.0)  # fmt: skip
    cycle.text(0.1, 1.13, "small: conservative", color=schematic.MUTED, va="top")
    return fig


def figures(paper: Context) -> dict[str, object]:
    return {"fig-1": criterion()}
