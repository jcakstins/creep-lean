"""The paper's figure. It takes results.json as loaded and returns a matplotlib figure in the
look of the papers' kit. The curves of main interest take the accent colour, those for comparison
are grey, and reference lines are thin, dashed and grey."""

from __future__ import annotations

import numpy as np
import tabard as tb
from paperkit import (
    KIT,
)

ACCENT = "#1F5FB8"
SECOND = "#0F2C59"
CONTEXT = "#8E97A6"
MUTED = "#3F4650"
BAND = "#E6E9EE"

LINE = 1.7  # width of a data line, in points
REFERENCE = dict(color=MUTED, linewidth=0.9, linestyle=(0, (5, 3)))
# The three rates at which the layer forms in the study, in the order drawn, with their labels.
HARDENING = (
    ("at_once", "instantaneous", ACCENT),
    ("over_0.1_%", "during 0.1 % creep strain", SECOND),
    ("over_1_%", "during 1 % creep strain", CONTEXT),
)


def _figure(height: float):
    """A figure as wide as the text and `height` times as tall, with one pair of axes."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    return fig, fig.subplots()


def lag(results: dict, precarburised: list[float], height: float = 0.4):
    """The creep strain of the layer less that of the specimen, against the creep strain of
    the specimen, for a layer formed under constant load at three rates while its modulus rises,
    with the bound of the proposition, the least final lag of a layer with the higher modulus, and
    the range of the initial over-strain of a pre-carburised layer
    (`precarburised`, % strain), which its strain difference approaches."""
    shown = results["carburised_in_service"]["shown"]
    (row,) = (
        r
        for r in results["carburised_in_service"]["rows"]
        if all(r[key] == shown[key] for key in ("layer_share", "load", "strength_ratio"))
    )
    bound = 100.0 * row["lag_bound"]
    fig, ax = _figure(height)
    limit = 2.0  # % creep strain of the specimen shown
    ax.axhspan(min(precarburised), max(precarburised), color=BAND, linewidth=0)
    ax.axhline(0.0, color=MUTED, linewidth=0.6)
    least = bound / results["modulus_ratio"]
    ax.axhline(-bound, **REFERENCE)
    ax.axhline(-least, **REFERENCE)
    for key, name, colour in HARDENING:
        curve = shown["curves"][key]
        strain = 100.0 * np.array(curve["specimen_creep_strain"])
        lagged = -100.0 * np.array(curve["lag"])
        ax.plot(strain, lagged, color=colour, linewidth=LINE, label=name)
    ax.set_xlim(0.0, limit)
    ax.set_ylim(-bound - 0.04, max(precarburised) + 0.02)
    ax.set_xlabel("Creep strain of the specimen (%)")
    ax.set_ylabel("Strain difference (%)")
    ax.text(limit - 0.03, -bound - 0.008, "bound", color=MUTED, ha="right", va="top")
    ax.legend(
        frameon=False,
        loc="lower center",
        bbox_to_anchor=(0.5, 1.0),
        ncols=3,
        columnspacing=1.6,
        handlelength=1.4,
    )
    ax.text(
        limit - 0.03,
        max(precarburised) - 0.012,
        "pre-carburised layer: range of the final strain difference",
        color=MUTED,
        ha="right",
        va="top",
    )
    return fig
