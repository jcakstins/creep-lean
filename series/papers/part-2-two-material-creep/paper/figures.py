"""The paper's figures. Each takes results.json as loaded and returns a matplotlib figure in
the look of the papers' kit.

One style throughout: the series the text is about takes the accent colour, what it is
compared with steps back to grey, and reference lines are thin, dashed and grey.
"""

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


def _figure(height: float, rows: int = 1, columns: int = 1, **subplots):
    """A figure as wide as the text and `height` times as tall, with a grid of axes."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    return fig, fig.subplots(rows, columns, **subplots)


def redistribution(results: dict):
    """One dwell after plastic loading: the stress of each bar over the applied stress, with
    the single-point bound on the layer, and the creep strain of both bars about the
    steady-state line."""
    history = results["history"]
    hours = np.array(history["hours"])
    stress = np.array(history["stress"])
    creep = np.array(history["creep_strain"])
    constant = history["time_constant"]
    shown = hours > 0.0

    # Stress over the applied stress, which is the stress in a bar without a layer.
    load = history["load"]
    fig, (left, right) = _figure(0.44, 1, 2)
    left.axhline(1.0, color=MUTED, linewidth=0.6)
    left.semilogx(
        hours[shown] / constant,
        np.array(history["single_point_stress"])[shown] / load,
        color=CONTEXT,
        linewidth=LINE,
        label="single point",
    )
    # the bars are named on their curves; the legend holds the two comparisons
    start = 1.5e-4
    left.semilogx(hours[shown] / constant, stress[1][shown] / load, color=ACCENT, linewidth=LINE)
    left.semilogx(hours[shown] / constant, stress[0][shown] / load, color=SECOND, linewidth=LINE)
    left.text(start, stress[1][shown][0] / load + 0.06, "layer", color=MUTED, va="bottom")
    left.text(start, stress[0][shown][0] / load - 0.06, "bulk", color=MUTED, va="top")
    for steady in history["steady_stresses"]:
        left.axhline(steady / load, **REFERENCE, label="steady state")
    left.set_xlim(1e-4, hours[-1] / constant)
    left.set_ylim(0.5, 2.7)
    left.set_xlabel("Time / time constant")
    left.set_ylabel(r"Stress over the mean stress, $\sigma_i / P$")
    handles, labels = left.get_legend_handles_labels()
    left.legend(
        handles[:2],
        labels[:2],
        frameon=False,
        loc="center left",
        bbox_to_anchor=(0.0, 0.37),
    )

    # Creep strain beyond the steady-state line, as a percentage, over the first eight time
    # constants: the layer above the line, the bulk below, the allowance of the theorem.
    early = hours <= 8.0 * constant
    line = history["steady_rate"] * hours
    right.axhspan(0.0, 100.0 * history["allowance"], color=BAND, linewidth=0)
    right.axhline(100.0 * history["allowance"], **REFERENCE, label="allowance")
    right.axhline(0.0, color=MUTED, linewidth=0.6)
    right.plot(
        hours[early] / constant,
        100.0 * (creep[1] - line)[early],
        color=ACCENT,
        linewidth=LINE,
        label="layer",
    )
    right.plot(
        hours[early] / constant,
        100.0 * (creep[0] - line)[early],
        color=SECOND,
        linewidth=LINE,
        label="bulk",
    )
    right.set_xlim(0.0, 8.0)
    right.set_xlabel("Time / time constant")
    right.set_ylabel("Strain beyond steady line (%)")
    right.legend(frameon=False, loc="center right")
    fig.tight_layout()
    return fig


def strength_needed(results: dict, height: float = 0.36):
    """The creep strength each published test needs of a uniform layer, beside the peak
    hardness of that layer and the earlier creep-rate ratio. One row for each condition."""
    study = results["published_tests"]
    tests = study["rows"]
    deep, shallow, second = results["graded_layer"]["rows"]
    rows = (
        (
            f"{1000 * deep['carburised_depth']:.0f} µm layer, {deep['tests']} tests",
            [t["strength_ratio_needed"] for t in tests if t["layer_share"] > 0.05],
            deep["hardness_ratio"],
        ),
        (
            f"{1000 * shallow['carburised_depth']:.0f} µm layer, {shallow['tests']} test",
            [t["strength_ratio_needed"] for t in tests if t["layer_share"] <= 0.05],
            shallow["hardness_ratio"],
        ),
        (
            f"second cast, {1000 * second['carburised_depth']:.0f} µm, {second['tests']} tests",
            second["uniform_strength_ratio_needed"],
            second["hardness_ratio"],
        ),
    )
    fig, ax = _figure(height)
    for row, (_, needed, hardness) in enumerate(rows):
        ax.plot(
            needed,
            [row] * len(needed),
            "o",
            color=ACCENT,
            markersize=7,
            markeredgecolor="white",
            markeredgewidth=1.0,
            label="strength the test needs" if row == 0 else None,
            zorder=3,
        )
        ax.plot(
            [hardness],
            [row],
            "|",
            color=SECOND,
            markersize=20 * min(1.0, height / 0.36) ** 2,
            markeredgewidth=2.0,
            label="peak hardness of the layer" if row == 0 else None,
            zorder=2,
        )
    earlier = study["earlier_value"]
    ax.axvline(
        earlier["strength_ratio"],
        label=f"creep-rate ratio of {earlier['creep_rate_ratio']:.0f}",
        **REFERENCE,
    )
    ax.set_yticks(range(len(rows)), [name for name, _, _ in rows])
    ax.set_ylim(len(rows) - 0.4, -0.6)
    ax.set_xlim(1.0, 7.2)
    ax.set_xlabel("Creep strength of the layer, as a multiple of the bulk's")
    ax.tick_params(axis="y", length=0)
    ax.legend(frameon=False, loc="lower right", bbox_to_anchor=(1.0, 1.0), ncols=3)
    fig.tight_layout()
    return fig
