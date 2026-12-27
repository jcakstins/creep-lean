"""The schematic of Part V: a section cut into slices, the strain cycle, and what the cycle
does to a hard slice. Parts (a) and (b) are drawings. Part (c) is computed: it is drawn from
the start stress, the stress drop and the bottom stress of each cycle, as the study of Part V
stores them.
"""

from __future__ import annotations

import numpy as np
import tabard as tb
from matplotlib.patches import FancyArrowPatch, Rectangle

ACCENT = "#1F5FB8"
ACCENT_LIGHT = "#9DBBE8"
CONTEXT = "#8E97A6"
MUTED = "#3F4650"
BULK = "#DDE1E7"
LAYER = ("#C9DAF2", "#9DBBE8", "#6E99DB", "#1F5FB8")  # one hue, darker towards the surface


def _spring(ax, left: float, right: float, height: float, coils: int = 5) -> None:
    """A zigzag spring from `left` to `right` at `height`."""
    lead = 0.12 * (right - left)
    across = np.linspace(left + lead, right - lead, 2 * coils + 1)
    up = height + 0.11 * np.array([0, *([1, -1] * coils)][: 2 * coils + 1])
    up[-1] = height
    ax.plot([left, *across, right], [height, *up, height], color=MUTED, linewidth=1.2)


def _section(ax) -> None:
    """(a) The slices in parallel, in series with a spring, and the cycled displacement."""
    ax.set_xlim(0.0, 16.0)
    ax.set_ylim(0.0, 4.3)
    ax.axis("off")
    left, right = 3.3, 7.6
    ax.add_patch(Rectangle((left - 0.18, 0.55), 0.18, 3.1, facecolor=CONTEXT, edgecolor="none"))
    ax.add_patch(Rectangle((right, 0.55), 0.18, 3.1, facecolor=MUTED, edgecolor="none"))
    ax.add_patch(Rectangle((left, 0.65), right - left, 1.3, facecolor=BULK, edgecolor="white"))
    for index, colour in enumerate(LAYER):
        low = 2.0 + 0.4 * index
        ax.add_patch(
            Rectangle((left, low), right - left, 0.38, facecolor=colour, edgecolor="white")
        )
    middle = (left + right) / 2
    ax.text(middle, 1.3, "bulk", color=MUTED, ha="center", va="center")
    ax.text(
        left - 0.4,
        2.8,
        "layer: harder slices\nthat creep more slowly,\nhardest at the surface",
        color=ACCENT,
        ha="right",
        va="center",
    )
    ax.text(middle, 0.36, "every slice has the same strain", color=MUTED, ha="center", va="top")
    _spring(ax, right + 0.18, 10.4, 2.1)
    ax.text(9.1, 1.75, "spring: elastic\nfollow-up $Z$", color=MUTED, ha="center", va="top")
    ax.add_patch(
        FancyArrowPatch(
            (10.6, 2.1),
            (12.2, 2.1),
            arrowstyle="<->",
            mutation_scale=11,
            color=MUTED,
            linewidth=1.2,
        )
    )
    ax.text(12.5, 2.1, "displacement cycled,\nwith a dwell", color=MUTED, va="center")
    ax.set_title("(a) The section (not to scale)", loc="left")


def _history(ax) -> None:
    """(b) The strain against time: three cycles with a dwell at the top."""
    time, strain = [0.0], [0.0]
    for _ in range(3):
        start = time[-1]
        time += [start + 0.5, start + 2.3, start + 2.8]
        strain += [1.0, 1.0, 0.0]
    ax.plot(time, strain, color=MUTED, linewidth=1.6)
    ax.plot(time[1:3], strain[1:3], color=ACCENT, linewidth=2.6)
    ax.text(1.4, 1.08, "dwell", color=ACCENT, ha="center", va="bottom")
    ax.set_ylim(-0.08, 1.45)
    ax.set_yticks([0.0, 1.0], ["0", r"$\Delta\varepsilon$"])
    ax.set_xticks([])
    ax.set_xlabel("Time")
    ax.set_ylabel(r"Strain, $\varepsilon$")
    ax.grid(False)
    ax.set_title("(b) The cycle", loc="left")


def _path(yield_stress: float, strain_range: float, start: float, drop: float, before: float):
    """The stress against strain for one cycle of a perfectly plastic slice: loading from the
    stress `before` at zero strain, the dwell, and unloading to zero strain."""
    strain, stress = [0.0], [before]
    if before + strain_range > yield_stress + 1e-12:  # yields in tension on the way up
        strain.append(yield_stress - before)
        stress.append(yield_stress)
    strain += [strain_range, strain_range]
    stress += [start, start - drop]
    end = start - drop
    if end - strain_range < -yield_stress - 1e-12:  # yields in compression on the way down
        strain.append(strain_range - (end + yield_stress))
        stress.append(-yield_stress)
        end = strain_range - yield_stress
    strain.append(0.0)
    stress.append(end - strain_range)
    return strain, stress


def _step(ax, x: float, y: float, number: int) -> None:
    """A numbered step of the path, as a small circle."""
    ax.text(
        x,
        y,
        str(number),
        color=ACCENT,
        ha="center",
        va="center",
        fontsize="small",
        fontweight="bold",
        bbox={
            "boxstyle": "circle,pad=0.25",
            "facecolor": "white",
            "edgecolor": ACCENT,
            "linewidth": 0.9,
        },
        zorder=6,
    )


def _head(ax, start, end, colour) -> None:
    """An arrowhead on a line, to show which way the path runs."""
    ax.annotate(
        "",
        xy=end,
        xytext=start,
        arrowprops={"arrowstyle": "-|>", "color": colour, "linewidth": 0, "mutation_scale": 11},
        zorder=4,
    )


def _loops(ax, loops: dict) -> None:
    """(c) Stress against strain for the bulk and for the surface slice of the layer."""
    strain_range = loops["strain_range"]
    bulk, hard = loops["slices"]
    last = len(bulk["start"]) - 1
    ax.plot([0.0, strain_range], [0.0, 0.0], color=CONTEXT, linewidth=0.6)
    ax.plot(
        *_path(
            bulk["yield"], strain_range, bulk["start"][last], bulk["drop"][last], -bulk["yield"]
        ),
        color=CONTEXT,
        linewidth=1.8,
    )
    ax.plot(
        *_path(hard["yield"], strain_range, hard["start"][0], hard["drop"][0], 0.0),
        color=ACCENT_LIGHT,
        linewidth=1.2,
    )
    ax.plot(
        *_path(
            hard["yield"],
            strain_range,
            hard["start"][last],
            hard["drop"][last],
            hard["bottom"][last],
        ),
        color=ACCENT,
        linewidth=2.2,
    )
    marks = (
        (
            hard["start"][0],
            ACCENT_LIGHT,
            ACCENT,
            "surface slice, first dwell:\nstarts at its yield",
            0.3,
        ),
        (hard["start"][last], ACCENT, ACCENT, "surface slice, steady cycle:\nstarts here", 0.62),
        (bulk["start"][last], CONTEXT, MUTED, "bulk: every dwell\nstarts at its yield", -1.5),
    )
    for stress, colour, ink, label, shift in marks:
        ax.plot(
            [strain_range],
            [stress],
            "o",
            color=colour,
            markersize=5.5,
            markeredgecolor="white",
            clip_on=False,
            zorder=5,
        )
        ax.annotate(
            label,
            xy=(strain_range, stress),
            xytext=(strain_range + 0.45, stress + shift),
            color=ink,
            va="center",
            arrowprops={"arrowstyle": "-", "color": ink, "linewidth": 0.6, "shrinkB": 3},
        )
    # The path of the surface slice, step by step, with arrowheads for its direction.
    top, first_end = hard["yield"], hard["start"][0] - hard["drop"][0]
    steady = hard["start"][last]
    _head(ax, (1.5, 1.5), (1.7, 1.7), ACCENT_LIGHT)
    _head(ax, (strain_range, 2.1), (strain_range, 1.9), ACCENT_LIGHT)
    _head(ax, (2.6, first_end - strain_range + 2.6), (2.4, first_end - strain_range + 2.4), ACCENT)
    _head(ax, (1.0, 1.0 - top), (1.2, 1.2 - top), ACCENT)
    _head(ax, (1.0, 0.0), (1.2, 0.2), CONTEXT)
    _head(
        ax,
        (3.2, bulk["start"][last] - bulk["drop"][last] - 0.8),
        (3.0, bulk["start"][last] - bulk["drop"][last] - 1.0),
        CONTEXT,
    )
    _step(ax, 1.3, 1.85, 1)
    _step(ax, strain_range - 0.33, 2.0, 2)
    _step(ax, 2.0, first_end - strain_range + 2.0 - 0.6, 3)
    _step(ax, 0.75, 0.75 - top + 0.6, 4)
    _step(ax, strain_range + 0.45, (steady + first_end) / 2 - 0.1, 5)
    ax.set_xlim(0.0, strain_range + 3.3)
    ax.set_xticks(range(int(strain_range) + 1))
    ax.set_ylim(-hard["yield"] - 0.3, hard["yield"] + 0.5)
    ax.set_xlabel(r"Strain, $\varepsilon / \varepsilon_{yB}$", loc="left")
    ax.set_ylabel(r"Stress, $\sigma / \sigma_{yB}$")
    ax.set_title("(c) What the cycle does", loc="left")


def setup(loops: dict, brand, height: float = 0.66):
    """The schematic as one figure as wide as the text."""
    fig, _ = tb.chart(brand=brand)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    panels = fig.subplot_mosaic(
        [["section", "section"], ["history", "loops"]],
        width_ratios=[0.8, 1.3],
        height_ratios=[0.8, 1.5],
    )
    _section(panels["section"])
    _history(panels["history"])
    _loops(panels["loops"], loops)
    return fig


CAPTION = (
    "The model and the question. (a) The section is cut into slices that share one strain. "
    "The slices of the layer are harder than the bulk and creep more slowly. A spring in series "
    "gives elastic follow-up. (b) The strain is cycled, with a dwell at the top of each cycle. "
    "(c) Computed stress against strain under strain control, for a strain range of {range:.0f} "
    "bulk yield strains. The axes are in units of the bulk yield stress and yield strain. "
    "The bulk (grey) yields in both directions and starts every dwell at "
    "its yield stress. The surface slice of the layer (blue), with {hard:.1f} times the yield "
    "stress, starts its first dwell at its own yield stress (thin line). Its later dwells "
    "start at {steady:.1f} (thick line). The dwell relaxes the bulk to {relaxed:g} of its yield "
    "stress. The numbers follow the surface slice: 1, first loading, "
    "up to its yield stress; 2, the first dwell, in which its stress relaxes; 3, unloading, "
    "which ends in yield in compression; 4, reloading, which stops below the tensile yield "
    "stress; 5, every later dwell. Steps 3 to 5 then repeat."
)


def caption(loops: dict) -> str:
    hard = loops["slices"][1]
    return CAPTION.format(
        range=loops["strain_range"],
        hard=hard["yield"],
        steady=hard["steady_start"],
        relaxed=loops["bulk_relaxed_to"],
    )
