"""The schematic: the layered section, the strain cycle, and the stress-strain response of the
bulk and of the surface slice. Panels (a) and (b) are drawings. Panel (c) is computed: it is drawn
from the start, the end and the bottom stress of each cycle, as the study stores them.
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
    ax.set(xticks=[], yticks=[])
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
        "layer: higher yield stress\nand creep strength,\ngraded to the surface",
        color=ACCENT,
        ha="right",
        va="center",
    )
    ax.text(middle, 0.36, "uniform strain in all slices", color=MUTED, ha="center", va="top")
    _spring(ax, right + 0.18, 10.4, 2.1)
    ax.text(9.5, 2.4, "elastic structure,\nfollow-up $Z$", color=MUTED, ha="center", va="bottom")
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
    ax.text(12.5, 2.1, "cyclic displacement\nwith dwell", color=MUTED, va="center")
    ax.set_title("(a) Layered section (not to scale)", loc="left")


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
    ax.set_title("(b) Strain cycle", loc="left")


def _path(slice_: dict, strain_range: float, cycle: int, before: float):
    """The stress against strain for one cycle of a perfectly plastic slice: loading from the
    stress `before` at zero strain, the dwell, and unloading to zero strain."""
    limit, stiffness = slice_["yield"], slice_["stiffness"]
    start, end, bottom = (slice_[key][cycle] for key in ("start", "end", "bottom"))
    strain, stress = [0.0], [before]
    if before + stiffness * strain_range > limit + 1e-12:  # yields in tension on the way up
        strain.append((limit - before) / stiffness)
        stress.append(limit)
    strain += [strain_range, strain_range]
    stress += [start, end]
    if end - stiffness * strain_range < -limit - 1e-12:  # yields in compression on the way down
        strain.append(strain_range - (end + limit) / stiffness)
        stress.append(-limit)
    strain.append(0.0)
    stress.append(bottom)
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


def _head(ax, path, segment: int, colour, share: float = 0.5) -> None:
    """An arrowhead on one straight piece of a path, at a share of its length."""
    (x0, x1), (y0, y1) = (values[segment : segment + 2] for values in path)
    start, end = (
        (x0 + part * (x1 - x0), y0 + part * (y1 - y0)) for part in (share - 0.02, share + 0.05)
    )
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
    steady_bulk = _path(bulk, strain_range, last, -bulk["yield"])
    first = _path(hard, strain_range, 0, 0.0)
    steady = _path(hard, strain_range, last, hard["bottom"][last])
    ax.plot([0.0, strain_range], [0.0, 0.0], color=CONTEXT, linewidth=0.6)
    ax.plot(*steady_bulk, color=CONTEXT, linewidth=1.8)
    ax.plot(*first, color=ACCENT_LIGHT, linewidth=1.2)
    ax.plot(*steady, color=ACCENT, linewidth=2.2)
    # The labels hang at the top, the middle and the foot of the axes, so that they stay apart
    # when the layout draws the figure shorter.
    marks = (
        (
            hard,
            0,
            ACCENT_LIGHT,
            ACCENT,
            "surface slice, first dwell:\nstart at yield stress",
            "top",
        ),
        (hard, last, ACCENT, ACCENT, "surface slice, steady\ncycle: start of dwell", "center"),
        (bulk, last, CONTEXT, MUTED, "bulk, every dwell:\nstart at yield stress", "bottom"),
    )
    for slice_, cycle, colour, ink, label, side in marks:
        stress = slice_["start"][cycle]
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
            xytext=(strain_range + 0.45, {"top": 1.0, "center": 0.5, "bottom": 0.0}[side]),
            textcoords=ax.get_xaxis_transform(),
            color=ink,
            va=side,
            arrowprops={
                "arrowstyle": "-",
                "color": ink,
                "linewidth": 0.6,
                "shrinkB": 3,
                "relpos": (0.0, 0.5),
            },
        )
    # Which way each path runs, and the steps that the caption names.
    _head(ax, first, 0, ACCENT_LIGHT, 0.6)
    _head(ax, first, 2, ACCENT_LIGHT)
    _head(ax, first, 3, ACCENT, 0.35)
    _head(ax, steady, 0, ACCENT, 0.35)
    _head(ax, steady_bulk, 0, CONTEXT, 0.7)
    _head(ax, steady_bulk, 3, CONTEXT)
    _step(ax, 1.05, 1.85, 1)
    _step(ax, strain_range + 0.24, 1.75, 2)
    _step(ax, 1.55, -1.45, 3)
    _step(ax, 0.7, -1.4, 4)
    _step(ax, strain_range - 0.27, 1.42, 5)
    ax.set_xlim(0.0, strain_range + 2.6)
    ax.set_xticks(range(int(strain_range) + 1))
    ax.set_ylim(-hard["yield"] - 0.3, hard["yield"] + 0.6)
    ax.set_xlabel(r"Strain, $\varepsilon / \varepsilon_{yB}$", loc="left")
    ax.set_ylabel(r"Stress, $\sigma / \sigma_{yB}$")
    ax.set_title("(c) Stress–strain response", loc="left")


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
    "Layered section, strain cycle and stress–strain response. (a) Section divided into slices "
    "that share one strain. The slices of the layer have a higher yield stress and, at equal "
    "stress, a lower creep rate than the bulk. The structure in series, drawn as a spring, "
    "provides elastic follow-up. "
    "(b) Cyclic strain with a dwell at the maximum strain of each cycle. "
    "(c) Computed stress against strain under strain control, for a strain range of {range:.0f} "
    "bulk yield strains, normalised by the yield stress and the yield strain of the bulk. "
    "The bulk (grey) yields in both directions and starts every dwell at "
    "its yield stress. The surface slice of the layer (blue), with {hard:.1f} times the yield "
    "stress and {stiffness:.1f} times the modulus of the bulk, starts its first dwell at its own "
    "yield stress (thin line). Its later dwells "
    "start at {steady:.1f} times the yield stress of the bulk (thick line). In the dwell the bulk "
    "relaxes to {relaxed:g} of its yield stress. The numbers refer to the surface slice: 1, first "
    "loading up to its yield stress; 2, stress relaxation in the first dwell; 3, unloading "
    "to yield in compression; 4, reloading to a stress below the tensile yield "
    "stress; 5, every later dwell. Steps 3 to 5 then repeat."
)


def caption(loops: dict) -> str:
    hard = loops["slices"][1]
    return CAPTION.format(
        range=loops["strain_range"],
        hard=hard["yield"],
        stiffness=hard["stiffness"],
        steady=hard["steady_start"],
        relaxed=loops["bulk_relaxed_to"],
    )
