"""The paper's figures. Each takes results.json as loaded and returns a matplotlib figure in
the look of the papers' kit.

One style throughout. Ordered series (follow-up factors, start stresses, creep exponents)
take one hue from light to dark. One series that the text is about takes the accent colour
and the others step back to grey. Lines are named at their ends, in the text colour.
Reference lines are thin, dashed and grey. Logarithmic axes carry decade ticks only.
"""

from __future__ import annotations

import math

import tabard as tb
from paperkit import (
    KIT,
    number,
)

# Four steps of one hue. They pass the ordinal checks of the palette validator on white.
RAMP = ("#7AADE9", "#4486DB", "#1F5FB8", "#0F2C59")
ACCENT = "#1F5FB8"
CONTEXT = "#8E97A6"
INK = "#111111"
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


def _decades(axis, low: float, high: float) -> None:
    """Ticks at the powers of ten from `low` to `high`, written as plain numbers."""
    powers = range(round(math.log10(low)), round(math.log10(high)) + 1)
    axis.set_ticks([10.0**k for k in powers], [f"{10.0**k:g}" for k in powers])
    axis.set_ticks([], minor=True)


def _name_at_end(ax, x: float, y: float, text: str, *, shift: float = 0.0) -> None:
    """Name a line just beyond its right-hand end."""
    ax.annotate(
        text,
        xy=(x, y),
        xytext=(6, shift),
        textcoords="offset points",
        va="center",
        ha="left",
        color=INK,
        annotation_clip=False,
    )


def follow_up_label(follow_up: float) -> str:
    return "no relaxation" if math.isinf(follow_up) else f"Z = {follow_up:g}"


def relaxation(results: dict):
    """Stress and accumulated damage through one dwell, for four follow-up factors."""
    curves = results["curves"]["relaxation"]
    primary = results["follow_up_benefit"]["primary_stress"]
    fig, (stress_ax, damage_ax) = _figure(0.72, 2, 1, sharex=True)
    for colour, curve in zip(RAMP, curves, strict=True):
        hours = curve["hours"][1:]  # the first sample is time zero, which a log axis cannot show
        name = follow_up_label(number(curve["follow_up"]))
        stress_ax.plot(hours, curve["stress"][1:], color=colour, linewidth=LINE)
        damage_ax.plot(hours, curve["damage"][1:], color=colour, linewidth=LINE)
        _name_at_end(stress_ax, hours[-1], curve["stress"][-1], name)
        _name_at_end(damage_ax, hours[-1], curve["damage"][-1], name)
    stress_ax.axhline(primary, **REFERENCE)
    stress_ax.annotate(
        f"primary stress, {primary:g} MPa",
        xy=(0.012, primary),
        xytext=(0, 4),
        textcoords="offset points",
        color=MUTED,
        va="bottom",
    )
    stress_ax.set_xscale("log")
    stress_ax.set_xlim(1e-2, curves[0]["hours"][-1])
    _decades(stress_ax.xaxis, 1e-2, 1e3)
    stress_ax.set_ylim(0, 330)
    stress_ax.set_ylabel("Stress (MPa)")
    damage_ax.set_yscale("log")
    damage_ax.set_ylim(1e-3, 1.5)
    _decades(damage_ax.yaxis, 1e-3, 1)
    damage_ax.set_ylabel("Creep damage so far")
    damage_ax.set_xlabel("Time in the dwell (h)")
    return fig


def damage_against_follow_up(results: dict):
    """Damage per dwell against the follow-up factor, for four start stresses."""
    curves = results["curves"]["damage_against_follow_up"]
    fig, ax = _figure(0.5)
    for colour, curve in zip(RAMP, curves, strict=True):
        ax.plot(curve["follow_up"], curve["damage"], color=colour, linewidth=LINE)
        _name_at_end(
            ax, curve["follow_up"][-1], curve["damage"][-1], f"{curve['start_stress']:g} MPa"
        )
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(1, curves[0]["follow_up"][-1])
    ax.set_ylim(5e-3, 1.0)
    ticks = [1, 2, 3, 5, 10, 20, 30]
    ax.set_xticks(ticks, [str(tick) for tick in ticks])
    ax.set_xticks([], minor=True)
    _decades(ax.yaxis, 1e-2, 1)
    ax.set_xlabel(r"Elastic follow-up factor, $Z$")
    ax.set_ylabel("Creep damage per dwell")
    return fig


def master_curve(results: dict):
    """The master curve of dwell damage, with solver results for Norton creep (which must lie
    on it) and for the full creep law (which no theorem covers)."""
    study = results["master_curve"]
    curve = study["curve"]
    worst, peak = study["worst_relaxation_ratio"], study["peak"]
    fig, ax = _figure(0.6)
    ax.axvspan(*study["plateau"], color=BAND, linewidth=0)
    ax.plot([0, 1], [1, 0], **REFERENCE)
    ax.annotate(
        "ductility independent of rate: 1 − x",
        xy=(0.24, 0.76),
        xytext=(8, 5),
        textcoords="offset points",
        color=MUTED,
    )
    full = study["full_model_points"]
    ax.plot(
        [point["relaxation_ratio"] for point in full],
        [point["damage_over_reference"] for point in full],
        linestyle="none",
        marker="o",
        markersize=3.6,
        markerfacecolor=CONTEXT,
        markeredgecolor="white",
        markeredgewidth=0.4,
        label="solver, full creep law",
    )
    ax.plot(
        curve["relaxation_ratio"],
        curve["damage_over_reference"],
        color=ACCENT,
        linewidth=2.0,
        label="master curve Φ(x)",
    )
    norton = study["norton_points"]
    ax.plot(
        [point["relaxation_ratio"] for point in norton],
        [point["damage_over_reference"] for point in norton],
        linestyle="none",
        marker="o",
        markersize=4.2,
        markerfacecolor="white",
        markeredgecolor=INK,
        markeredgewidth=0.8,
        label="solver, Norton creep",
    )
    ax.plot([worst], [peak], marker="o", markersize=6, color=ACCENT, zorder=5)
    # The peak is named to the right, above the dashed line, and tied to it by a thin leader.
    ax.annotate(
        f"peak κ = {peak:.3f} at x* = {worst:.3f}",
        xy=(worst, peak),
        xytext=(0.56, 0.63),
        textcoords="data",
        ha="left",
        va="center",
        color=INK,
        arrowprops=dict(arrowstyle="-", color=MUTED, linewidth=0.7, shrinkA=2, shrinkB=4),
    )
    ax.annotate(
        "within 10 % of the peak",
        xy=(sum(study["plateau"]) / 2, 0.02),
        ha="center",
        va="bottom",
        color=MUTED,
    )
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.set_xlabel(r"Relaxation ratio, $x = \sigma_T / \sigma_0$")
    ax.set_ylabel(r"Dwell damage over reference damage, $d_c / d_{\mathrm{ref}}$")
    handles, labels = ax.get_legend_handles_labels()
    order = [1, 2, 0]
    fig.legend(
        [handles[i] for i in order],
        [labels[i] for i in order],
        loc="outside upper center",
        ncols=3,
        frameon=False,
        handlelength=1.6,
    )
    return fig


def exponent_map(results: dict):
    """The worst-case relaxation ratio and the peak of the master curve against the rate
    exponent of the ductility, for three creep exponents."""
    study = results["ductility_ranges"]
    rate_exponents = study["exponent_map"]["rate_exponent"]
    lines = study["exponent_map"]["lines"]
    fig, (ratio_ax, peak_ax) = _figure(0.5, 1, 2)
    colours = iter((RAMP[0], RAMP[2], RAMP[3]))
    handles = []
    for line in lines:
        name = f"n = {line['creep_exponent']:g}"
        if line["stress_exponent"] == 0.0:
            style = dict(color=next(colours), linewidth=LINE)
        else:  # the same creep exponent with a ductility that also falls with stress
            style = dict(color=RAMP[2], linewidth=LINE, linestyle=(0, (4, 2)))
            name += f", m₁ = {line['stress_exponent']:g}"
        ratio_ax.plot(rate_exponents, line["worst_relaxation_ratio"], **style)
        handles += peak_ax.plot(rate_exponents, line["peak"], label=name, **style)
    for ax in (ratio_ax, peak_ax):
        ax.set_xlim(0, 1)
        ax.set_ylim(0, 1)
        ax.set_xlabel(r"Rate exponent of the ductility, $n_1$")
    ratio_ax.set_ylabel(r"Worst-case relaxation ratio, $x^*$")
    peak_ax.set_ylabel("Peak of the master curve κ")
    fig.legend(
        handles=handles,
        loc="outside upper center",
        ncols=len(handles),
        frameon=False,
        handlelength=2.2,
    )
    return fig


def damage_against_creep_rate(results: dict):
    """Damage per dwell against the creep-rate factor, relative to the mean creep law."""
    curves = results["curves"]["damage_against_creep_rate"]
    factors = results["creep_scatter"]["creep_rate_factors"]
    low, high = factors[0], factors[-1]
    fig, ax = _figure(0.54)
    ax.axvspan(low, high, color=BAND, linewidth=0)
    ax.annotate(
        f"scatter band studied, ×{low:g} to ×{high:g}",
        xy=(math.sqrt(low * high), 0.615),
        ha="center",
        va="bottom",
        color=MUTED,
    )
    ax.axhline(1.0, **REFERENCE)
    # Names at the right-hand ends, nudged apart where two lines end close together.
    shifts = {(300.0, 3.0): 4.0, (400.0, 3.0): -4.0}
    for curve in curves:
        rates, damages = curve["creep_rate_factor"], curve["damage"]
        relative = [d / damages[rates.index(1.0)] for d in damages]
        key = (curve["start_stress"], curve["follow_up"])
        emphasised = key == (400.0, 1.0)
        ax.plot(
            rates,
            relative,
            color=ACCENT if emphasised else CONTEXT,
            linewidth=2.0 if emphasised else LINE,
            zorder=3 if emphasised else 2,
        )
        _name_at_end(
            ax,
            rates[-1],
            relative[-1],
            f"{key[0]:g} MPa, Z = {key[1]:g}",
            shift=shifts.get(key, 0.0),
        )
        if emphasised:
            top = max(range(len(relative)), key=relative.__getitem__)
            ax.plot([rates[top]], [relative[top]], "o", color=ACCENT, markersize=5, zorder=4)
            ax.annotate(
                f"most damage at ×{rates[top]:.2g}",
                xy=(rates[top], relative[top]),
                xytext=(-4, 9),
                textcoords="offset points",
                ha="left",
                color=INK,
            )
    ax.set_xscale("log")
    ax.set_xlim(0.1, 10)
    ax.set_ylim(0.6, 1.34)
    ticks = [0.1, 0.2, 0.5, 1, 2, 5, 10]
    ax.set_xticks(ticks, [f"×{tick:g}" for tick in ticks])
    ax.set_xticks([], minor=True)
    ax.set_xlabel("Creep rate ÷ mean creep rate")
    ax.set_ylabel("Damage ÷ damage with the mean creep law")
    return fig


def creep_fatigue_replot(results: dict):
    """Published creep-fatigue tests as dwell damage over reference damage against relaxation
    ratio, with the master curve for the cast's creep exponent and for the median exponent
    that the recorded relaxation implies."""
    study = results["creep_fatigue_replot"]
    curve, rows = study["curve"], study["rows"]
    fig, ax = _figure(0.55)
    ax.axhline(study["peak"], **REFERENCE)
    ax.annotate(
        f"bound κ = {study['peak']:.2f}",
        xy=(0.602, study["peak"]),
        xytext=(0, 4),
        textcoords="offset points",
        color=MUTED,
    )
    ax.plot(curve["relaxation_ratio"], curve["paper_exponent"], color=ACCENT, linewidth=2.0)
    ax.plot(
        curve["relaxation_ratio"], curve["median_implied_exponent"], color=CONTEXT, linewidth=1.4
    )
    ax.annotate(
        f"Φ(x), n = {study['creep_exponent']:g}",
        xy=(0.66, curve["paper_exponent"][60]),
        xytext=(-4, 5),
        textcoords="offset points",
        ha="right",
        color=INK,
    )
    ax.annotate(
        f"Φ(x), n = {study['median_implied_exponent']:.0f}",
        xy=(0.74, curve["median_implied_exponent"][140]),
        xytext=(5, -9),
        textcoords="offset points",
        color=INK,
    )
    ratios = [row["relaxation_ratio"] for row in rows]
    ax.plot(
        ratios,
        [row["at_failure_over_reference"] for row in rows],
        linestyle="none",
        marker="o",
        markersize=4.6,
        markerfacecolor="white",
        markeredgecolor=MUTED,
        markeredgewidth=0.9,
        label="implied by cycles to failure",
    )
    ax.plot(
        ratios,
        [row["recorded_over_reference"] for row in rows],
        linestyle="none",
        marker="o",
        markersize=4.6,
        markerfacecolor=ACCENT,
        markeredgecolor="white",
        markeredgewidth=0.6,
        label="calculated from the recorded relaxation",
    )
    ax.set_xlim(0.6, 1.0)
    ax.set_ylim(0.0, 1.05)
    ax.set_xlabel(r"Relaxation ratio, $x = \sigma_T / \sigma_0$")
    ax.set_ylabel(r"Dwell damage over reference damage, $d_c / d_{\mathrm{ref}}$")
    ax.legend(loc="upper left", frameon=False)
    return fig


def constrained_curves(results: dict):
    """The master curve with a held mean stress, for rising constraint ratios, for the two
    sets of ductility exponents. The curves leave the top of the frame where they pass the
    scale of the unconstrained curve. Their ends run together, so each panel has a legend."""
    cases = results["constraint"]["cases"]
    shown = {"rate": (0.0, 0.2, 0.5, 1.3), "stress_modified": (0.0, 0.5, 1.3, 2.6)}
    titles = {
        "rate": "Ductility against strain rate only",
        "stress_modified": "Stress-modified ductility, cast BQ",
    }
    # Where the dashed line is named: the end at which no curve runs close to it.
    peak_named_at = {"rate": (0.99, "right"), "stress_modified": (0.21, "left")}
    fig, axes = _figure(0.5, 1, 2)
    for ax, case in zip(axes, cases, strict=True):
        name = case["name"]
        at, side = peak_named_at[name]
        ax.axhline(case["peak"], **REFERENCE)
        ax.annotate(
            f"κ = {case['peak']:.2f}",
            xy=(at, case["peak"]),
            xytext=(0, 3),
            textcoords="offset points",
            ha=side,
            color=MUTED,
        )
        curves = [
            min(case["curves"], key=lambda c, a=a: abs(c["constraint"] - a)) for a in shown[name]
        ]
        for colour, curve in zip(RAMP, curves, strict=True):
            ax.plot(
                curve["relaxation_ratio"],
                curve["value"],
                color=colour,
                linewidth=LINE,
                label=f"a = {curve['constraint']:.2g}",
            )
        ax.set_xlim(0.2, 1.0)
        ax.set_ylim(0.0, 1.5)
        ax.set_title(
            f"{titles[name]}\nn = {case['creep_exponent']:g}, n₁ = {case['rate_exponent']:.2f}, "
            f"m₁ = {case['stress_exponent']:.2g}",
            loc="left",
        )
        ax.set_xlabel(r"Relaxation ratio, $x$")
        ax.legend(loc="upper right", frameon=False, handlelength=1.6)
    axes[0].set_ylabel(r"Dwell damage over reference damage, $d_c / d_{\mathrm{ref}}$")
    return fig
