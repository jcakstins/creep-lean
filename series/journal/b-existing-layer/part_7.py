"""What the article takes from the technical paper on bounds for scattered creep data: a branched
boiler tube with a carburised layer, the material data of the boiler steel and the steady state of
a wall with a layer.

The straight wall whose bulk yields is new. It comes from bar_runs.json, which bar_runs.py writes.
The homogeneous assessment of the tube with each layer depth is new as well. It divides the stored
creep strain of the tube without a layer by the ductility of the layer.
"""

from __future__ import annotations

import json
from pathlib import Path

from articlekit import pipe_table
from paperkit import Context, sig
from paperkit.drawing import BLUE, GREY, INK, SMALL, figure, graph_axes

import figures as drawings
import schematic
from facts import BRITTLER, FLANK, Facts, facts
from part7 import carburised as steel
from tube import SITES, area_share

OWN = json.loads(Path(__file__).with_name("bar_runs.json").read_text("utf-8"))
USUAL = 100_000.0  # hours: the time of the table and of the figure
EQUATIONS = {
    "eq:share": r"\frac{\dot{\varepsilon}^{\ast}}{\dot{\varepsilon}_0} = "
    r"\left[1 + \phi\left(\rho - 1\right)\right]^{-n}",
}
WALL = "the straight wall whose bulk yields, computed by bar_runs.py"
DEPTH = "damage of the tube over the homogeneous assessment, from the stored results"
NEW = {
    **dict.fromkeys(
        (
            "yields_from",
            "low_ratio",
            "low_ratio_high",
            "ratio_mid_120",
            "ratio_mid_low",
            "ratio_mid_high",
            "corrected",
            "ratio_140_low",
            "ratio_140_high",
            "ratio_160_low",
            "ratio_160_high",
            "damage_160_high",
            "assessed_160",
            "ratio_200_low",
            "ratio_200_high",
            "bulk_rate_low",
            "bulk_rate_high",
            "tau_120",
            "stiff_ratio",
            "stiff_damage",
            "smooth_100_low",
            "smooth_100_high",
            "smooth_120_low",
            "smooth_120_high",
            "smooth_damage_low",
            "smooth_damage_high",
            "smooth_layer",
            "smooth_bound",
            "primary_low",
            "primary_high",
            "onset",
            "relief",
        ),
        WALL,
    ),
    **dict.fromkeys(("thin_ratio", "ratio_0125", "ratio_1"), DEPTH),
    "rate": "the coefficient of the creep law of the thesis at 200 MPa, per hour",
    "thin_ends": "stored stresses at the end of the dwell, with the thinnest layer and without",
    "rho_fine": "the creep strength ratio of the boiler steel to three decimals",
    "tube_from": "the second of the five layer depths, printed only as a tick of a graph",
    "thin_excess_strain": "the excess for the thinnest layer as a creep strain, in %",
    "thin_start": "stored stresses at the start of the dwell, with the thinnest layer and without",
    "thin_tube": "the stored damage of the tube with the thinnest layer, printed only as a graph",
    "fast_layer": "stored damage of the tube with twice the creep rate of the bulk everywhere",
    "fast_assessed": "twice the homogeneous assessment, the most that it can be at twice the rate",
    "second_limit": "Corollary 4 with the data of the boiler steel, computed here",
    "second_yield": "twice the yield strain of the boiler steel, computed here",
    "yield_ratio": "ratio of two proof stresses that the paper prints",
    "mesh_coarse": "the damage of the layer on the coarse mesh, stored",
    "mesh_usual": "the damage of the layer on the usual mesh, stored",
    "mesh_fine": "the damage of the layer on the fine mesh, stored",
}


def homogeneous(row: dict) -> float:
    """The homogeneous assessment of the layer at the flank of the tube, for this layer depth."""
    return BRITTLER * row["without"]["damage"][FLANK]


def pick(load: float, hours: float = USUAL, slower: float = steel.LAYER_SLOWER) -> list[dict]:
    """The computed walls with this load, one for each slope of the hardening."""
    return [
        row
        for row in OWN["wall"]
        if (row["load"], row["hours"], row["slower"]) == (load, hours, slower)
    ]


def smooth(load: float, hours: float = USUAL, slower: float = steel.LAYER_SLOWER) -> list[dict]:
    """The same walls with a smooth tensile curve, one for each exponent, the highest first."""
    rows = [
        row
        for row in OWN["smooth"]
        if (row["load"], row["hours"], row["slower"]) == (load, hours, slower)
    ]
    return sorted(rows, key=lambda row: -row["curve"])


def over(row: dict) -> float:
    """The damage of the layer over the homogeneous assessment."""
    return row["damage"] / row["assessment"]


def stress_ratio(row: dict, when: str) -> float:
    """The mean stress of the layer of the tube over that at the same place without a layer."""
    return row["with"][when][FLANK] / row["without"][when][FLANK]


def numbers(paper: Context) -> dict[str, str]:
    f = facts(paper)
    strength = steel.LAYER_SLOWER ** (1 / steel.EXPONENT)
    measured = [row for row in OWN["wall"] if row["slower"] == steel.LAYER_SLOWER]
    below = [over(row) for row in measured if row["load"] < 130]
    assert max(below) < 1, "conservative if the bulk does not yield"
    at = {load: [over(row) for row in measured if row["load"] == load] for load in (140, 160, 200)}
    assert min(at[140] + at[160]) > 1, "exceeded at every time and for every slope"
    fast = [over(row) for row in OWN["wall"] + OWN["smooth"] if row["slower"] == 1.0]
    assert min(fast) > 1, "exceeded in every case"
    hard = pick(160.0)
    walls = OWN["wall"] + OWN["smooth"]
    assert all(row["corrected"] >= row["damage"] for row in walls), "the advice covers all"
    assert min(map(over, OWN["smooth"])) > 1, "exceeded with every smooth curve"
    curved = {load: sorted(map(over, smooth(load))) for load in (100.0, 120.0)}
    (stiff,) = (row for row in OWN["stiffest"] if row["hours"] == USUAL)
    (middle,) = (row for row in smooth(120.0) if row["curve"] == 8.0)
    harmed = [row["damage"] for row in smooth(120.0)]
    first_creep = [row["ratio"] for row in OWN["primary"]]
    tube = {row["depth"]: row["with"]["damage"][FLANK] / homogeneous(row) for row in f.depths}
    assert [ratio > 1 for ratio in tube.values()] == [True] + 4 * [False], "so the text"
    first = f.depths[0]
    thin = [stress_ratio(first, when) for when in ("stress at the start", "stress at the end")]
    assert thin[1] < thin[0] < strength, "so the text"
    coarse, usual, fine = (row["damage"][FLANK] for row in f.tube_runs["meshes"])
    yields = steel.LAYER_YIELD / steel.BULK_YIELD
    modulus = steel.LAYER_MODULUS / steel.BULK_MODULUS
    strain = 100 * steel.BULK_YIELD / steel.BULK_MODULUS
    limits = {f"{strain * (yields + x) / modulus:.2f}" for x in (modulus, strength)}
    (limit,) = limits  # the two strain ranges are one number to two places
    most = 2 * f.tube_damage("ductility", FLANK)
    share = steel.LAYER / 3.0
    return {
        "exponent": f"{steel.EXPONENT:.2f}",
        "slower": f"{steel.LAYER_SLOWER:.0f}",
        "ductility": f"{100 * steel.LAYER_DUCTILITY:.2f}",
        "bulk_ductility": f"{100 * steel.BULK_DUCTILITY:.1f}",
        "yields_from": f"{OWN['load at which the bulk of the wall yields']:.0f}",
        "low_ratio": sig(min(below), 2),
        "low_ratio_high": sig(max(below), 2),
        "tau_120": f"{pick(120.0)[0]['ratio at the start']:.2f}",
        "ratio_140_low": sig(min(at[140]), 2),
        "ratio_140_high": sig(max(at[140]), 2),
        "ratio_160_low": sig(min(at[160]), 2),
        "ratio_160_high": sig(max(at[160]), 2),
        "assessed_160": sig(hard[0]["assessment"], 2),
        "damage_160_high": sig(max(row["damage"] for row in hard), 2),
        "corrected": sig(max(row["corrected"] for row in hard), 2),
        "ratio_mid_120": sig(over(pick(120.0)[0]), 2),
        "ratio_mid_low": sig(min(map(over, hard)), 2),
        "ratio_mid_high": sig(max(map(over, hard)), 2),
        "rho": f"{strength:.2f}",
        "ratio_200_low": sig(min(at[200]), 2),
        "ratio_200_high": sig(max(at[200]), 2),
        "bulk_rate_low": sig(min(fast), 2),
        "bulk_rate_high": sig(max(fast), 2),
        "onset": sig(OWN["plastic strain on loading for a ratio of rho, %"], 1),
        "stiff_ratio": sig(over(stiff), 2),
        "stiff_damage": sig(stiff["damage"], 2),
        "smooth_100_low": sig(curved[100.0][0], 2),
        "smooth_100_high": sig(curved[100.0][-1], 2),
        "smooth_120_low": sig(curved[120.0][0], 2),
        "smooth_120_high": sig(curved[120.0][-1], 2),
        "smooth_damage_low": sig(min(harmed), 2),
        "smooth_damage_high": sig(max(harmed), 2),
        "smooth_layer": sig(middle["damage"], 2),
        "smooth_bound": sig(middle["bound"], 2),
        "primary_low": sig(min(first_creep), 2),
        "primary_high": sig(max(first_creep), 2),
        "rate": f"{1e8 * steel.RATE:.2f}",
        "rho_fine": f"{strength:.3f}",
        "relief": f"{100 * (1 - (1 + share * (strength - 1)) ** -steel.EXPONENT):.0f}",
        "tube_share": f"{100 * area_share(steel.LAYER, 'pipe'):.1f}",
        "tube_damage": sig(f.tube_damage("all four", FLANK), 3),
        "tube_homogeneous": sig(f.tube_damage("ductility", FLANK), 3),
        "fast_layer": sig(f.tube_bounds[FLANK]["all fast"], 3),
        "fast_assessed": sig(most, 3),
        "thin_start": f"{thin[0]:.3f}",
        "thin_ends": f"{thin[1]:.3f}",
        "thin_excess_strain": sig(
            100 * steel.LAYER_DUCTILITY * (first["with"]["damage"][FLANK] - homogeneous(first)), 1
        ),
        "tube_from": f"{f.depths[1]['depth']:g}",
        "thin_tube": sig(first["with"]["damage"][FLANK], 2),
        "thin_ratio": sig(tube[0.0625], 3),
        "ratio_0125": sig(tube[0.125], 2),
        "ratio_1": sig(tube[1.0], 2),
        "mesh_coarse": sig(coarse, 3),
        "mesh_usual": sig(usual, 3),
        "mesh_fine": sig(fine, 3),
        "yield_ratio": f"{yields:.2f}",
        "second_limit": limit,
        "second_yield": f"{2 * strain:.2f}",
    }


def walls(_facts: Facts) -> str:
    """The straight wall: the homogeneous assessment beside the damage of the layer. Each row has a
    tensile curve of the bulk."""
    times = sorted({row["hours"] for row in OWN["wall"]})
    rows = []
    for load in sorted({row["load"] for row in OWN["wall"]}):
        slopes = [f"$H={row['hardening'] / 1e3:.0f}$" for row in pick(load)]
        kinds = [(pick, place, name) for place, name in enumerate(slopes)]
        if len({row["damage"] for row in pick(load)}) == 1:  # the bulk stays elastic
            names = [f"$N={row['curve']:.0f}$" for row in smooth(load)]
            kinds = [(pick, 0, "elastic")]
            kinds += [(smooth, place, name) for place, name in enumerate(names)]
        for find, place, name in kinds:
            row = find(load)[place]
            rows.append(
                (
                    f"{load:.0f}" if (find, place) == (pick, 0) else "",
                    name,
                    f"{row['ratio at the start']:.2f}",
                    sig(row["assessment"], 2),
                    sig(row["damage"], 2),
                    sig(row["bound"], 2),
                    *(sig(over(find(load, hours)[place]), 2) for hours in times),
                    sig(over(find(load, slower=1.0)[place]), 2),
                )
            )
    heads = (
        "$P$ (MPa)",
        "Bulk",
        r"$\tau$",
        "$D_h$",
        "$D_L$",
        "Bound",
        "Ratio, 30\u00a0000\u00a0h",
        "Ratio, 100\u00a0000\u00a0h",
        "Ratio, 250\u00a0000\u00a0h",
        "Ratio, layer like bulk",
    )
    return pipe_table(heads, rows, (8, 10, 7, 9, 9, 9, 11, 12, 12, 13))


SLOPES = (  # the look of each slope of the hardening in GPa
    (2, dict(color=BLUE, linestyle="-", marker="o")),
    (5, dict(color=INK, linestyle="--", marker="s", markerfacecolor="white")),
    (20, dict(color=GREY, linestyle="-.", marker="^")),
)


def by_load():
    """The straight wall after 100 000 h: the damage of the layer over the assessment, and both."""
    fig, (ratio, harm) = figure(0.50, (1.0, 1.0))
    for slope, look in SLOPES:
        rows = [row for row in OWN["sweep"] if row["hardening"] == 1e3 * slope]
        load = [row["load"] for row in rows]
        look = look | {"linewidth": 1.5, "markersize": 4.5, "markevery": (2 * (slope == 5), 6)}
        ratio.plot(load, [over(row) for row in rows], label=f"$H$ = {slope} GPa", **look)
        harm.plot(load, [row["damage"] for row in rows], label=f"layer, $H$ = {slope} GPa", **look)
    ratio.plot(load, [over(row) for row in OWN["smooth sweep"]], color=INK, linestyle=":",
               linewidth=1.5, marker="D", markersize=4, markevery=(4, 6), label="smooth, $N$ = 8",
               )  # fmt: skip
    harm.plot(load, [row["assessment"] for row in rows], color=INK, linestyle=":", linewidth=1.8,
              label="homogeneous assessment")  # fmt: skip
    yields = OWN["load at which the bulk of the wall yields"]
    ratio.axhline(1.0, color=GREY, linewidth=0.8, linestyle=":")
    ratio.axvline(yields, color=GREY, linewidth=0.9, linestyle="-.")
    harm.axhline(1.0, color=GREY, linewidth=0.8, linestyle="-.")
    ratio.set_yscale("log")
    harm.set_yscale("log")
    drawings._plain_ticks(ratio.yaxis, (0.5, 1, 2, 5, 10, 20))
    drawings._plain_ticks(harm.yaxis, (0.0001, 0.001, 0.01, 0.1, 1))
    ratio.set_ylim(0.4, 150)
    harm.set_ylim(5e-5, 4)
    stress = "mean stress $P$, MPa"
    graph_axes(ratio, "", stress, "$D_L$ / $D_h$")
    graph_axes(harm, "", stress, "creep damage after 100 000 h")
    for ax, title in ((ratio, "(a) Ratio to the assessment"), (harm, "(b) Damage of the layer")):
        ax.set_xlim(80, 200)
        ax.set_title(title, loc="left", fontsize=SMALL + 1, pad=8)
        place = "upper right" if ax is ratio else "lower right"
        ax.legend(frameon=False, fontsize=SMALL, loc=place, handlelength=2.8)
    return fig


def by_depth(f: Facts):
    """The boiler tube with layers of five depths: the damage beside the homogeneous assessment, and
    the stress of the layer over that of the tube without one."""
    fig, (harm, stress) = figure(0.52, (1.0, 1.0))
    depth = [row["depth"] for row in f.depths]
    look = {"markersize": 5, "linewidth": 1.4}
    harm.plot(depth, [row["with"]["damage"][FLANK] for row in f.depths], color=BLUE, marker="o",
              label="layer", **look)  # fmt: skip
    harm.plot(depth, [homogeneous(row) for row in f.depths], color=INK, linestyle="--", marker="s",
              markerfacecolor="white", label="homogeneous assessment", **look)  # fmt: skip
    for when, name, style in (
        ("stress at the start", "start of the dwell", dict(color=BLUE, marker="o")),
        ("stress at the end", "end of the dwell",
         dict(color=INK, linestyle="--", marker="s", markerfacecolor="white")),
    ):  # fmt: skip
        stress.plot(depth, [stress_ratio(row, when) for row in f.depths], label=name, **style,
                    **look)  # fmt: skip
    strength = steel.LAYER_SLOWER ** (1 / steel.EXPONENT)
    stress.axhline(strength, color=GREY, linewidth=1.1, linestyle=":")
    stress.text(1.0, strength + 0.005, r"$\rho$", color=INK, ha="right", va="bottom")
    harm.set_yscale("log")
    drawings._plain_ticks(harm.yaxis, (0.001, 0.002, 0.005, 0.01, 0.02))
    harm.set_ylim(0.0009, 0.021)
    stress.set_ylim(1.1, 1.4)
    graph_axes(harm, "", "layer depth, mm", "creep damage after 250 000 h")
    graph_axes(stress, "", "layer depth, mm", "stress / stress without a layer")
    for ax, title in ((harm, "(a) Damage"), (stress, "(b) Mean stress of the layer")):
        ax.set_xscale("log")
        drawings._plain_ticks(ax.xaxis, (0.0625, 0.125, 0.25, 0.5, 1))
        ax.set_xlim(0.055, 1.15)
        ax.set_title(title, loc="left", fontsize=SMALL + 1, pad=8)
        ax.legend(frameon=False, fontsize=SMALL, loc="lower left", handlelength=2.8)
    return fig


def boiler_tube(f: Facts, centre: tuple[float, float], reach: float):
    """The drawing of the tube, with the name of the bulk clear of the edge of the wall."""
    fig = schematic.thin_tube(f.tube_shape, centre, reach)
    (name,) = (text for ax in fig.axes for text in ax.texts if text.get_text() == "bulk")
    x, y = name.get_position()
    name.set_position((x + 1.7, y - 0.4))
    return fig


def tables(paper: Context) -> dict[str, str]:
    return {"wall": walls(facts(paper))}


def figures(paper: Context) -> dict[str, object]:
    f = facts(paper)
    centre, reach, _ = SITES[FLANK]
    return {"fig-2": by_load(), "fig-4": boiler_tube(f, centre, reach), "fig-5": by_depth(f)}
