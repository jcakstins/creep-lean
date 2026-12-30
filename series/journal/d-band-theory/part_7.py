"""What the article takes from Part VII: its equations, some of its numbers, and the figures.

The values of Section 6 are those of study.json. `study.py` in this folder writes it with the
package of Part VII, and `_as_in_the_paper` compares it with the results that Part VII prints. The
figures are drawn here, so that every line and marker can be told apart without colour.
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
from articlekit import pipe_table
from matplotlib.patches import Polygon, Rectangle
from paperkit import Context, sig
from paperkit.drawing import (
    AMBER,
    BLUE,
    CUT,
    GREY,
    INK,
    SMALL,
    area,
    arrow,
    blank,
    figure,
    graph_axes,
    plot_axes,
    point_to,
    write,
)

from facts import facts

LINE = 1.4
SLOW = "#C9DAF2"  # the fibre that creeps more slowly
MOST = "creep strain of the most stressed face"
LEAST = "creep strain of the least stressed face"
DAMAGE = "damage of the least stressed fibre"
EDGE = "extension of the loaded edge"
HOLE = "mean hoop strain at the hole"
HOLE_DAMAGE = "mean damage at the hole"
IN_THE_PAPER = {  # the names that the stored results of the paper have for the same
    MOST: "strain of the most stressed face",
    LEAST: "strain of the least stressed face",
    DAMAGE: DAMAGE,
    EDGE: "stretch of the loaded edge",
    HOLE: "hoop strain at the hole",
}
STUDY = json.loads((Path(__file__).resolve().parent / "study.json").read_text(encoding="utf-8"))
MEASURED = 11**0.5  # a factor of 11 between the limits of the band

# The equations that the article writes with other letters than the technical paper, or that stand
# there in the text of a statement. A pair of the band is (s, r), and (x, y) in the paper.
EQUATIONS = {
    "eq:one-stress": r"M_i = \{(s, r) \mid g_i(s) \leq r \leq h_i(s)\} ,",
    "eq:mises": r"M_i = \{(s, r) \mid r = \lambda \, \mathrm{dev}\, s, \quad \lambda \geq 0, \quad "
    r"g_i(\left\| \mathrm{dev}\, s \right\|) \leq \left\| r \right\| "
    r"\leq h_i(\left\| \mathrm{dev}\, s \right\|)\} .",
    "eq:weighted": r"D_w(T) = \sum_i \varphi_i \, w_i \, \omega_i(T) , \quad w_i \geq 0 .",
    "eq:stress": r"\sigma_i = \sigma_i^{\mathrm{el}}(t) + E_i \left( \sum_j R_{ij} \, c_j "
    r"- c_i \right) ,",
    "eq:two": r"c_i^{\mathrm{slow}}(t) \leq c_i(t) \leq c_i^{\mathrm{fast}}(t) ,",
    "eq:two-damage": r"\omega_i(T) \leq c_i^{\mathrm{fast}}(T) \, / \, "
    r"\varepsilon_{f,i}^{\min} .",
    "eq:two-proof": r"\sigma_i - \sigma_i^{\mathrm{fast}} = E_i \left( \sum_j R_{ij} \, b_j d_j "
    r"- b_i d_i \right) \leq E_i d_i \left( \sum_j R_{ij} \, b_j - b_i \right) = 0 .",
    "eq:three": r"(1 + \kappa)(1 + \xi)^n = 2 (1 - 2\xi)^n , \quad "
    r"\xi = \frac{q - 1}{1 + 2q} , \quad q = \left( \frac{2}{1 + \kappa} \right)^{1/n} > 1 .",
    "eq:gap": r"\Phi_i(t) = \sup_{(s, r) \in M_i(t)} (\hat{\sigma}_i - s) : (r - \hat{r}_i) .",
    "eq:fitzpatrick": r"\Phi_i = L_i(\hat{\sigma}_i, \hat{r}_i) - \hat{\sigma}_i : \hat{r}_i , "
    r"\quad L_i(\hat{\sigma}, \hat{r}) = \sup_{(s, r) \in M_i} "
    r"\left[ \hat{r} : s + r : \hat{\sigma} - r : s \right] .",
    "eq:damage-gap": r"\Phi_i^D(t) = \sup_{(s, r) \in M_i(t)} \left[ (\hat{\sigma}_i - s) : "
    r"(r - \hat{r}_i) + k \, \frac{w_i \, \overline{r}}{\varepsilon_{f,i}^{\min}} \right] , \quad "
    r"\overline{r} = \sqrt{2/3} \, \left\| r \right\| .",
    "eq:damage-bound": r"D_w(T) \leq \frac{1}{k} \left[ \int_0^T \sum_i \varphi_i \, \Phi_i^D "
    r"\, dt + \mathcal{W}(\hat{\rho}) \right] .",
    "eq:same-load": r"\sum_i \varphi_i \, x_i : Y_i v = 0 \quad \text{for every } v , \quad "
    r"S_i x_i + e_i = Y_i z .",
    "eq:energy-rate": r"\dot{\mathcal{W}}(x) = \sum_i \varphi_i \, x_i : S_i \dot{x}_i "
    r"= - \sum_i \varphi_i \, x_i : \dot{e}_i "
    r"= \sum_i \varphi_i \, (\hat{\sigma}_i - \sigma_i) : (\dot{c}_i - \hat{r}_i) .",
    "eq:energy-limit": r"\dot{\mathcal{W}}(x) \leq \sum_i \varphi_i \, \Phi_i^D - k \dot{D}_w .",
    "eq:displacement": r"P(u) \leq P(\hat{u}) - k f + \frac{1}{k} \left[ \int_0^T "
    r"\sum_i \varphi_i \, \Phi_i \, dt + \mathcal{W}(\hat{\rho}) \right] "
    r"- \sum_i \varphi_i \, \sigma_{P,i} : \hat{c}_i(0) .",
    "eq:mises-gap": r"\Phi = \sup_{\tau \geq 0, \; g(\tau) \leq \gamma \leq h(\tau)} "
    r"\left( \left\| \gamma \, \mathrm{dev}\, \hat{\sigma} + \tau \, \hat{r} \right\| "
    r"- \tau \gamma \right) "
    r"- \hat{\sigma} : \hat{r} .",
    "eq:adjoint": r"- \dot{b}_i^* = \Lambda_i(t) \, a_i , \quad b_i^*(T) = 0 , \quad "
    r"a = \sigma_P + \rho(b^*) .",
}
STORED = "in the stored results of the paper, which does not print it"
OWN = "from study.json of this article"


def _row(where: str, **wanted) -> dict:
    """The one row of study.json with these values."""
    (row,) = (
        row
        for row in STUDY[where]
        if all(
            np.isclose(row[key], value) if isinstance(value, float) else row[key] == value
            for key, value in wanted.items()
        )
    )
    return row


def _above(row: dict, bound: str = "bound, optimised") -> str:
    """By how many per cent a bound exceeds the largest value found."""
    return f"{100 * (row[bound] / row['largest found'] - 1):.0f}"


def _listed(values: list[str]) -> str:
    return ", ".join(values[:-1]) + " and " + values[-1]


def _relative(row: dict, key: str) -> str:
    """A value over that of the reference solution."""
    return sig(row[key] / row["reference"], 3)


def _as_in_the_paper(paper: Context) -> None:
    """Stop if study.json differs from the stored results of the paper for the same case."""
    same = {"largest found": "worst material found", "bound, optimised": "bound"}
    for row in STUDY["section"] + STUDY["plate"]:
        for old in facts(paper).close:
            if (old["factor"], old["quantity"]) != (
                row["factor"],
                IN_THE_PAPER.get(row["quantity"]),
            ):
                continue
            for new, name in {
                "reference": "middle run",
                "highest rates": "fast run",
                **same,
            }.items():
                assert np.isclose(row[new] + row["elastic"], old[name], rtol=2e-3), (row, name)


def numbers(paper: Context) -> dict[str, str]:
    """Every number that the draft and the checklist print, by the name it has there."""
    _as_in_the_paper(paper)
    f = facts(paper)
    falling, yields = STUDY["two bars, curve that falls"], STUDY["three bars, one yields"]
    assert falling["between"] > max(falling["slow"], falling["fast"]), "so the text"
    assert yields["slow"] > yields["fast"], "so the text"
    for low, middle, high in zip(
        *(
            [row for row in paper.results["three fibres"] if row["exponent"] == n]
            for n in (1, 5, 10)
        ),
        strict=True,
    ):
        rates = [row["creep rate over that of the fast run"] for row in (low, middle, high)]
        assert low["k"] == 1 or rates == sorted(rates), "the text says that n = 5 is between"
    checks = paper.results["worst material"]
    found, mixed = "worst found by the adjoint", "worst of all 64 mixtures"
    assert all(row[found] > row[mixed] * (1 - 1e-6) for row in checks), "so the text"
    return (
        {
            "linear_half": f.fibre(1, 0.5),
            "power_half": f.fibre(10, 0.5),
            "linear_zero": f.fibre(1, 0.0),
            "power_zero": f.fibre(10, 0.0),
            "mixtures": mixed.split()[3],
            "mixture_cases": str(len(checks)),
            "tetrahedra": f.plate.split()[0],
        }
        | _of_the_section()
        | _of_the_plate()
        | _of_the_wall()
    )


def _of_the_section() -> dict[str, str]:
    strain, damage = (_row("section", factor=2.0, quantity=what) for what in (LEAST, DAMAGE))
    wide = _row("section", factor=MEASURED, quantity=DAMAGE)
    lower = _row("section", factor=1.5, quantity=DAMAGE)
    most = [row for row in STUDY["section"] if row["quantity"] == MOST]
    assert all(row["bound, optimised"] < 1.002 * row["largest found"] for row in most), (
        "so the text"
    )
    whole, half, small = (_row("region", share=share) for share in (1.0, 0.5, 1 / 24))
    assert whole["largest found"] < 1.001 * whole["highest rates"], "so the text"
    assert whole["bound, reference solution"] < 1.002 * whole["largest found"], "so the text"
    reference = "bound, reference solution"
    return {
        "strain_fast": _relative(strain, "highest rates"),
        "strain_found": _relative(strain, "largest found"),
        "strain_ratio": sig(strain["largest found"] / strain["highest rates"], 2),
        "strain_above_2": _above(strain),
        "damage_fast": _relative(damage, "highest rates"),
        "damage_found": _relative(damage, "largest found"),
        "damage_reference": _relative(damage, reference),
        "damage_adjoint": _relative(damage, "bound, with adjoint solution"),
        "damage_bound": _relative(damage, "bound, optimised"),
        "damage_above_15": _above(lower),
        "damage_above_2": _above(damage),
        "reference_above_15": _above(lower, reference),
        "reference_above_2": _above(damage, reference),
        "wide_fast": _relative(wide, "highest rates"),
        "wide_found": _relative(wide, "largest found"),
        "wide_bound": _relative(wide, "bound, optimised"),
        "wide_reference": _relative(wide, reference),
        "fibres": f"{1 / small['share']:.0f}",
        "region_half": _above(half),
        "region_small": _above(small),
        "region_half_reference": _above(half, reference),
        "region_small_reference": _above(small, reference),
    }


def _of_the_plate() -> dict[str, str]:
    at_hole = [row for row in STUDY["plate"] if row["quantity"] in (HOLE, HOLE_DAMAGE)]
    below = max(100 * (1 - row["highest rates"] / row["largest found"]) for row in at_hole)
    return {
        "hole_share": sig(100 * at_hole[0]["share"], 2),
        "plate_fast_below": str(int(np.ceil(below))),
    }


def _of_the_wall() -> dict[str, str]:
    later = "plastic strain of the reference solution after the first heating"
    ratio = "highest over lowest yield stress"
    walls, low = STUDY["wall"], STUDY["wall, lower thermal stress"]
    assert all(row[later] > 1 for row in walls), "more than one yield strain, in every cycle"
    assert all(
        max(row[later], row[later.replace("reference solution", "adverse material")]) == 0
        for row in low
    ), "the text says at the first heating only"
    above = {(row["factor"], row[ratio]): _above(row) for row in walls}
    steps = STUDY["wall, one law"]
    below = max(100 * (1 - row["upper curve"] / row["largest found"]) for row in walls)
    return {
        "wall_above_low": above[1.02, 1],
        "wall_above_high": above[2.0, 1],
        "wall_above_5": above[1.5, 1.05],
        "wall_above_25": above[1.5, 1.25],
        "wall_fast_below": str(int(np.ceil(below))),
        "steps_used": str(walls[0]["steps of a change"]),
        "steps_tried": _listed([str(row["steps of a change"]) for row in steps]),
        "steps_excess": _listed([_above(row) for row in steps]),
    }


NEW = {
    "mixtures": STORED,
    "mixture_cases": STORED,
    **dict.fromkeys((*_of_the_section(), *_of_the_plate(), *_of_the_wall()), OWN),
}


def tables(paper: Context) -> dict[str, str]:
    """The bounds for the plate. Figure 4 shows those for the section."""
    heads = ["Quantity", "$F$", "Highest creep rates", "Largest value found"]
    heads += ["Bound, reference solution", "Bound, optimised"]
    rows = []
    for what, name in (
        (EDGE, "Extension of the edge"),
        (HOLE, "Mean hoop strain at the hole"),
        (HOLE_DAMAGE, "Mean damage at the hole"),
    ):
        for factor in (2.0, MEASURED):
            row = _row("plate", factor=factor, quantity=what)
            cells = [_relative(row, key) for key in ("highest rates", "largest found")]
            cells += [
                f"{_relative(row, bound)} ({_above(row, bound)} %)"
                for bound in ("bound, reference solution", "bound, optimised")
            ]
            rows.append([name, "$\\sqrt{11}$" if factor == MEASURED else f"{factor:g}", *cells])
    return {"plate": pipe_table(heads, rows, (22, 8, 12, 12, 18, 18))}


# ------------------------------------------------------------------------------------ schematics


def _larger(*panels) -> None:
    """Text at the axes that can be read when the figure is as wide as the page of the journal."""
    for ax in panels:
        ax.tick_params(labelsize=SMALL + 1)
        for text in (ax.xaxis.label, ax.yaxis.label, ax.title):
            text.set_fontsize(SMALL + 2)


def scatter_band():
    """The band of creep rates, and a structure whose points may lie anywhere in it."""
    fig, (graph, beam) = figure(0.40, (1.0, 1.25))
    x = np.linspace(0, 1, 50)
    low, high = 0.08 + 0.62 * x, 0.30 + 0.62 * x
    graph.fill_between(x, low, high, color=CUT, linewidth=0)
    graph.plot(x, high, color=INK, linewidth=LINE)
    graph.plot(x, low, color=INK, linewidth=LINE, linestyle="--")
    rng = np.random.default_rng(3)
    stress = np.repeat(np.linspace(0.12, 0.9, 6), 3)
    graph.plot(
        stress,
        0.08 + 0.62 * stress + 0.22 * rng.uniform(0.1, 0.9, 18),
        "o",
        color=BLUE,
        markersize=3.5,
    )
    graph.plot(
        x, 0.19 + 0.62 * x + 0.075 * np.sin(11 * x), color=AMBER, linewidth=LINE, linestyle="-."
    )
    graph.set_xlim(0, 1.32)
    graph.set_ylim(0, 1.05)
    write(graph, 1.02, 0.93, r"$h(\sigma)$, upper", ha="left")
    write(graph, 1.02, 0.70, r"$g(\sigma)$, lower", ha="left")
    point_to(graph, "material in\nthe band", (0.55, 0.52), (0.30, 0.90))
    point_to(graph, "tests", (0.744, 0.65), (0.86, 0.30))
    plot_axes(graph, r"$\log\,\sigma$", r"$\log\,\dot{\varepsilon}_c$", "(a) Creep data")

    blank(beam, (-1.5, 11.0), (-3.4, 4.2), "(b) Structure")
    area(beam, np.array([(-0.45, -1.6), (0, -1.6), (0, 1.6), (-0.45, 1.6)]), hatch="////")
    area(beam, np.array([(0, -1), (8, -1), (8, 1), (0, 1)]))
    for place in np.linspace(0.4, 7.6, 10):
        arrow(beam, (place, 2.1), (place, 1.05), size=7, width=0.8)
    arrow(beam, (0.4, 2.1), (7.6, 2.1), head="-", width=0.8)
    write(beam, 4.0, 2.6, r"load $Q(t)$")
    beam.plot((1.4, 4.1, 6.6), (0.55, -0.5, 0.45), "o", color=BLUE, markersize=4)
    point_to(
        beam,
        "point $i$ with the stress $\\sigma_i$\nand any creep rate from\n"
        r"$g(\sigma_i)$ to $h(\sigma_i)$",
        (4.1, -0.5),
        (4.6, -2.55),
    )
    along = np.linspace(0, 8, 40)
    beam.plot(along, -0.9 * (along / 8) ** 2, color=AMBER, linewidth=1.1, linestyle="--")
    arrow(beam, (8.5, 0.0), (8.5, -0.9), size=7, width=0.9, color=AMBER)
    write(beam, 8.8, -0.45, r"$P(u)$", ha="left")
    return fig


def three_fibres(paper: Context):
    """A section of three fibres of which the last creeps more slowly: the steady creep rates for a
    linear law, and the creep rate of the first against that of the last."""
    kappa = 0.5
    outer = 6 / (5 + kappa)
    rates = (outer, 3 - 2 * outer, kappa * outer)
    fig, (sketch, profile, graph) = figure(0.38, (1.45, 1.0, 1.15))
    blank(sketch, (-2.4, 9.9), (-3.1, 2.4), "(a) Three equal fibres")
    names = {1.0: "fibre 1", 0.0: "fibre 2", -1.0: "fibre 3, slower"}
    for y, name in names.items():
        face = SLOW if y < 0 else CUT
        area(
            sketch,
            np.array([(0, y - 0.38), (6, y - 0.38), (6, y + 0.38), (0, y + 0.38)]),
            face=face,
        )
        write(sketch, 3.0, y, name)
    for x in (-0.25, 6.0):
        area(sketch, np.array([(x, -1.5), (x + 0.25, -1.5), (x + 0.25, 1.5), (x, 1.5)]), face=GREY)
    arrow(sketch, (6.25, 0), (8.3, 0))
    arrow(sketch, (-0.25, 0), (-2.2, 0))
    write(sketch, 8.9, 0, "$N$")
    write(sketch, 3.0, -2.3, "end plates plane, free to rotate")

    blank(profile, (-0.3, 1.95), (-1.75, 1.85), "(b) Steady creep rate")
    profile.set_aspect("auto")
    profile.add_patch(
        Polygon([(0, 1), (rates[0], 1), (rates[2], -1), (0, -1)], facecolor=CUT, linewidth=0)
    )
    profile.plot((rates[0], rates[2]), (1, -1), color=INK, linewidth=LINE)
    profile.plot((1, 1), (-1.25, 1.25), color=GREY, linewidth=1.0, linestyle="--")
    for y, rate in zip(names, rates, strict=True):
        arrow(profile, (0, y), (rate, y), width=1.1, size=8, color=BLUE if y < 0 else INK)
        write(profile, max(rate, 1) + 0.08, y, f"{rate:.2f}", ha="left")
    arrow(profile, (0, -1.3), (0, 1.65), width=0.8, size=7)
    write(profile, -0.16, 1.55, "$y$")
    write(profile, 1.0, 1.45, "equal rates", color=GREY)
    write(profile, 0.9, -1.58, r"$\dot{\varepsilon}_c$ / rate for equal fibres")

    share = np.linspace(0, 1, 101)
    looks = {1: ("-", "o", BLUE), 10: ("-.", "^", INK)}
    for exponent, (dash, marker, color) in looks.items():
        root = (2 / (1 + share)) ** (1 / exponent)
        curve = (1 + (root - 1) / (1 + 2 * root)) ** exponent
        stored = [r for r in paper.results["three fibres"] if r["exponent"] == exponent]
        at = [round(100 * r["k"]) for r in stored]
        found = [r["creep rate over that of the fast run"] for r in stored]
        assert np.allclose(curve[at], found, rtol=1e-6), "the curve is that of the paper"
        graph.plot(
            share,
            curve,
            color=color,
            linestyle=dash,
            marker=marker,
            markevery=sorted(at),
            markersize=4.5,
            linewidth=LINE,
            clip_on=False,
            label=f"$n$ = {exponent}",
        )
    graph_axes(
        graph,
        "(c) Fibre 1",
        r"$\kappa$, rate factor of fibre 3",
        "creep rate / rate for equal fibres",
    )
    graph.set_xlim(0, 1.0)
    graph.set_ylim(1.0, 1.3)
    graph.legend(loc="upper right", frameon=False, fontsize=SMALL + 1, handlelength=2.8)
    _larger(graph)
    return fig


def gap():
    """The gap between a point of the trial solution and the band, for a single stress."""
    fig, (_, ax, _) = figure(0.44, (0.35, 1.0, 0.35))
    for side in (fig.axes[0], fig.axes[2]):
        side.set_axis_off()
    s = np.linspace(0, 1.45, 200)
    slow, fast = 0.28, 0.85
    ax.fill_between(s, slow * s**3, fast * s**3, color=CUT, linewidth=0)
    ax.plot(s, slow * s**3, color=INK, linewidth=LINE, linestyle="--")
    ax.plot(s, fast * s**3, color=INK, linewidth=LINE)
    trial = (1.18, 0.34)
    grid = np.linspace(0, 1.5, 3000)
    _, at, rate = max(
        ((trial[0] - g) * (f * g**3 - trial[1]), g, f * g**3) for g in grid for f in (slow, fast)
    )
    ax.add_patch(
        Rectangle(
            (at, trial[1]), trial[0] - at, rate - trial[1], facecolor="#F3D9A4", edgecolor=AMBER
        )
    )
    guide = {"color": GREY, "linewidth": 0.6, "linestyle": ":"}
    ax.vlines((at, trial[0]), 0, (rate, trial[1]), **guide)
    ax.hlines((trial[1], rate), 0, (trial[0], at), **guide)
    ax.plot(*trial, "o", color=BLUE, markersize=6)
    ax.plot(at, rate, "o", markerfacecolor="white", markeredgecolor=AMBER, markersize=6)
    ax.set_xlim(0, 1.5)
    ax.set_ylim(0, 1.5)
    plot_axes(ax, "stress", "creep rate")
    _larger(ax)
    ax.set_xticks([at, trial[0]], ["$s$", r"$\hat\sigma$"], fontsize=SMALL + 3)
    ax.set_yticks([trial[1], rate], [r"$\hat r$", "$r$"], fontsize=SMALL + 3)
    ax.tick_params(length=0)
    large = {"fontsize": SMALL + 1.5}
    write(ax, (at + trial[0]) / 2, (rate + trial[1]) / 2, r"$\Phi$", fontsize=SMALL + 3)
    write(ax, 1.13, 1.40, "$h$", ha="right", **large)
    write(ax, 1.42, 0.92, "$g$", ha="left", **large)
    point_to(ax, "trial solution", trial, (1.30, 0.13), **large)
    point_to(ax, "maximising\npair", (at, rate), (0.42, 1.05), **large)
    return fig


# --------------------------------------------------------------------------------------- results

SERIES = {
    "bound, reference solution": (
        "bound, reference solution as trial",
        dict(color=AMBER, linestyle="-.", marker="^"),
    ),
    "bound, optimised": ("bound, optimised trial", dict(color=INK, linestyle="-", marker="o")),
    "largest found": (
        "largest value found",
        dict(color=BLUE, linestyle="--", marker="s", markerfacecolor="white"),
    ),
}
FAST = ("fast solution", dict(color=GREY, linestyle=":", marker="D"))
SECTION = SERIES | {"highest rates": FAST}  # no stress is compressive in it, as study.py checks
WALL = SERIES | {"upper curve": FAST}


def _draw(ax, at: list[float], rows: list[dict], series: dict) -> None:
    for key, (name, look) in series.items():
        relative = [row[key] / row["reference"] for row in rows]
        ax.plot(at, relative, label=name, linewidth=LINE, markersize=4.5, **look)


def _legend_above(fig, ax) -> None:
    handles, labels = ax.get_legend_handles_labels()
    fig.legend(
        handles,
        labels,
        loc="outside upper center",
        ncols=2,
        frameon=False,
        fontsize=SMALL + 1,
        handlelength=3.2,
    )


def _values(row: dict, series: dict) -> list[str]:
    """A row of the data file, over the reference solution."""
    return [f"{row[key] / row['reference']:.5g}" for key in series]


def section_bounds():
    """The bounds, the largest value found and the fast solution for the section of six fibres, and
    the damage of a region of a finer section against its size."""
    fig, panels = figure(0.52, (1.0, 1.0, 1.0))
    names = [name for name, _ in SECTION.values()]
    rows = [("quantity", "scatter_factor", "share_of_the_depth", *names)]
    for ax, quantity, title in (
        (panels[0], LEAST, "(a) Creep strain"),
        (panels[1], DAMAGE, "(b) Creep damage"),
    ):
        found = [row for row in STUDY["section"] if row["quantity"] == quantity]
        _draw(ax, [row["factor"] for row in found], found, SECTION)
        graph_axes(ax, title, "scatter factor $F$", "")
        ax.set_xlim(1, 3.45)
        ax.set_xticks([1, 2, 3])
        ax.set_ylim(bottom=0)
        rows += [(quantity, f"{row['factor']:.4g}", "", *_values(row, SECTION)) for row in found]
    ax, regions = panels[2], STUDY["region"]
    _draw(ax, [row["share"] for row in regions], regions, SECTION)
    graph_axes(ax, "(c) Mean damage, $F$ = 2", "region / depth of section", "")
    ax.set_xscale("log")
    ax.set_xticks([0.05, 0.1, 0.2, 0.5, 1], ["0.05", "0.1", "0.2", "0.5", "1"])
    ax.minorticks_off()
    ax.set_ylim(bottom=0)
    rows += [
        ("mean damage of a region", 2, f"{row['share']:.4g}", *_values(row, SECTION))
        for row in regions
    ]
    panels[0].set_ylabel("value / reference solution")
    _larger(*panels)
    _legend_above(fig, panels[0])
    return fig, rows


def wall_bounds():
    """The bounds, the largest creep strain found and the fast solution for the wall that yields in
    every heating cycle."""
    fig, panels = figure(0.50, (1.0, 1.0))
    ratio = "highest over lowest yield stress"
    known = [row for row in STUDY["wall"] if row[ratio] == 1]
    scatter = [row for row in STUDY["wall"] if row["factor"] == 1.5]
    for ax, at, chosen, title, label in (
        (panels[0], "factor", known, "(a) Known yield stress", "scatter factor $F$"),
        (panels[1], ratio, scatter, "(b) $F$ = 1.5", "highest / lowest yield stress"),
    ):
        _draw(ax, [row[at] for row in chosen], chosen, WALL)
        graph_axes(ax, title, label, "")
        ax.set_ylim(bottom=0)
    panels[0].set_xlim(1, 2.05)
    panels[1].set_xlim(0.99, 1.26)
    panels[0].set_ylabel("creep strain / reference solution")
    _larger(*panels)
    _legend_above(fig, panels[0])
    names = [name for name, _ in WALL.values()]
    rows = [("scatter_factor", "highest_over_lowest_yield_stress", *names)]
    rows += [(row["factor"], row[ratio], *_values(row, WALL)) for row in STUDY["wall"]]
    return fig, rows


def figures(paper: Context) -> dict[str, object]:
    return {
        "fig-1": scatter_band(),
        "fig-2": three_fibres(paper),
        "fig-3": gap(),
        "fig-4": section_bounds(),
        "fig-5": wall_bounds(),
    }
