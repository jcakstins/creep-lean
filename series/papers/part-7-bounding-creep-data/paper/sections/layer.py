"""Section 9: from which share of the area a carburised layer matters, in a wall and in a tube."""

from __future__ import annotations

import numpy as np
import tabard as tb
from paperkit import Context, bullets, closing, proof, sig, text

import figures
import schematic
import tables
from facts import (
    BELOW,
    BENDS,
    BRITTLER,
    EDGE,
    FLANK,
    STRAIGHT,
    facts,
    percent,
    thousands,
)
from part7.carburised import BULK_YIELD, LAYER, LAYER_SLOWER, amplification
from tube import DEPTHS, SITES, area_share

OVER_YIELD = "largest stress in creep over the yield stress"


def span_of(bars: list[dict]) -> str:
    """The range of n (m - 1) that these bars give for their layer."""
    values = [bar["amplification of the layer"] for bar in bars]
    return f"{sig(min(values), 2)} to {sig(max(values), 2)}"


def triple(meshes: list[dict], site: str) -> str:
    """The damage of a region on each mesh, from coarse to fine."""
    first, middle, last = (sig(row["damage"][site], 3) for row in meshes)
    return f"{first}, {middle} and {last}"


def finer(meshes: list[dict], site: str) -> float:
    """How much the damage of a region grows from the middle mesh to the finest."""
    _, middle, last = (row["damage"][site] for row in meshes)
    return last / middle - 1


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    metal, layer = f.metal_threshold, f.layer_threshold
    early = {name: f.share_row(0.05, BENDS, 1e3, name) for name in ("modulus only", "all")}
    late = {name: f.share_row(0.05, BENDS, 3e5, name) for name in ("modulus only", "all")}
    hollow, solid, thin = f.bar_groups
    matters = f.shares_that_matter
    slow = f.results["carburised wall"]["slow layers over fast metal, far face"]
    stronger = 1 + thin["amplification of the layer"] / thin["exponent"]
    needed = stronger / (1 + thin["share"] * (stronger - 1))
    centre, reach, _ = SITES[FLANK]
    plain = f.cases["nothing"]
    shares = {tube: 100 * area_share(LAYER, tube) for tube in ("pipe", "branch")}
    meshes, checked = f.tube_meshes, f.tube_runs["calculix"]
    highest = max(row[OVER_YIELD] for row in f.cases.values())
    theirs, bounds = f.tube_by_calculix, f.tube_bounds
    needs = {
        site: np.ceil(f.best_tube_bound(site)["least yield stress of the metal"]) for site in bounds
    }
    start = {case: row["stress at the start"][FLANK] for case, row in f.cases.items()}
    critical, harmless, first = f.critical_depth, f.harmless_depth, f.depths[0]
    ductility, all_four = f.tube_times("ductility", FLANK), f.tube_times("all four", FLANK)
    no_yield = f.tube_damage("all four, no yield", EDGE) / f.tube_damage("all four", EDGE)
    return [
        "## When does a carburised layer matter? {#sec:layer}",
        text(
            "A finite element model that resolves a thin layer is expensive. When is it worth it?",
            "Carburisation changes four properties of the steel (@tbl:properties). This section",
            "takes them one at a time, gives a rule for the share $phi$ of the area that the layer",
            "takes, and tests it on a boiler tube with a branch.",
        ),
        tables.carburised_properties(),
        "### A rule for the share of the layer {#sec:share}",
        text(
            "Take the wall of @fig:wall once more, with a layer that creeps $s$ times more slowly",
            "than the metal at the same stress, and the exponent $n$ for both. Let $m =",
            "s^(1\\/n)$. At one creep rate the layer carries $m$ times the stress of the metal.",
        ),
        n.statement(
            "layer",
            """In steady creep under a tension, compared with the wall of metal alone: (a) A wall
            that *stays straight* creeps at the rate $(1 + phi (m - 1))^(-n)$. (b) In a wall that
            is *free to bend*, some metal carries at least $1 - (phi \\/ (1 - phi))^2$ times the
            mean stress, whatever layer and metal are and however they creep, as long as the layer
            is in tension. (c) If the layer is thin, the far face of that wall creeps faster by the
            share $2 n (m - 1) phi$, and the layer more slowly by $4 n (m - 1) phi$, up to terms
            of the order $phi^2$.""",
        ),
        proof(
            "(a) Equal rates make the stress of the layer $m$ times that of the metal, and the two",
            "balance the mean stress. (b) Take moments about the line where the layer ends. The",
            "tension acts at the arm $1\\/2 - phi$ of the thickness and the layer pulls on the",
            "other side, so the metal alone must carry at least that moment, on arms from 0 to",
            "$1 - phi$.",
            end=False,
        ),
        closing(
            "(c) The creep rate is linear in the depth. Force and moment balance fix its two",
            "coefficients, and their derivative with respect to $phi$ at $phi = 0$ gives the two",
            "numbers.",
        ),
        text(
            "Part (b) is the surprise. A hard layer protects a wall that is held straight. *No*",
            "layer protects a wall that can bend: a layer of 10 % lowers the highest stress in the",
            "metal by 1.2 % at the very most. In fact it raises it, by (c).",
        ),
        text(
            "All of the creep data enters through one number, $n (m - 1)$. It is at least $ln s$",
            "and close to it for a large $n$, so the exponent hardly matters. Here it is",
            f"{sig(amplification(LAYER_SLOWER), 2)}. For the layer to change the metal by 10 %, it",
            "must take about $0.1 \\/ (n (m - 1))$ of the area if the wall stays straight, or",
            f"{100 * 0.1 / amplification(LAYER_SLOWER):.1f} %, and two thirds of that,",
            f"{100 * 0.1 / 1.5 / amplification(LAYER_SLOWER):.1f} %, if it can bend.",
        ),
        tb.figure(
            figures.by_share(f),
            caption=(
                "Creep damage in a flat wall with a layer of 0.25 mm on one face, over the damage "
                "at the same place of a wall without carburisation, after 30 000 hours under a "
                "mean stress of 200 MPa. The horizontal axis is the layer over the thickness of "
                f"the wall, which runs from {LAYER / 0.0025:.0f} mm to {LAYER / 0.4:.1f} mm. (a) "
                "The metal in the sixth of the wall farthest from the layer. (b) The layer, with "
                f"its lower ductility. The rules are {n.name('layer')} (a) and (c). Arrows: the "
                "shares named in the text."
            ),
            label="fig:share",
        ),
        text(
            "@fig:share compares the rule with runs in time, with all four changes. *The metal*",
            f"creeps 10 % more than without a layer from a share of {percent(metal[BENDS])} % on",
            f"if the wall can bend, and 10 % less from {percent(metal[STRAIGHT])} % on if it stays",
            "straight. *The layer* is another matter. At one creep strain it takes",
            f"{sig(BRITTLER, 2)} times the damage of the metal, since it breaks at a smaller",
            "strain. There is no share below which this vanishes. Only its slower creep works",
            "against it, and only a thick layer creeps slowly enough: it has less damage than",
            f"plain metal above a share of {percent(layer[BENDS])} % (bends) or",
            f"{percent(layer[STRAIGHT])} % (straight).",
        ),
        text(
            "*Modulus against creep rate.* Before creep a stiffer layer acts by the same formulas",
            "with $n = 1$ and the ratio of the moduli for $m$. That ratio, 1.31, is close to the",
            "ratio of the stresses in steady creep, $m = 1.36$. So the modulus gives the layer its",
            "extra stress at once, and the slower creep keeps it there. Alone, the modulus dies",
            "out: with a layer of 5 % in a wall that can bend, the metal has crept",
            f"{percent(early['modulus only']['metal'] - 1)} % more after 1 000 hours and",
            f"{sig(100 * (late['modulus only']['metal'] - 1), 1)} % more after 300 000 hours. With",
            f"all changes it is {percent(early['all']['metal'] - 1)} % and",
            f"{percent(late['all']['metal'] - 1)} %.",
        ),
        "### What the tests say about the layer {#sec:bars}",
        text(
            "The rule turns a creep test of a bar with a layer into the number that it needs. If",
            "the bar crept $R$ times more slowly than the metal alone, with the share $phi_0$ of",
            f"its section carburised, {n.name('layer')} (a) gives",
        ),
        tb.equation("n (m - 1) = n (R^(1\\/n) - 1) / phi_0 approx (ln R) / phi_0.", label="eq:bar"),
        tb.figure(
            figures.bar_tests(f),
            caption=(
                "What tests of carburised bars at 550 °C say. (a) The creep rate over that of the "
                "metal alone: a hollow bar (radii 3 and 3.5 mm, layer 0.25 mm, 260 MPa) "
                "[@cakstins2020], and solid bars of 7 mm diameter with layers of 0.138 mm (200 to "
                "296 MPa) and 0.034 mm (240 MPa) [@eatonmckay2022]. The lines are the rule for the "
                "smallest and the largest value of $n (m - 1)$ from the filled marks. (b) The "
                "share from which the layer changes the creep of the metal by 10 %, by the rule. "
                "Same marks."
            ),
            label="fig:bars",
        ),
        text(
            "@fig:bars a reads seven published tests in this way. The hollow bar gives",
            f"{sig(hollow['amplification of the layer'], 2)}, and the five solid bars with the",
            f"deeper layer {span_of(solid)}. So the layer of the solid bars acts two to three",
            "times more strongly than the thesis assumes. One reason may be the depth. It is",
            "quoted to where the hardness is 1.2 times that of the metal, and the steel is",
            "hardened deeper than that. Another may be ageing, as the bars of metal alone were not",
            "heated in the same way first. The bar with the thinnest layer would need the value",
            f"{thin['amplification of the layer']:.0f} and a stress of",
            f"{float(sig(needed * 240, 2)):.0f} MPa in the layer, which is not credible. It is",
            "left out of what follows.",
        ),
        text(
            "Two of the solid bars point to a layer slower than the slow edge of the band of",
            "@tbl:wall-data. This does no harm to the bound. In the wall that can bend, over fast",
            "metal, the damage of the far face after 30 000 hours at 200 MPa is",
            f"{sig(slow['slowest of the band'], 3)} with the slowest layer of the band and",
            f"{sig(slow['no creep'], 3)} with a layer that does not creep at all.",
        ),
        text(
            "The rule then says from which share a layer changes the metal by 10 %: from",
            f"{100 * min(matters[BENDS]):.1f} to {100 * max(matters[BENDS]):.1f} % of the area if",
            f"the wall can bend, and from {100 * min(matters[STRAIGHT]):.1f} to",
            f"{100 * max(matters[STRAIGHT]):.1f} % if it stays straight. For a layer of 0.25 mm on",
            f"one face, 1 % is a wall of 25 mm and {100 * max(matters[STRAIGHT]):.1f} % one of",
            f"{LAYER / max(matters[STRAIGHT]):.0f} mm. Boiler tubes are thinner than both.",
        ),
        "### A boiler tube with a branch {#sec:boiler}",
        text(
            "The tube of @fig:tube-branch has the layer of 0.25 mm all over its outside. This is",
            f"{shares['pipe']:.1f} % of the area of the tube and {shares['branch']:.1f} % of that",
            "of the branch. The pressure is that of service, 16.8 MPa inside less 3.9 MPa outside,",
            f"for 250 000 hours at 550 °C. The mesh has {thousands(plain['elements'])} quadratic",
            f"elements and {thousands(plain['unknown displacements'])} unknown displacements. The",
            "metal yields at 131 MPa and the layer at 400 MPa, without",
            "hardening.",
        ),
        tb.figure(
            schematic.thin_tube(f.tube_shape, centre, reach),
            caption=(
                "A boiler tube with a branch, in mm, with the sizes of the thesis [@cakstins2020]: "
                "tube Ø50.8 with a wall of 5.38, branch Ø38.1 with a wall of 4.06. The layer, in "
                "blue, is on the outside, where the gas is. It is drawn four times too thick in "
                "(a) and (b). The pressure $p = 12.9$ MPa acts inside, and the cut ends carry the "
                "pull of closed ends. (c) The flank, where the layer is stressed most, to scale, "
                f"and the region of {reach:g} mm whose mean damage is asked for."
            ),
            label="fig:tube-branch",
        ),
        tables.one_at_a_time(f),
        text("@tbl:one-at-a-time answers what each change does:"),
        bullets(
            "**Ductility** matters most. It multiplies the damage of the layer by "
            f"{sig(ductility, 2)} and touches nothing else.",
            f"**Modulus** raises the damage {sig(f.tube_times('modulus', FLANK), 2)} times. The "
            f"stiffer layer starts at {start['modulus']:.0f} MPa in place of "
            f"{start['nothing']:.0f} MPa.",
            f"**Yield stress** alone raises it {sig(f.tube_times('yield stress', FLANK), 2)} "
            "times, as the layer hardly yields. It matters together with the modulus: the layer "
            f"that is stiff *and* strong starts at {start['all four']:.0f} MPa.",
            "**Creep rate** works the other way. The metal of this tube creeps so little that the "
            "stresses hardly move in 250 000 hours. At the same stress the layer creeps more "
            f"slowly, and its damage falls to {percent(f.tube_times('creep rate', FLANK))} %.",
            f"**Together** they give {sig(all_four, 2)} times the damage of a tube without "
            "carburisation.",
            "**The metal** gains from the layer. Below the flank it has "
            f"{percent(1 - f.tube_times('all four', BELOW))} % less damage, and at the edge of the "
            f"bores {percent(1 - f.tube_times('all four', EDGE))} % less.",
        ),
        text(
            "The *yield stress of the metal* matters more than any one property of the layer. At",
            "the edge of the bores the elastic stress is far above it. A model without yield gives",
            f"{sig(no_yield, 2)} times the damage there. This is why @sec:yield is needed.",
        ),
        tb.figure(
            figures.by_depth(f),
            caption=(
                "The boiler tube of @fig:tube-branch (outside radius 25.4 mm, wall 5.38 mm, "
                "pressure 12.9 MPa, 250 000 hours, usual creep rates) with layers from "
                f"{DEPTHS[0]:g} to {DEPTHS[-1]:g} mm. (a) The mean damage of the layer at the "
                "flank and of the metal at the edge of the bores. (b) The creep strain over that "
                f"of the same tube without a layer. The grey line is {n.name('layer')} (a)."
            ),
            label="fig:tube-depth",
        ),
        text(
            "@fig:tube-depth varies the depth. *The thinnest layer has the most damage.* It is",
            "strained by the metal below and too thin to relieve it. A deeper layer takes more of",
            "the load, and its own stress falls. Up to a depth of",
            f"{critical:.2f} mm, {100 * area_share(critical):.1f} % of the area, the layer at",
            "the flank is the most damaged place of this tube. Beyond that it is the edge of the",
            f"bores. Only from {harmless:.1f} mm on, {100 * area_share(harmless):.0f} %, has the",
            "layer less damage than plain metal in its place.",
        ),
        text(
            "The metal below the flank is relieved at every depth. It creeps",
            f"{percent(1 - f.tube_creep(first, BELOW))} % less already with a layer of",
            f"{first['depth']:g} mm, {100 * first['area share of the tube']:.1f} % of the area.",
            "This is more than the rule for a straight wall says, because the flank is also bent,",
            "and the layer sits on the outer face, where it takes most of the bending. The edge of",
            "the bores is on the inner face and gains at most",
            f"{percent(1 - f.tube_creep(f.depths[-1], EDGE))} %.",
        ),
        text(
            "All these values are small. Steady pressure alone does not crack this tube within",
            "250 000 hours if the creep rates are the usual ones. Thermal stress, repeated",
            "start-ups and the residual stress of welds are not in this model.",
        ),
        "### Every creep rate in the band {#sec:tube-bounds}",
        text(
            "So far the creep rates were the usual ones. @tbl:tube-bounds lets them vary over the",
            "band of @tbl:wall-data: metal within a factor of 2, and a layer whose rate is open by",
            f"a factor of nearly {f.layer_width}. The worst material found has",
            f"{sig(bounds[FLANK]['worst material found'] / bounds[FLANK]['middle run'], 2)} times",
            "the usual damage at the flank and",
            f"{sig(bounds[EDGE]['worst material found'] / bounds[EDGE]['middle run'], 2)} times at",
            "the edge of the bores. Both are still far below 1, but a search is no proof.",
        ),
        tables.tube_bounds(f),
        text(
            "**The proved bound is of no use for this tube.** It is far above the worst material",
            "found, and it holds only for a metal that is stronger than this one: it needs a yield",
            f"stress of {needs[FLANK]:.0f} MPa for the flank and of {needs[EDGE]:.0f} MPa for the",
            f"edge of the bores, and the metal has {BULK_YIELD:.0f} MPa. There are two reasons.",
            "The damage is small, while the trial must first pay for the plastic strain of its",
            "start. And the correction that makes a trial good, the backward run, raises its",
            "stress above the yield stress. The next step is a search for the best trial that",
            "stays below it. For the wall and the steam pipe, which start from the elastic stress,",
            "the bound is far closer (@sec:wall and @sec:bounds).",
        ),
        "### Checks",
        text(
            "**Mesh.** On three meshes with",
            ", ".join(thousands(row["elements"]) for row in meshes[:-1]),
            f"and {thousands(meshes[-1]['elements'])} elements the damage of the layer at the",
            f"flank is {triple(meshes, FLANK)}, and that of the metal at the edge of the bores",
            f"{triple(meshes, EDGE)}. From the middle mesh, which is used here, to the finest the",
            f"first rises by {100 * finer(meshes, FLANK):.1f} % and the second by",
            f"{100 * finer(meshes, EDGE):.1f} %.",
        ),
        text(
            "**Yield.** The model lets the metal yield while the pressure comes on, and not later.",
            "This is right if creep does not raise the stress above the yield stress again. In the",
            f"runs of @tbl:one-at-a-time it goes at most {100 * (highest - 1):.1f} % above it, and",
            f"with all four changes {100 * (f.cases['all four'][OVER_YIELD] - 1):.2f} %.",
        ),
        text(
            "**CalculiX.** The plastic strain of the first loading at the edge of the bores is",
            f"{sig(checked['plastic strain']['here'], 3)} % by our solver and",
            f"{sig(checked['plastic strain']['by CalculiX'], 3)} % by CalculiX. For the same",
            "materials without yield, with the error of its time steps removed as in",
            f"@sec:calculix, CalculiX gives a damage of {sig(theirs[FLANK], 3)} for the layer at",
            f"the flank and {sig(theirs[EDGE], 3)} for the metal at the edge of the bores. Our",
            f"solver gives {sig(f.tube_damage('all four, no yield', FLANK), 3)} and",
            f"{sig(f.tube_damage('all four, no yield', EDGE), 3)}.",
        ),
        "### When to worry {#sec:worry}",
        bullets(
            "**The layer itself: always.** It breaks at a smaller strain, so it is damaged more "
            "than plain metal at any small share of the area. Only a thick layer that also creeps "
            "slowly escapes this.",
            "**The metal below: from about 1 % of the area.** The rule and the tests of bars give "
            f"{100 * min(matters[BENDS]):.1f} to {100 * max(matters[STRAIGHT]):.1f} % for a change "
            "of 10 %. Below that the layer can be left out of the creep model, and its damage can "
            "be worked out afterwards from the strain of the metal.",
            "**The sign depends on the support.** Held straight, as in a closed tube, the metal is "
            "relieved. Free to bend, as in a strip or a flat test piece with one carburised face, "
            "it creeps more.",
            "**Four properties, four effects.** The ductility sets the damage of the layer. The "
            "modulus sets its stress early, the yield stress limits that stress, and the creep "
            "rate decides how long it stays.",
        ),
    ]
