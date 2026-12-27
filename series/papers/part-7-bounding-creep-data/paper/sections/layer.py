"""Section 10: from which share of the area a carburised layer matters, in a wall and in a tube."""

from __future__ import annotations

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
    over,
    percent,
    span,
    thousands,
)
from part7.carburised import (
    BULK_MODULUS,
    EXPANSION,
    EXPONENT,
    LAYER,
    LAYER_MODULUS,
    LAYER_SLOWER,
    POISSON,
    amplification,
    temperature_difference,
)
from tube import DEPTHS, FINER, SITES, area_share

DWELL_STARTS = "stress of the layer at the start of the first and the last dwell"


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


PLASTIC = "plastic strain, %"


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    metal, layer = f.metal_threshold, f.layer_threshold
    early = {name: f.share_row(0.05, BENDS, 1e3, name) for name in ("modulus only", "all")}
    late = {name: f.share_row(0.05, BENDS, 3e5, name) for name in ("modulus only", "all")}
    hollow, solid, thin = f.bar_groups
    matters = f.shares_that_matter
    usual_layer = amplification(LAYER_SLOWER)
    stronger_layers = [bar["amplification of the layer"] / usual_layer for bar in solid]
    slow = f.results["carburised wall"]["slow layers over fast metal, far face"]
    stronger = 1 + thin["amplification of the layer"] / thin["exponent"]
    needed = stronger / (1 + thin["share"] * (stronger - 1))
    centre, reach, _ = SITES[FLANK]
    plain = f.cases["nothing"]
    shares = {tube: 100 * area_share(LAYER, tube) for tube in ("pipe", "branch")}
    meshes, first_loading = f.tube_meshes, f.tube_runs["calculix"]["plastic strain"]
    theirs, bounds = f.tube_by_calculix, f.tube_bounds
    once_tube, five = f.dwells(1.0, 1), f.dwells(1.0, 5)
    harder_once, harder = f.dwells(1.3, 1), f.dwells(1.3, 5)
    loaded, relaxed = (
        f.tube_runs["properties"]["all four"][f"stress at the {when}"][EDGE]
        for when in ("start", "end")
    )
    heat = {(where, row["thermal stress"]): row for where, row in f.heated_rows(25)}
    once = {(where, row["thermal stress"]): row for where, row in f.heated_rows(1)}
    hot = heat["the layer", 100]["middle run"] / heat["the layer", 0]["middle run"]
    apart = max(abs(row["middle run"] / once[key]["middle run"] - 1) for key, row in heat.items())
    first_start, last_start = heat["the layer", 100][DWELL_STARTS]
    heated_excess = [over(row) for row in heat.values() if row["worst material found"] > 1e-3]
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
            """The wall carries a mean tension, and the layer on one face takes the share $phi < 1$
            of its thickness. (a) A wall that is *held straight* creeps in steady creep with tension
            in layer and metal at $(1 + phi (m - 1))^(-n)$ times the rate of the metal alone, for
            every $n > 0$. (b) In a wall that is *free to bend*, so that no moment acts, some metal
            carries at least $1 - (phi \\/ (1 - phi))^2$ times the mean stress, whatever layer and
            metal are and however they creep, as long as the layer is nowhere in compression. (c)
            Let layer and metal follow the two power laws again, and let the wall that is free to
            bend stay plane and be in steady creep at rates that change smoothly with $phi$. To the
            first order in $phi$ its far face creeps faster than the metal alone by the share $2 n
            (m - 1) phi$, and the face of the layer more slowly by $4 n (m - 1) phi$.""",
        ),
        proof(
            "(a) Equal rates make the stress of the layer $m$ times that $x$ of the metal, and the",
            "two balance the mean stress, so $x = 1 \\/ (1 + phi (m - 1))$ of it. The rate is",
            "$x^n$. (b) Take moments about the line where the layer ends. The tension acts at the",
            "arm $1\\/2 - phi$ of the thickness. The layer pulls on the other side or not at all,",
            "so the metal alone must carry at least that moment, on arms from 0 to $1 - phi$. If",
            "its stress is nowhere above $S$, the moment is at most $S (1 - phi)^2 \\/ 2$. So $S",
            ">= (1 - 2 phi) \\/ (1 - phi)^2 = 1 - (phi \\/ (1 - phi))^2$.",
            end=False,
        ),
        closing(
            "(c) The creep rate is linear in the depth. Force and moment balance fix its two",
            "coefficients, and their derivative with respect to $phi$ at $phi = 0$ gives the two",
            "numbers (Appendix B).",
        ),
        text(
            "Part (b) is the surprise. A hard layer protects a wall that is held straight. *No*",
            "layer in tension protects a wall that can bend: a layer of 10 % lowers the highest",
            f"stress in the metal by {sig(100 * (0.1 / 0.9) ** 2, 2)} % at the very most. A thin",
            "layer that creeps more slowly than the metal in fact raises it, by (c). It does so in",
            "the third of the wall farthest from the layer. The rest of the metal creeps more",
            "slowly than without a layer, as the creep rate falls in a straight line from the far",
            "face to the layer.",
        ),
        text(
            "All of the creep data enters through one number, $n (m - 1)$. For a layer that creeps",
            "more slowly it is at least $ln s$, and close to it for a large $n$, so the exponent",
            f"hardly matters. Here it is {sig(usual_layer, 2)}. For the layer to change the metal",
            "by 10 %, it must take about $0.1 \\/ (n (m - 1))$ of the area if the wall stays",
            f"straight, or {100 * 0.1 / usual_layer:.1f} %. If it can bend, two thirds of that,",
            f"{100 * 0.1 / 1.5 / usual_layer:.1f} %, change the mean over the farthest sixth of",
            "the wall by 10 % (Appendix B).",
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
            "@fig:share compares the rule with runs in time, with all four changes. *The metal* in",
            "the sixth of the wall farthest from the layer creeps 10 % more than without a layer",
            f"from a share of {percent(metal[BENDS])} % on if the wall can bend. It creeps 10 %",
            f"less from {percent(metal[STRAIGHT])} % on if the wall stays straight.",
            "*The layer* is another matter.",
            f"At one creep strain it takes {sig(BRITTLER, 2)} times the damage of the metal, since",
            "it breaks at a smaller strain. There is no share below which this vanishes. Only its",
            "slower creep works against it, and only a thick layer creeps slowly enough: it has",
            "less damage than",
            f"plain metal above a share of {percent(layer[BENDS])} % (bends) or",
            f"{percent(layer[STRAIGHT])} % (straight).",
        ),
        text(
            "*Modulus against creep rate.* Before creep a stiffer layer acts by the same formulas",
            "with $n = 1$ and the ratio of the moduli for $m$. That ratio,",
            f"{LAYER_MODULUS / BULK_MODULUS:.2f}, is close to the ratio of the stresses in steady",
            f"creep, $m = {LAYER_SLOWER ** (1 / EXPONENT):.2f}$. So the modulus gives the layer",
            "its extra stress at once, and the slower creep keeps it there. Alone, the modulus",
            "dies out: with a layer of 5 % in a wall that can bend, the metal has crept",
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
            f"deeper layer {span_of(solid)}. So the layer of the solid bars acts",
            f"{min(stronger_layers):.1f} to {max(stronger_layers):.1f} times as strongly as the",
            "thesis assumes. One reason may be the depth. It is",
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
            "metal yields at 131 MPa and the layer at 400 MPa, without hardening. The pressure",
            "comes on in 10 hours. *The layer is there before the pressure*, as in a",
            "pre-carburised part. In service it forms under load, which @sec:limits discusses.",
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
            "250 000 hours if the creep rates are the usual ones.",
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
            "**The bound settles it.** It is below 1 in both places, by proof. So under the steady",
            "pressure *no* material in the band uses up the mean ductility of either place in this",
            "tube model, not even one whose layer creeps at any rate within that factor of nearly",
            f"{f.layer_width}, from point to point and in time. This holds for the mean over each",
            "place, not for the worst point in it, and at the least ductility of @tbl:wall-data.",
            f"The bound is {sig(bounds[FLANK]['bound'], 2)} at the",
            f"flank and {sig(bounds[EDGE]['bound'], 2)} at the edge of the bores. The search",
            "matters here. The first trial, from the backward run, gives",
            f"{sig(bounds[FLANK]['bound of the recipe'], 2)} and",
            f"{sig(bounds[EDGE]['bound of the recipe'], 2)}.",
        ),
        text(
            "The bound is still",
            f"{sig(bounds[FLANK]['bound'] / bounds[FLANK]['worst material found'], 2)} and",
            f"{sig(bounds[EDGE]['bound'] / bounds[EDGE]['worst material found'], 2)} times the",
            "worst material found. The damage is small, and a bound that starts from an energy is",
            "loose for small damage (@fig:damage). For a decision this does no harm: what counts",
            "is whether the bound is below the limit.",
        ),
        "### Thermal stress in the wall with a layer {#sec:heated}",
        text(
            "Take the wall of @fig:wall (a) once more, 3 mm thick with a layer of 0.25 mm, kept",
            "straight, under a tension of 100 MPa. Add a temperature difference between the faces.",
            "In a wall without a layer it gives a stress that goes on a straight line from",
            "$sigma_T$ at the face with the layer to $-sigma_T$ at the other. In the wall of a",
            "tube, which can bend neither way, $sigma_T = E alpha thin Delta T \\/ (2 (1 - nu))$",
            f"for a temperature difference $Delta T$. If we take $nu = {POISSON:g}$ and an",
            f"expansion of $alpha = {1e6 * EXPANSION:g} dot 10^(-6)$ per °C, 50 MPa is a",
            f"difference of about {temperature_difference(50.0):.0f} °C. Both metals yield as in",
            "the tube of @sec:boiler. The time is 250 000 hours, in one dwell or in 25 with a",
            "shut-down after each.",
        ),
        tb.figure(
            figures.heated_wall(f),
            caption=(
                "Mean creep damage after 250 000 hours at 550 °C in a wall of 3 mm with a layer of "
                "0.25 mm on one face, kept straight under a mean stress of 100 MPa, against the "
                "elastic thermal stress $sigma_T$ at the face with the layer (tension positive). "
                "Lines: one dwell. Circles: 25 dwells of 10 000 hours. (a) The layer. (b) The last "
                "0.5 mm at the far face. Values below the frame are not shown."
            ),
            label="fig:heated",
        ),
        text(
            "*Tension at the layer.* With the usual creep rates 50 MPa raise the damage of the",
            f"layer from {sig(heat['the layer', 0]['middle run'], 2)} to",
            f"{sig(heat['the layer', 50]['middle run'], 2)}, and 100 MPa to",
            f"{sig(heat['the layer', 100]['middle run'], 2)}. This is a large effect of a stress",
            "that no load needs. But a *load* of 100 MPa more would double the mean stress, and",
            f"the metal would creep {sig(2**EXPONENT, 2)} times as fast. The locked-in stress",
            f"raises the damage {sig(hot, 2)} times, because creep uses it up. While load and",
            "temperatures are steady it is never restored: the energy of the difference between",
            "the stresses of the wall with it and without it cannot grow, as more stress never",
            f"means less creep here (proof of {n.name('faster')}).",
        ),
        text(
            "*Compression at the layer* protects it. The damage moves to the far face, where",
            f"50 MPa raise it from {sig(heat['the far face', 0]['middle run'], 2)} to",
            f"{sig(heat['the far face', -50]['middle run'], 2)}. In a boiler the hot gas is",
            "outside. In steady running the layer is therefore on the side that is pushed, and",
            "the bore is pulled. The sign turns round when the gas cools faster than the metal,",
            "but only for a short time.",
        ),
        text(
            "*The shut-downs do not count here.* With 25 dwells the damage is the same as in one",
            f"dwell of the same total time, to within {sig(100 * apart, 1)} %. A shut-down that",
            "stays elastic takes the stresses away and the next start brings them back as they",
            "were. The stress of the layer is",
            f"{first_start:.0f} MPa at the start of the first dwell and {last_start:.0f} MPa at",
            "that of the last, for 100 MPa of thermal stress. It is not restored. Shut-downs",
            "count when the metal yields in them, as in @tbl:plate and in Part V.",
        ),
        text(
            f"*The bound.* Where the damage is above 0.001, it is {span(heated_excess)} % above",
            "a material that exists, although the layer creeps at any rate within its wide band.",
        ),
        "### Shut-downs of the tube {#sec:shut-downs}",
        text(
            "The same holds for the tube in three dimensions. @tbl:tube-dwells compares one dwell",
            "with five of the same total time, at the pressure of service and at 1.3 times that",
            "pressure. At the pressure of service the metal at the edge of the bores yields at",
            "the first start-up only, and the damage of five dwells is that of one to within",
            f"{100 * abs(five['damage'][EDGE] / once_tube['damage'][EDGE] - 1):.2f} %.",
        ),
        tables.tube_dwells(f),
        text(
            "At 1.3 times the pressure the metal at the bores yields in every cycle, backwards",
            "when the pressure goes and forwards when it returns. Five dwells do",
            f"{sig(harder[PLASTIC][EDGE] / harder_once[PLASTIC][EDGE], 2)} times the plastic",
            "strain of one, but still only",
            f"{sig(harder['damage'][EDGE] / harder_once['damage'][EDGE], 4)} times the creep",
            "damage. A start-up can only bring back the stress that the last dwell has relaxed,",
            "and pressure lets little relax: at the pressure of service the stress there falls",
            f"from {loaded:.0f} to {relaxed:.0f} MPa in the whole life. The plastic strain of the",
            "cycles counts for *fatigue*, which has to be added and is not computed here.",
        ),
        text(
            "What does count is the size of the pressure. With 30 % more, the layer at the flank",
            f"takes {sig(harder_once['damage'][FLANK] / once_tube['damage'][FLANK], 2)} times the",
            "damage and the metal at the bores, which is held at its yield stress, only",
            f"{sig(harder_once['damage'][EDGE] / once_tube['damage'][EDGE], 2)} times.",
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
            f"**Time steps.** With {FINER['while the pressure comes on'][0]} times the steps while",
            f"the pressure comes on, or {FINER['in the dwell'][1]} times the steps of the dwell,",
            f"no damage changes by more than {f.time_step_change} % (coarsest of these meshes).",
        ),
        text(
            "**CalculiX.** The plastic strain of the first loading at the edge of the bores is",
            f"{sig(first_loading['here'], 3)} % by our solver and",
            f"{sig(first_loading['by CalculiX'], 3)} % by CalculiX. Over the whole tube the two",
            f"differ by {sig(100 * first_loading['difference over the solid'], 1)} %. For the same",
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
            "the third of the wall farthest from the layer creeps more, and the rest less.",
            "**Four properties, four effects.** The ductility sets the damage of the layer. The "
            "modulus sets its stress early, the yield stress limits that stress, and the creep "
            "rate decides how long it stays.",
        ),
    ]
