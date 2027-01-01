"""Section 10: influence of a carburised layer on the creep damage of a wall and of a tube."""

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
    upper,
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
    bulk, layer = f.bulk_threshold, f.layer_threshold
    early = {name: f.share_row(0.05, BENDS, 1e3, name) for name in ("modulus only", "all")}
    late = {name: f.share_row(0.05, BENDS, 3e5, name) for name in ("modulus only", "all")}
    hollow, solid, thin = f.bar_groups
    matters = f.shares_that_matter

    def short(tension: float) -> float:
        """The damage of a thin layer as fast as the bulk, over that from the creep strain."""
        row = f.thin_layer(tension, "as fast as the bulk")
        measured = f.thin_layer(tension, "measured rate")
        assert measured["wall"] < measured["from the creep strain"]
        return row["wall"] / row["from the creep strain"]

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
        "## Influence of a carburised layer {#sec:layer}",
        text(
            "A finite element model that resolves a thin layer requires considerable computational",
            "effort. This section establishes the conditions under which the layer has to be",
            "represented. Carburisation changes four properties of the steel (@tbl:properties). A",
            "rule is derived for the area fraction $phi$ of the layer, the effects of the four",
            "properties are separated, and the rule is compared with the solution for a branched",
            "boiler tube.",
        ),
        tables.carburised_properties(),
        "### Area fraction of the layer in steady-state creep {#sec:share}",
        text(
            "The wall of @fig:wall is considered, with a layer whose creep rate is $s$ times lower",
            "than that of the bulk at the same stress, and with the exponent $n$ for both. Let $m",
            "= s^(1\\/n)$. At equal creep rates the stress of the layer is $m$ times that of the",
            "bulk.",
        ),
        n.statement(
            "layer",
            """The wall carries a mean tension, and the layer on one face takes the fraction $phi <
            1$ of its thickness. (a) A wall that is *constrained to remain straight* creeps in
            steady-state creep with tension in layer and bulk at $(1 + phi (m - 1))^(-n)$ times the
            rate of the bulk material alone, for every $n > 0$. (b) In a wall that is *free to
            bend*, so that no moment acts, the stress somewhere in the bulk is at least $1 - (phi
            \\/ (1 - phi))^2$ times the mean stress, whatever layer and bulk are and however they
            creep, as long as the layer is nowhere in compression. (c) Let layer and bulk follow the
            two power laws again, and let the wall that is free to bend remain plane and be in
            steady-state creep at rates that change smoothly with $phi$. To the first order in
            $phi$ the creep rate of its opposite face is higher than that of the bulk material alone
            by the fraction $2 n (m - 1) phi$, and that of the face of the layer is lower by $4 n (m
            - 1) phi$.""",
        ),
        proof(
            "(a) For equal rates the stress of the layer is $m$ times the stress $x$ of the bulk,",
            "and the two are in equilibrium with the mean stress, so $x = 1 \\/ (1 + phi (m -",
            "1))$ of it. The rate is $x^n$. (b) Moments are taken about the line where the layer",
            "ends. The tension acts at the arm $1\\/2 - phi$ of the thickness. The force of the",
            "layer acts on the other side of this line or is zero, so the bulk alone must carry at",
            "least that moment, on arms from 0 to $1 - phi$. If its stress is nowhere above $S$,",
            "the moment is at most $S (1 - phi)^2 \\/ 2$. So $S >= (1 - 2 phi) \\/ (1 - phi)^2 =",
            "1 - (phi \\/ (1 - phi))^2$.",
            end=False,
        ),
        closing(
            "(c) The creep rate is linear in the depth. Equilibrium of force and moment determines",
            "its two coefficients, and their derivative with respect to $phi$ at $phi = 0$ gives",
            "the two numbers (Appendix B).",
        ),
        text(
            "A layer with a lower creep rate than the bulk at equal stress unloads the bulk of a",
            "wall that is constrained to remain straight. According to part (b), a thin layer in",
            "tension provides almost no such relief in a wall that is free to bend, whatever its",
            "properties: a layer with an area fraction of 10 % reduces the highest stress in the",
            f"bulk by at most {upper(100 * (0.1 / 0.9) ** 2)} %. By (c), a thin layer with a",
            "lower creep rate than the bulk at equal stress increases the stress in the third of",
            "the wall farthest from the layer. The remainder of the bulk creeps more slowly than",
            "without a layer, since the creep rate decreases linearly from the opposite face to",
            "the layer.",
        ),
        text(
            "The creep data enter through a single parameter, $n (m - 1)$. For a layer with a",
            "lower creep rate than the bulk it is at least $ln s$, and close to this value for a",
            "large $n$, so that the exponent has little influence. Here it is",
            f"{sig(usual_layer, 2)}. A change of the creep rate of the bulk by 10 % requires an",
            "area fraction of about $0.1 \\/ (n (m - 1))$ if the wall remains straight, or",
            f"{100 * 0.1 / usual_layer:.1f} %. If the wall is free to bend, two thirds of this",
            f"value, {100 * 0.1 / 1.5 / usual_layer:.1f} %, change the mean over the farthest",
            "sixth of the wall by 10 % (Appendix B).",
        ),
        tb.figure(
            figures.by_share(f),
            caption=(
                "Creep damage in a flat wall with a layer of 0.25 mm on one face, normalised by "
                "the damage at the same position of a wall without carburisation, after 30 000 "
                "hours under a mean stress of 200 MPa. The area fraction is the ratio of the layer "
                "depth to the wall thickness, which ranges from "
                f"{LAYER / 0.0025:.0f} mm to {LAYER / 0.4:.1f} mm. (a) Bulk in the sixth of the "
                "wall farthest from the layer. (b) Layer, with its lower ductility. The rules are "
                f"{n.name('layer')} (a) and (c). Arrows: area fractions given in the text."
            ),
            label="fig:share",
        ),
        text(
            "In @fig:share the rule is compared with transient solutions that include all four",
            "property changes. *Bulk.* In the sixth of the wall farthest from the layer the creep",
            "strain is 10 % higher than without a layer from an area fraction of",
            f"{percent(bulk[BENDS])} % if the wall is free to bend. It is 10 % lower from",
            f"{percent(bulk[STRAIGHT])} % if the wall remains straight. *Layer.* At equal creep",
            f"strain the damage of the layer is {sig(BRITTLER, 2)} times that of the bulk, owing",
            "to its lower ductility. This effect does not vanish at any small area fraction. It is",
            "counteracted only by the lower creep rate of the layer. With the measured creep rate",
            "only a thick layer creeps slowly enough: its damage is lower than that of the",
            "uncarburised material above an",
            f"area fraction of {percent(layer[BENDS])} % (free to bend) or",
            f"{percent(layer[STRAIGHT])} % (straight).",
        ),
        text(
            "*Relative effects of modulus and creep rate.* Before creep the effect of a stiffer",
            "layer is given by the same formulas with $n = 1$ and the ratio of the moduli for",
            f"$m$. This ratio, {LAYER_MODULUS / BULK_MODULUS:.2f}, is close to the ratio of the",
            f"stresses in steady-state creep, $m = {LAYER_SLOWER ** (1 / EXPONENT):.2f}$. The",
            "modulus therefore causes the higher stress of the layer at loading, and the lower",
            "creep rate maintains it. The effect of the modulus alone decays: with a layer of 5",
            "% in a wall that is free to bend, the creep strain of the sixth of the wall",
            f"farthest from it is {percent(early['modulus only']['metal'] - 1)} % higher after 1",
            f"000 hours and {sig(100 * (late['modulus only']['metal'] - 1), 1)} % higher after",
            f"{thousands(300_000)} hours. With all property changes it is",
            f"{percent(early['all']['metal'] - 1)} % and {percent(late['all']['metal'] - 1)} %",
            "higher.",
        ),
        "### Creep tests of carburised bars {#sec:bars}",
        text(
            "The rule allows its parameter to be determined from a creep test of a carburised bar.",
            "If the creep rate of the bar is $R$ times lower than that of the bulk material alone,",
            f"and the fraction $phi_0$ of its section is carburised, {n.name('layer')} (a) gives",
        ),
        tb.equation("n (m - 1) = n (R^(1\\/n) - 1) / phi_0 approx (ln R) / phi_0.", label="eq:bar"),
        tb.figure(
            figures.bar_tests(f),
            caption=(
                "Evaluation of tests of carburised bars at 550 °C. (a) Creep rate normalised by "
                "that of the bulk material: a hollow bar (radii 3 and 3.5 mm, layer 0.25 mm, 260 "
                "MPa) [@cakstins2020], and solid bars of 7 mm diameter with layers of 0.138 mm "
                "(200 to 296 MPa) and 0.034 mm (240 MPa) [@eatonmckay2022]. The lines are the rule "
                "for the smallest and the largest value of $n (m - 1)$ from the filled symbols. "
                "(b) Area fraction from which the layer changes the creep rate of the bulk by 10 "
                "%, according to the rule. Symbols as in (a)."
            ),
            label="fig:bars",
        ),
        text(
            "Seven published tests are evaluated in this way in @fig:bars a. The hollow bar gives",
            f"{sig(hollow['amplification of the layer'], 2)}, and the five solid bars with the",
            f"deeper layer {span_of(solid)}. The effect of the layer of the solid bars is",
            f"therefore {min(stronger_layers):.1f} to {max(stronger_layers):.1f} times as large as",
            "assumed in [@cakstins2020]. One possible reason is the definition of the depth, which",
            "is quoted to where the hardness is 1.2 times that of the bulk, although the steel is",
            "hardened to a greater depth. Another is ageing, since the uncarburised bars were not",
            "subjected to the same heat treatment beforehand. The bar with the thinnest layer",
            f"would require the value {thin['amplification of the layer']:.0f} and a stress of",
            f"{float(sig(needed * 240, 2)):.0f} MPa in the layer, which is not credible. It is",
            "excluded from the following evaluation.",
        ),
        text(
            "Two of the solid bars indicate a creep rate of the layer below the lower limit of the",
            "band of @tbl:wall-data. The effect on the damage of the opposite face is small. In",
            "the wall that is free to bend, with the highest creep rate of the bulk, its damage",
            f"after 30 000 hours at 200 MPa is {sig(slow['slowest of the band'], 3)} for the",
            f"lowest creep rate of the layer in the band and {sig(slow['no creep'], 3)} for a",
            "layer that does not creep.",
        ),
        text(
            "According to the rule, a layer changes the creep rate of the bulk by 10 % from an",
            f"area fraction of {100 * min(matters[BENDS]):.1f} to {100 * max(matters[BENDS]):.1f}",
            f"% if the wall is free to bend, and from {100 * min(matters[STRAIGHT]):.1f} to",
            f"{100 * max(matters[STRAIGHT]):.1f} % if it remains straight. For a layer of 0.25 mm",
            "on one face, an area fraction of 1 % corresponds to a wall thickness of 25 mm and",
            f"{100 * max(matters[STRAIGHT]):.1f} % to one of",
            f"{LAYER / max(matters[STRAIGHT]):.0f} mm. The walls of boiler tubes are thinner than",
            "both.",
        ),
        "### Branched boiler tube {#sec:boiler}",
        text(
            "The tube of @fig:tube-branch has a layer of 0.25 mm on its entire outer surface. This",
            f"is {shares['pipe']:.1f} % of the area of the tube and {shares['branch']:.1f} % of",
            "that of the branch. The pressure is that of service, 16.8 MPa inside less 3.9 MPa",
            "outside, for 250 000 hours at 550 °C. The mesh has",
            f"{thousands(plain['elements'])} quadratic elements and",
            f"{thousands(plain['unknown displacements'])} unknown displacements. The bulk yields",
            "at 131 MPa and the layer at 400 MPa, without hardening. The pressure is applied",
            "within 10 hours. *The layer is present before the pressure is applied*, as in a",
            "pre-carburised component. In service it forms under load, as discussed in",
            "@sec:limits.",
        ),
        tb.figure(
            schematic.thin_tube(f.tube_shape, centre, reach),
            caption=(
                "Branched boiler tube with the dimensions of [@cakstins2020], in mm: tube Ø50.8 "
                "with a wall of 5.38, branch Ø38.1 with a wall of 4.06. The layer, in blue, is "
                "on the outer surface, which is exposed to the coolant. It is drawn four times "
                "too thick in (a) and (b). The pressure $p = 12.9$ MPa acts inside, and the end "
                "faces carry the axial force of closed ends. (c) Flank, the location of the "
                f"highest stress in the layer, to scale, and the region of {reach:g} mm over "
                "which the damage is averaged."
            ),
            label="fig:tube-branch",
        ),
        tables.one_at_a_time(f),
        text("The effects of the individual property changes are given in @tbl:one-at-a-time."),
        bullets(
            "**Ductility.** This change causes the largest increase. It multiplies the damage "
            f"of the layer by {sig(ductility, 2)} and has no other influence.",
            "**Modulus.** The higher modulus increases the damage by a factor of "
            f"{sig(f.tube_times('modulus', FLANK), 2)}. The initial stress of the stiffer layer is "
            f"{start['modulus']:.0f} MPa instead of {start['nothing']:.0f} MPa.",
            "**Yield stress.** The higher yield stress alone increases the damage by a factor of "
            f"{sig(f.tube_times('yield stress', FLANK), 2)}, since the layer yields very little. "
            "Its effect is significant in combination with the modulus: with all four changes the "
            f"initial stress of the layer is {start['all four']:.0f} MPa.",
            "**Creep rate.** The lower creep rate has the opposite effect. The creep strain of the "
            "bulk of this tube is so small that the stresses are almost constant over 250 000 "
            "hours. At the same stress the layer creeps more slowly, and its damage decreases to "
            f"{percent(f.tube_times('creep rate', FLANK))} % of that without carburisation.",
            "**All four changes.** Together they increase the damage of the layer to "
            f"{sig(all_four, 2)} times that of a tube without carburisation.",
            "**Bulk.** The damage of the bulk is reduced by the layer, by "
            f"{percent(1 - f.tube_times('all four', BELOW))} % below the flank and by "
            f"{percent(1 - f.tube_times('all four', EDGE))} % at the edge of the bores.",
        ),
        text(
            "At the edge of the bores the *yield stress of the bulk* has a larger influence than",
            "any single property of the layer. The elastic stress there is far above it. A model",
            f"without yielding gives {sig(no_yield, 2)} times the damage. The extension",
            "of @sec:yield is therefore necessary.",
        ),
        tb.figure(
            figures.by_depth(f),
            caption=(
                "Influence of the layer depth, from "
                f"{DEPTHS[0]:g} to {DEPTHS[-1]:g} mm, in the boiler tube of @fig:tube-branch "
                "(outer radius 25.4 mm, wall 5.38 mm, pressure 12.9 MPa, 250 000 hours, reference "
                "creep rates). (a) Mean damage of the layer at the flank and of the bulk at the "
                "edge of the bores. (b) Creep strain normalised by that of the same tube without a "
                f"layer. The grey line is {n.name('layer')} (a)."
            ),
            label="fig:tube-depth",
        ),
        text(
            "The influence of the layer depth is shown in @fig:tube-depth. *The thinnest layer has",
            "the highest damage.* Its strain is imposed by the bulk below, and it is too thin to",
            "relieve the bulk. A deeper layer carries more of the load, and its own stress",
            f"decreases. Up to a depth of about {critical:.2f} mm, or",
            f"{100 * area_share(critical):.1f} % of the area, the damage of this tube is highest",
            "in the layer at the flank. For deeper layers it is highest at the edge of the bores.",
            f"Only from a depth of about {harmless:.1f} mm, or {100 * area_share(harmless):.0f} %",
            "of the area, is the damage of the layer lower than that of uncarburised material at",
            "the same location.",
        ),
        text(
            "The bulk below the flank is relieved at every depth considered. Its creep strain is",
            f"{percent(1 - f.tube_creep(first, BELOW))} % lower with a layer of",
            f"{first['depth']:g} mm, which is {100 * first['area share of the tube']:.1f} % of the",
            "area. This is more than the rule for a straight wall predicts, because the flank is",
            "also subjected to bending, and the layer is on the outer face, where it carries most",
            "of the bending. The edge of the bores is on the inner face, and its creep strain is",
            f"reduced by at most {100 * (1 - f.tube_creep(f.depths[-1], EDGE)):.1f} %.",
        ),
        text(
            "All of these damage values are small. For the reference creep rates, steady pressure",
            "alone does not cause crack initiation in this tube within 250 000 hours, in terms of",
            "the mean damage of the regions considered.",
        ),
        "### Bounds for all creep rates in the band {#sec:tube-bounds}",
        text(
            "The preceding results are for the reference creep rates. In @tbl:tube-bounds the",
            "creep rates vary over the band of @tbl:wall-data: by a factor of 2 above and below",
            "the reference rate for the bulk, and over a range of nearly",
            f"{f.layer_width} for the layer. The damage of the most adverse material found is",
            f"{sig(bounds[FLANK]['worst material found'] / bounds[FLANK]['middle run'], 2)} times",
            "that for the reference creep rates at the flank and",
            f"{sig(bounds[EDGE]['worst material found'] / bounds[EDGE]['middle run'], 2)} times at",
            "the edge of the bores. Both values are far below 1, but a search does not prove that",
            "no other material exceeds them.",
        ),
        tables.tube_bounds(f),
        text(
            "**The bound is below 1 at both locations.** Under the steady pressure, therefore, no",
            "material in the band reaches a mean damage of 1 in either region of this tube model,",
            "even if the creep rate of the layer varies within the factor of nearly",
            f"{f.layer_width} from point to point and in time. This applies to the mean over each",
            "region, not to the most highly damaged point in it, and to the minimum ductility of",
            f"@tbl:wall-data. The bound is {sig(bounds[FLANK]['bound'], 2)} at the flank and",
            f"{sig(bounds[EDGE]['bound'], 2)} at the edge of the bores. The optimisation of the",
            "trial solution is essential here. The first trial solution, constructed from the",
            f"adjoint solution, gives {sig(bounds[FLANK]['bound of the recipe'], 2)} and",
            f"{sig(bounds[EDGE]['bound of the recipe'], 2)}.",
        ),
        text(
            "The bound is",
            f"{sig(bounds[FLANK]['bound'] / bounds[FLANK]['worst material found'], 2)} and",
            f"{sig(bounds[EDGE]['bound'] / bounds[EDGE]['worst material found'], 2)} times the",
            "damage of the most adverse material found. The damage is small, and a bound derived",
            "from an energy is not close for small damage (@fig:damage). This does not affect an",
            "assessment in which the bound is compared with a limit and lies below it.",
        ),
        "### Thermal stress in the carburised wall {#sec:heated}",
        text(
            "The wall of @fig:wall (a) is considered, 3 mm thick with a layer of 0.25 mm,",
            "constrained to remain straight, under a tension of 100 MPa and an additional",
            "temperature difference between the faces. In a wall without a layer this difference",
            "causes a stress that varies linearly from $sigma_T$ at the face with the layer to",
            "$-sigma_T$ at the other. In the wall of a tube, which is restrained against bending",
            "in both directions, $sigma_T = E alpha thin Delta T \\/ (2 (1 - nu))$ for a",
            f"temperature difference $Delta T$. With $nu = {POISSON:g}$ and an expansion",
            f"coefficient of $alpha = {1e6 * EXPANSION:g} dot 10^(-6)$ per °C, 50 MPa corresponds",
            f"to a difference of about {temperature_difference(50.0):.0f} °C. The layer and the",
            "bulk yield as in the tube of @sec:boiler. The time is 250 000 hours, in one dwell or",
            "in 25 dwells with a shut-down after each.",
        ),
        tb.figure(
            figures.heated_wall(f),
            caption=(
                "Mean creep damage after 250 000 hours at 550 °C in a wall of 3 mm with a layer of "
                "0.25 mm on one face, constrained to remain straight under a mean stress "
                "$sigma_N = 100$ MPa, against the elastic thermal stress $sigma_T$ at the face "
                "with the layer (tension positive) divided by $sigma_N$. Lines: one dwell. "
                "Circles: 25 dwells of 10 000 hours. (a) "
                "Layer. (b) Outermost 0.5 mm at the opposite face. Values below the frame are not "
                "shown."
            ),
            label="fig:heated",
        ),
        text(
            "*Tension at the layer.* For the reference creep rates a thermal stress of 50 MPa",
            f"increases the damage of the layer from {sig(heat['the layer', 0]['middle run'], 2)}",
            f"to {sig(heat['the layer', 50]['middle run'], 2)}, and one of 100 MPa to",
            f"{sig(heat['the layer', 100]['middle run'], 2)}. This is a considerable effect. An",
            "additional *load* of 100 MPa, however, would double the mean stress, and the creep",
            f"rate of the bulk would be {sig(2**EXPONENT, 2)} times as high. The self-equilibrated",
            f"stress increases the damage by a factor of only {sig(hot, 2)}, because it is relaxed",
            "by creep. While load and temperatures are steady it is not restored: the energy of",
            "the difference between the stresses of the wall with it and without it cannot",
            "increase, since the creep law is monotone here (proof of",
            f"{n.name('faster')}).",
        ),
        text(
            "*Compression at the layer.* The damage of the layer is reduced, and the largest",
            "damage is at the opposite face, where 50 MPa increase it from",
            f"{sig(heat['the far face', 0]['middle run'], 2)} to",
            f"{sig(heat['the far face', -50]['middle run'], 2)}. In a boiler the coolant is on the",
            "outside. In steady operation the thermal stress is therefore compressive on the side",
            "of the layer and tensile at the bore. Its sign reverses when the coolant cools faster",
            "than the steel, but only for a short time.",
        ),
        text(
            "*Effect of shut-downs.* With 25 dwells the damage is the same as in one dwell of the",
            f"same total time, to within {sig(100 * apart, 1)} %. A shut-down that remains elastic",
            "removes the stresses, and the next start-up restores them to their previous values.",
            f"For a thermal stress of 100 MPa the stress of the layer is {first_start:.0f} MPa at",
            f"the start of the first dwell and {last_start:.0f} MPa at the start of the last. The",
            "initial stress is not restored. Shut-downs influence the damage if the material",
            "yields in them, as in @tbl:plate and in [@cakstins2026e].",
        ),
        text(
            f"*Bound.* Where the damage is above 0.001, the bound is {span(heated_excess)} % above",
            "the most adverse material found, although the band of the layer is wide.",
        ),
        "### Shut-downs of the boiler tube {#sec:shut-downs}",
        text(
            "The three-dimensional tube shows the same behaviour. In @tbl:tube-dwells one dwell is",
            "compared with five dwells of the same total time, at the service pressure and at 1.3",
            "times that pressure. At the service pressure the bulk at the edge of the bores yields",
            "at the first start-up only, and the damage of five dwells equals that of one to",
            f"within {100 * abs(five['damage'][EDGE] / once_tube['damage'][EDGE] - 1):.2f} %.",
        ),
        tables.tube_dwells(f),
        text(
            "At 1.3 times the pressure the bulk at the edge of the bores yields in every cycle, in",
            "the reverse direction when the pressure is removed and in the forward direction when",
            "it is restored. The plastic strain of five dwells is",
            f"{sig(harder[PLASTIC][EDGE] / harder_once[PLASTIC][EDGE], 2)} times that of one, but",
            "the creep damage is only",
            f"{sig(harder['damage'][EDGE] / harder_once['damage'][EDGE], 4)} times as large. A",
            "start-up can only restore the stress that was relaxed in the preceding dwell, and",
            "under pressure the relaxation is small: at the service pressure the stress at this",
            f"location decreases from {loaded:.0f} to {relaxed:.0f} MPa over the entire life. The",
            "plastic strain of the cycles contributes to *fatigue* damage, which has to be added",
            "and is not computed here.",
        ),
        text(
            "The magnitude of the pressure has a large effect. An increase of 30 % increases the",
            "damage of the layer at the flank by a factor of",
            f"{sig(harder_once['damage'][FLANK] / once_tube['damage'][FLANK], 2)}, and that of the",
            "bulk at the edge of the bores, whose stress is limited by yielding, by a factor of",
            f"only {sig(harder_once['damage'][EDGE] / once_tube['damage'][EDGE], 2)}.",
        ),
        "### Verification of the tube analyses",
        text(
            "**Mesh.** For three meshes with",
            ", ".join(thousands(row["elements"]) for row in meshes[:-1]),
            f"and {thousands(meshes[-1]['elements'])} elements the damage of the layer at the",
            f"flank is {triple(meshes, FLANK)}, and that of the bulk at the edge of the bores is",
            f"{triple(meshes, EDGE)}. From the middle mesh, which is used here, to the finest mesh",
            f"the first increases by {100 * finer(meshes, FLANK):.1f} % and the second by",
            f"{100 * finer(meshes, EDGE):.1f} %.",
        ),
        text(
            f"**Time steps.** With {FINER['while the pressure comes on'][0]} times the number of",
            f"steps during pressurisation, or {FINER['in the dwell'][1]} times the number of steps",
            f"in the dwell, no damage changes by more than {f.time_step_change} % (coarsest of",
            "these meshes).",
        ),
        text(
            "**CalculiX.** The plastic strain of the first loading at the edge of the bores is",
            f"{sig(first_loading['here'], 3)} % by the present solver and",
            f"{sig(first_loading['by CalculiX'], 3)} % by CalculiX. Over the whole tube the two",
            f"differ by {sig(100 * first_loading['difference over the solid'], 1)} %. For the same",
            "materials without yielding, with the time integration error eliminated as in",
            f"@sec:calculix, CalculiX gives a damage of {sig(theirs[FLANK], 3)} for the layer at",
            f"the flank and {sig(theirs[EDGE], 3)} for the bulk at the edge of the bores. The",
            f"present solver gives {sig(f.tube_damage('all four, no yield', FLANK), 3)} and",
            f"{sig(f.tube_damage('all four, no yield', EDGE), 3)}.",
        ),
        "### Conditions for including the layer in an assessment {#sec:worry}",
        bullets(
            "**Damage of the layer.** The layer has to be assessed in all cases. Owing to its "
            "lower ductility and with the measured creep rate its damage is higher than that of "
            "uncarburised material at any small area fraction, and lower only for a thick layer.",
            "**Damage of the bulk.** For a flat wall under tension in steady-state creep the layer "
            "has to be included from an area fraction of about 1 %. The rule and the tests of bars "
            f"give {100 * min(matters[BENDS]):.1f} to {100 * max(matters[STRAIGHT]):.1f} % for a "
            "change of 10 %. At the flank of the boiler tube, where bending is applied, a layer of "
            f"{100 * f.depths[0]['area share of the tube']:.1f} % reduces the creep strain of the "
            f"bulk below it by {percent(1 - f.tube_creep(f.depths[0], BELOW))} %.",
            "**Layer omitted from the creep model.** For a flat wall under tension and an area "
            f"fraction below {100 * min(matters[BENDS]):.1f} % the damage of the layer can "
            "be calculated subsequently from the *total* strain of the bulk, with the modulus and "
            "the creep law of the layer. The creep strain of the bulk divided by the ductility of "
            "the layer is not sufficient. The layer is stiffer, so its initial stress is higher. "
            "If it creeps as fast as the bulk, its damage in a straight wall is "
            f"{sig(short(100.0), 2)} times this estimate after 250 000 hours at 100 MPa, when the "
            f"creep strain is small compared with the elastic strain, and {sig(short(160.0), 2)} "
            "times after 100 000 hours at 160 MPa (area fraction 0.25 %, highest creep rate of the "
            "bulk). With the measured creep rate of the layer the estimate is conservative in both "
            "cases.",
            "**Influence of the support.** In a wall that is constrained to remain straight, as in "
            "a closed tube, the bulk is relieved. In a wall that is free to bend, as in a strip or "
            "a flat specimen with one carburised face, the third of the wall farthest from a thin "
            "layer creeps faster, and the remainder more slowly.",
            "**Influence of the four properties.** The ductility determines the damage of the "
            "layer. The modulus determines its initial stress, the yield stress limits this "
            "stress, and the creep rate determines how long it persists.",
        ),
    ]
