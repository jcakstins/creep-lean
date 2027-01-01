"""Section 9: implications for assessments of Type 316H steel according to the R5 procedure."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, steps, text

import figures
import schematic
import tables
from facts import facts, hours, percent, redistribution_time, span, thousands, upper


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    bends = f.wall(200.0, "is free to bend")
    layer, far = bends["the layer"], bends["the far face"]
    straight = f.wall(200.0, "stays straight")["the layer"]
    best = {where: f.better(where) for where in ("the layer", "the far face")}
    return [
        "## Implications for the R5 assessment of Type 316H steel {#sec:r5}",
        "### Creep damage in the R5 procedure",
        text(
            "R5 is the procedure for structures at high temperature that is used for the British",
            "gas-cooled reactors. The procedure itself was not available for this work, which",
            "relies on public descriptions [@ainsworth2006; @hughes2019]. In each cycle the stress",
            "$sigma_0$ at the start of the dwell is determined first. During the dwell it relaxes",
            "according to",
        ),
        tb.equation(
            "dot(sigma) = - E / Z thin dot(epsilon)_c (sigma, t),",
            label="eq:relaxation",
        ),
        text(
            "where the elastic follow-up factor $Z >= 1$ represents the remainder of the",
            "structure: with $Z = 1$ the point is held at a fixed strain, and with a large $Z$ its",
            "stress remains nearly constant. The creep damage of the dwell is @eq:omega, evaluated",
            "along this path, and it is summed over the cycles together with the fatigue damage.",
            "@sec:loads bounds the damage without the factor $Z$.",
        ),
        text(
            "Three material and structural inputs are required: the creep law, the ductility and",
            "the factor $Z$. For the ductility the lower bound is the conservative choice. For the",
            "creep law no choice is conservative in general. @tbl:r5 relates the steps of an",
            "assessment to the results of this paper.",
        ),
        tables.r5(n),
        "### Carburised Type 316H steel with uncertain creep rates",
        text(
            "Carburised layers on Type 316H steel were investigated in [@cakstins2020] and in",
            "[@cakstins2026; @cakstins2026b; @cakstins2026c; @cakstins2026d; @cakstins2026e;",
            "@cakstins2026f]. In the reactor coolant carbon diffuses into the surface. The",
            "resulting layer is harder, creeps more slowly at equal stress and has a lower creep",
            "ductility. In all of these studies the creep laws of the layer and the bulk were",
            "assumed to be known. @tbl:open lists the questions that remained open and the",
            "corresponding results of the present work.",
        ),
        tables.open_questions(n),
        "### Wall with a layer of uncertain creep rate {#sec:wall}",
        text(
            "The creep rate of the layer is the least certain parameter in [@cakstins2020]. It was",
            "taken as 22 times lower than that of the bulk at equal stress, on the basis of *one*",
            "creep test, and it is noted there that every current estimate depends on this value.",
            "In the present analysis the creep rate is therefore left open within a band, and the",
            "mean creep damage of the layer and of the bulk at the opposite face is bounded.",
        ),
        tb.figure(
            schematic.wall(3.0, 0.25),
            caption=(
                "Carburised wall of 3 mm thickness with a layer of 0.25 mm on one face, under a "
                "tension $sigma_N$ along the wall. No pressure acts on its faces, so that this is "
                "the only applied stress. (a) Wall that remains straight, as the wall of a long "
                "tube under an axial load does. (b) Wall that is free to bend. (c) Band of creep "
                "rates through the thickness, normalised by the reference rate of the bulk. The "
                "symbol marks the only measured value for the layer."
            ),
            label="fig:wall",
            place="top",
        ),
        tables.wall_data(),
        text(
            "The model is defined in @fig:wall and @tbl:wall-data. The creep rate of the bulk is",
            "assumed to scatter by a factor of 2 above and below its middle; the scatter of the",
            "tests in [@wang2016] is larger. The creep rate of the layer may have any value from",
            f"that of the fastest bulk material down to {f.slowest_layer} of the reference rate of",
            f"the bulk, a range of nearly {f.layer_width}. It may vary with depth and time. A",
            "layer that grows and hardens in service, as considered in [@cakstins2026c], is",
            "therefore one of the materials in the band, apart from its modulus. The wall is",
            "divided into 24 slices.",
        ),
        text(
            "*Wall that remains straight.* This wall has a single displacement, its tension is",
            "constant, and no part of it is initially in compression. By",
            f"{n.name('two-runs-damage')} the upper-bound creep rates therefore give the largest",
            "damage, and no search is required. The damage of the layer is",
            f"{sig(straight['all fast'], 3)} after {thousands(30_000)} hours at 200 MPa.",
        ),
        text(
            "*Wall that is free to bend.* This wall has two displacements, and the fast solution",
            "is non-conservative. A strip or a specimen with a layer on one face is close to this",
            "case. The damage is given in",
            "@fig:damage and @tbl:wall. For the layer the most adverse material found gives a",
            f"damage of {sig(layer['worst material found'], 3)}, compared with",
            f"{sig(layer['all fast'], 3)} for the upper-bound creep rates throughout. For the bulk",
            f"at the opposite face the values are {sig(far['worst material found'], 3)} and",
            f"{sig(far['all fast'], 3)}. A homogeneous assessment, which neglects the influence of",
            "the layer on the creep of the wall and accounts for it only by the lower ductility,",
            "gives with the upper-bound creep law of the bulk",
            f"{sig(layer['no layer, fast metal'], 3)} and {sig(far['no layer, fast metal'], 3)}.",
            f"For the loads and times of @tbl:wall it is {span(f.wall_missed)} % below the most",
            "adverse material found.",
        ),
        tb.figure(
            figures.damage(paper.results),
            caption=(
                "Creep damage against time in the wall of @fig:wall (b), 3 mm thick with a layer "
                "of 0.25 mm, free to bend under $sigma_N = 200$ MPa. The time $t$ is divided by "
                "the redistribution time of @eq:redistribution for the reference creep law of "
                f'the bulk at $sigma_N$, $t_"red" =$ {hours(redistribution_time(200.0))} hours. '
                "The curves end at 50 000 hours. The bound is proved for every "
                "material in the band. The most adverse material found lies in the band, so that "
                "the largest damage lies between the two lines. (a) Mean over the layer. (b) Mean "
                "over the outermost 0.5 mm of the bulk at the opposite face. The scales differ."
            ),
            label="fig:damage",
        ),
        tables.wall(f),
        text(
            "The mechanism is that of @sec:fibres. *Opposite face.* The most adverse material has",
            "a low creep rate in the layer and a high creep rate in the bulk. The layer restrains",
            "the wall on its side, the wall bends, and the strain at the opposite face increases.",
            "This does not require an unusual distribution of the creep rate: with the lowest",
            "creep rate throughout the layer and the highest throughout the bulk the damage is",
            f"{sig(far['slow layer, fast metal'], 3)}. With the measured creep rate of the layer",
            "and the highest creep rate of the bulk the damage at the opposite face is",
            f"{sig(far['measured layer, fast metal'], 3)}, which is {f.far_missed} % above that of",
            "a wall without a layer. At the opposite face of the wall that is free to bend, the",
            "homogeneous assessment is therefore non-conservative.",
        ),
        text(
            "*Layer.* The most adverse material has a high creep rate in the layer and in most of",
            "the wall, and a low creep rate near the opposite face. This requires a bulk material",
            "whose creep rate differs between the two sides of the wall. If the layer has one",
            "creep rate throughout and the bulk another, the largest value found is",
            f"{sig(layer['worst with one layer rate and one metal rate'], 3)}, the value for the",
            "upper-bound creep rates. The band contains no information on the uniformity of the",
            "bulk, so that the bound includes more materials than such a wall requires.",
        ),
        text(
            "For the wall that is free to bend, the bound is at most",
            f"{upper(100 * max(f.wall_excess))} % above the most adverse material found at the",
            "times of @tbl:wall. It is less close at short times, when the damage is small:",
            f"{percent(f.early_excess)} % after 1 000 hours at the opposite face.",
        ),
        "### Value of further creep tests {#sec:next-test}",
        text(
            "Since the bound is a function of the band, the effect of a narrower band can be",
            "evaluated in advance (@tbl:better). If new tests determined the creep rate of the",
            "layer to within a factor of 2 about the measured value, the bound on the damage of",
            f"the layer would decrease from {sig(best['the layer'][0], 2)} to",
            f"{sig(best['the layer'][1], 2)}. The bound for the opposite face would remain",
            f"almost unchanged, at {sig(best['the far face'][0], 2)} and",
            f"{sig(best['the far face'][1], 2)}, since it depends on the bulk. Tests of the bulk",
            "material of the component considered that reduced its scatter to a factor of 1.2",
            f"would decrease it to {sig(best['the far face'][2], 2)}. The bound can therefore be",
            "used to rank tests before they are carried out.",
        ),
        tables.better(paper.results),
        "### Corners, branches and welds",
        text(
            "In R5 the damage is assessed at the most highly damaged point of a component, which",
            f"is often a corner such as that of @fig:branch. {n.name('exhaustion')} gives a bound",
            "on the mean damage of a region there: the bound on the accumulated creep strain in",
            "@tbl:pipe divided by the minimum ductility of the steel at that corner. A weld is a",
            "structure of several materials, each with its own band, and is covered without",
            "modification. The bound applies to a small region and not to a point. The region has",
            "to be selected, for example according to the grain size or the size of a detectable",
            "crack.",
        ),
        "### Assessment procedure",
        steps(
            "The creep data are collected and the band is defined by its two curves and the range "
            "of stress and temperature of the tests. It is not extrapolated to stresses without "
            "tests (@sec:tubes).",
            "The finite element model is solved for the middle of the band. This is the trial "
            "solution for the damage. (For a displacement it also carries the small additional "
            "load $k P$.) If the material yields, the trial solution must flow at the *lowest* "
            "possible yield stress and harden as the material does.",
            "A number $k > 0$ is chosen. The gap with the damage term for the minimum ductility "
            "is evaluated at each integration point and time from the stresses and creep rates "
            "of the trial solution, and summed. If the material yields, $zeta$ of "
            "@eq:plastic-cost is added for the plastic flow of the trial solution. The energy "
            f"of the difference between the two initial states is added ({n.name('yield')}), "
            "and the sum is divided by $k$. The result is a bound on the damage of the region "
            "considered.",
            "If the bound is below the limit, so is the mean damage of that region in the model, "
            "for every material in the band. If not, the trial solution is improved by one adjoint "
            "solution (@sec:recipe).",
            "If the bound is still above the limit, the most adverse material is sought. If a "
            "material in the band exceeds the limit, no better bound can be sufficient, and the "
            "band has to be narrowed by tests. If none is found, the trial solution is improved "
            "further.",
        ),
        text(
            "Steps 1 to 3 do not require a new finite element program. They were carried out here",
            "with CalculiX, for a material that does not yield. A solution whose stress exceeds",
            "the lowest yield surface, because the material model does not yield, yields too late",
            "or hardens too much, is not a valid trial solution for a material that yields. The",
            "gap alone can then give a value that is too low.",
        ),
        "### Aspects of R5 not covered",
        bullets(
            "**Multiaxial ductility.** The ductility of the bulk decreases under triaxial tension. "
            "The hydrostatic stress of the actual material is not limited by the band, so the "
            "minimum ductility over the possible stress states must be used. It was shown in "
            "[@cakstins2026d] that at a free surface these states are determined by the boundary "
            "conditions, and there the effect of this restriction is small.",
            f"**Fatigue.** {n.name('yield')} covers plastic strain in every cycle, for a material "
            "that hardens in proportion to it, and the creep damage of every dwell. The fatigue "
            "damage of the cycles must be added separately.",
            "**Crack growth.** A damage of one is taken as crack initiation. Crack growth is "
            "treated in [@cakstins2026f].",
            "**Lower limit of the band of the layer.** This limit is an assumption. Its influence "
            "is small: the most adverse material for the layer has a high creep rate in the layer, "
            "and at the opposite face the bound is almost unchanged when the band is narrowed "
            "(first two rows of @tbl:better).",
        ),
        "### Implications for creep modelling",
        text(
            "*Creep laws and bands.* Much research on creep is concerned with the law that best",
            "represents the test data. Different laws often represent the same tests about",
            "equally well and give different results for a component. A band avoids the",
            "selection of a law. It retains the information contained in the tests and leaves",
            "open what they do not determine. A new law is then useful if it narrows the band.",
        ),
        text(
            "*Source of the trial solution.* The trial solution requires a history of creep strain",
            "without a change of volume and, for a material that yields, a plastic strain that",
            "keeps its stress within the lowest yield surface. Its stresses follow from an elastic",
            "solution. It may therefore be obtained by a simplified method, a reduced model or a",
            "neural network such as those of [@cakstins2020]. If the trial solution is poor, the",
            "gap is large and the bound is less close, but it remains valid. The proof does not",
            "depend on the origin of the trial solution.",
        ),
        text(
            "*Quantification of the uncertainty.* The largest value over the band lies between the",
            "most adverse material found and the bound. The difference from the reference solution",
            "indicates how much of the uncertainty of a predicted life is due to the creep data.",
        ),
    ]
