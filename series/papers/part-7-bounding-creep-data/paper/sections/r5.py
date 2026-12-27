"""Section 9: what the theorems add to the R5 procedure and to the earlier parts of the series."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, steps, text

import figures
import schematic
import tables
from facts import facts, percent, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    bends = f.wall(200.0, "is free to bend")
    layer, far = bends["the layer"], bends["the far face"]
    straight = f.wall(200.0, "stays straight")["the layer"]
    best = {where: f.better(where) for where in ("the layer", "the far face")}
    return [
        "## Creep damage in Type 316H steel under R5 {#sec:r5}",
        "### How the procedure counts damage",
        text(
            "R5 is the procedure for structures at high temperature that is used for the British",
            "gas cooled reactors. We had no access to it and rely on public descriptions",
            "[@ainsworth2006; @hughes2019]. In each cycle the stress $sigma_0$ at the start of the",
            "dwell is found first. During the dwell it relaxes as",
        ),
        tb.equation(
            "dot(sigma) = - E / Z thin dot(epsilon)_c (sigma, t),",
            label="eq:relaxation",
        ),
        text(
            "where the elastic follow-up factor $Z >= 1$ stands for the rest of the structure:",
            "with $Z = 1$ the point is held at a fixed strain, and with a large $Z$ its stress",
            "hardly falls. The creep damage of the dwell is @eq:omega, taken along this path, and",
            "it is added over the cycles together with the fatigue damage. @sec:loads bounds this",
            "path without the factor $Z$.",
        ),
        text(
            "Three data go in: the creep law, the ductility and the factor $Z$. The ductility has",
            "a clear safe side, its lower bound. The creep law has not. @tbl:r5 sets the steps of",
            "an assessment beside the results of this paper.",
        ),
        tables.r5(n),
        "### What the earlier work left open",
        text(
            "The author's thesis [@cakstins2020] and Parts I to VI treat a carburised layer on",
            "Type 316H steel. In the gas of the reactor carbon enters the surface. The layer",
            "becomes hard, creeps more slowly and breaks at a smaller strain. All of this work",
            "took the creep laws of layer and metal as known. @tbl:open lists the questions that",
            "this left and what can be said now.",
        ),
        tables.open_questions(n),
        "### A wall whose layer is known from one test {#sec:wall}",
        text(
            "The creep rate of the layer is the least certain number in the thesis. It was taken",
            "as 22 times slower than that of the metal below, from *one* creep test, and the",
            "thesis notes that every current estimate rests on it. We therefore leave it open and",
            "ask how much creep damage the layer and the metal can take.",
        ),
        tb.figure(
            schematic.wall(3.0, 0.25),
            caption=(
                "The carburised wall: 3 mm of steel with a layer of 0.25 mm on one face, under a "
                "tension $sigma_N$ along the wall. No pressure acts on its faces, so this is its "
                "only stress. (a) It stays straight, as the wall of a long tube does under "
                "an axial load. (b) It can bend. (c) The band of creep rates through the depth, "
                "over the rate of the metal. The mark is the only measured value for the layer."
            ),
            label="fig:wall",
        ),
        tables.wall_data(),
        text(
            "@fig:wall and @tbl:wall-data give the model. The metal scatters by a factor of 2",
            "either way. This is our assumption; the tests of [@wang2016] scatter more. The layer",
            f"may creep at any rate from that of the fastest metal down to {f.slowest_layer} of",
            f"the middle rate of the metal, a range of nearly {f.layer_width}. The rate may change",
            "with depth and time. So a layer that grows and hardens in service, as in Part III, is",
            "one of the materials in the band. The wall is divided into 24 slices.",
        ),
        text(
            "*The wall that stays straight* has one displacement, its tension does not change, and",
            f"no part of it starts in compression. So by {n.name('two-runs-damage')} the case with",
            "everything fast is the worst case for the damage, without any search. The",
            f"layer reaches a damage of {sig(straight['all fast'], 3)} after 30 000 hours at 200",
            "MPa.",
        ),
        text(
            "*The wall that can bend* has two displacements, and the fast run is not safe. A strip",
            "or a test piece with a layer on one face is close to this case, and a real wall lies",
            "between the two. @fig:damage and @tbl:wall show the damage. For the layer a material",
            f"exists with a damage of {sig(layer['worst material found'], 3)}, where the run with",
            f"everything fast gives {sig(layer['all fast'], 3)}. For the metal at the far face it",
            f"is {sig(far['worst material found'], 3)} against {sig(far['all fast'], 3)}. An",
            "assessment that ignores the layer in the creep of the wall and only lowers the",
            "ductility, with the fast law of the metal, gives",
            f"{sig(layer['no layer, fast metal'], 3)} and {sig(far['no layer, fast metal'], 3)}.",
            f"It is {span(f.wall_missed)} % below the worst material over the loads of @tbl:wall.",
        ),
        tb.figure(
            figures.damage(paper.results),
            caption=(
                "Creep damage against time in the wall of @fig:wall (b), 3 mm thick with a layer "
                "of 0.25 mm, free to bend under $sigma_N = 200$ MPa. The bound holds for every "
                "material in the band, by proof. The worst material found exists in the band, so "
                "the largest damage lies between the two lines. (a) Mean over the layer. (b) Mean "
                "over the last 0.5 mm of the metal at the far face. The scales differ."
            ),
            label="fig:damage",
        ),
        tables.wall(f),
        text(
            "The reason is that of @sec:fibres. *For the far face* the worst material is a slow",
            "layer on fast metal. The layer holds the wall back on its side, the wall bends, and",
            "the far face is stretched. No odd distribution is needed for this: a layer that is",
            "slow throughout, on metal that is fast throughout, gives",
            f"{sig(far['slow layer, fast metal'], 3)}. Even the measured rate of the layer does",
            "it. With that rate and fast metal below, the damage at the far face is",
            f"{sig(far['measured layer, fast metal'], 3)}, which is {f.far_missed} % above that of",
            "a wall without a layer. So the usual estimate is not on the safe side for the metal",
            "of a wall that can bend.",
        ),
        text(
            "*For the layer* the worst material is fast in the layer and through most of the wall,",
            "and slow near the far face. This needs metal that differs from one side of the wall",
            "to the other. If the layer has one rate throughout and the metal another, the most we",
            f"find is {sig(layer['worst with one layer rate and one metal rate'], 3)}, the value",
            "with everything fast. The band does not know that the metal is the same throughout,",
            "and so the bound covers more than such a wall needs.",
        ),
        text(
            f"The bound is at most {percent(max(f.wall_excess))} % above a material that exists at",
            "the times of @tbl:wall, for the wall that bends. It is looser at short times, when",
            f"the damage is small: {percent(f.early_excess)} % after 1 000 hours at the far face.",
        ),
        "### Which test to make next {#sec:next-test}",
        text(
            "Since the bound is a function of the band, it says what a better band is worth",
            "(@tbl:better). Suppose that new tests fix the creep rate of the layer to a factor of",
            "2 about the measured value. The bound on the damage of the layer falls from",
            f"{sig(best['the layer'][0], 2)} to {sig(best['the layer'][1], 2)}. The bound for the",
            f"far face stays, {sig(best['the far face'][0], 2)} and",
            f"{sig(best['the far face'][1], 2)}, as it depends on the metal. Tests of the metal of",
            "this one component, which bring its scatter to 1.2, lower it to",
            f"{sig(best['the far face'][2], 2)}. This is a use of the bound that a run with chosen",
            "data does not offer: it ranks tests before they are made.",
        ),
        tables.better(paper.results),
        "### Corners, branches and welds",
        text(
            "R5 asks for the damage at the worst point of a component, often a corner such as that",
            f"of @fig:branch. {n.name('exhaustion')} gives a bound on the mean damage there: the",
            "bound on the accumulated creep strain in @tbl:pipe, divided by the lowest ductility",
            "of the steel at that corner. A weld is a structure with several metals, each with its",
            "own band, and needs nothing new. The bound is for a small region and not for a point,",
            "and the region has to be chosen, for example as the size of a grain or of a crack",
            "that can be found.",
        ),
        "### How an assessment could use it",
        steps(
            "Collect the creep data and state the band: its two curves, and where they were "
            "measured. Do not stretch it to stresses without tests (@sec:tubes).",
            "Run the usual finite element model with the middle of the band. This run is the trial "
            "for the damage. (For a displacement it carries the small extra load $k P$ as well.) "
            "If the metal yields, the run must flow at the *lowest* yield stress that is possible "
            "and harden as the metal does.",
            "Choose a number $k > 0$. Compute the gap with harm of the trial at each integration "
            "point and time from its stresses and creep rates, and add up. If the metal yields, "
            "add $zeta$ of @eq:plastic-cost for the plastic flow of the trial. Add the energy "
            f"between the two starts ({n.name('yield')}), and divide by $k$. This gives a bound on "
            "the damage of the region of interest.",
            "If the bound is below the limit, so is the mean damage of that region in the model, "
            "for every material in the band. If not, improve the trial with one backward run "
            "(@sec:recipe).",
            "If the bound is still too high, look for the worst material. If a material that "
            "exists exceeds the limit, no better bound can help, and the band has to be narrowed "
            "by tests. If none does, improve the trial further.",
        ),
        text(
            "Steps 1 to 3 need no new finite element program. This has been done here with",
            "CalculiX, for metal that does not yield. A run whose stress passes the lowest yield",
            "surface, because it does not yield, yields too late or hardens too much, is not a",
            "trial for metal that yields. The gap alone can then give a number that is too low.",
        ),
        "### What it does not settle in R5",
        bullets(
            "**Ductility under several stresses.** The ductility of the metal falls when it is "
            "pulled in all directions at once. The hydrostatic stress of the true material is not "
            "limited by the band, so the lowest ductility over the possible stress states must be "
            "used. Part IV shows that at a free surface these states are fixed by the boundary, "
            "and there this costs little.",
            f"**Fatigue.** {n.name('yield')} covers plastic strain in every cycle, for metal that "
            "hardens in proportion to it, and the creep damage of every dwell. The fatigue damage "
            "of the cycles must be added as before.",
            "**Cracks.** Damage of one is taken as the start of a crack. The growth of the crack "
            "is the subject of Part VI.",
            "**The band of the layer.** Its lower edge is an assumption. It matters little: the "
            "worst material for the layer has a fast layer, and at the far face the bound hardly "
            "changes when the band is narrowed (first two rows of @tbl:better).",
        ),
        "### What it adds to creep modelling in general",
        text(
            "*From a law to a band.* Much work on creep looks for the law that fits best.",
            "Different laws fit the same tests about equally well, and give different answers in a",
            "component. A band avoids the choice. It keeps what the tests show and leaves open",
            "what they do not. A new law is then useful when it narrows the band.",
        ),
        text(
            "*Any model may propose the trial.* The trial needs a history of creep strain without",
            "a change of volume, and in metal that yields a plastic strain that keeps its stress",
            "within the lowest yield surface. Its stresses follow from an elastic solution. So it",
            "may come from a simplified method, a reduced model or a trained network like",
            "those of the thesis. If the proposal is poor, the gap is large and the bound is",
            "loose, but it is still a bound. The proof does not depend on how the trial was found.",
        ),
        text(
            "*The scatter becomes a result.* The bound and the worst material found enclose the",
            "largest value between them. The difference to the middle run shows how much of the",
            "uncertainty of a life comes from the creep data.",
        ),
    ]
