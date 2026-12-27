"""Section 1: the question, the usual methods, what is claimed and what is known."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, steps, text

import schematic
import tables
from facts import facts, percent, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Introduction {#sec:introduction}",
        "### The question",
        text(
            "A metal under load at high temperature goes on straining. This is creep. Its rate",
            "depends strongly on the stress, and it differs from batch to batch and from test to",
            "test. One study of Type 316H steel found creep rates that differ by a factor of 11 at",
            "nearly the same stress [@wang2016]. An engineer who must say how far a component",
            "strains in service does not know which curve in that band the metal of the component",
            "follows (@fig:band a). It may follow none: the rate can move inside the band with",
            "time, with strain and from one place to the next.",
        ),
        tb.figure(
            schematic.scatter_band(),
            caption=(
                "The question. (a) Creep tests at several stresses $sigma$ give a band of creep "
                "rates between a slow curve $g$ and a fast curve $h$ (sketch). The material of the "
                "component is anywhere in it. (b) Every point of the structure has its own stress "
                "and its own creep rate. How large can the displacement $P(u)$ become?"
            ),
            label="fig:band",
        ),
        text(
            "The question of this paper is: **over all materials in the band, how large can a",
            "displacement, a strain or the creep damage of a structure become?** The answer has to",
            "be a proof, because the materials cannot all be tried.",
        ),
        "### The usual methods and what they leave open {#sec:usual}",
        text(
            "@tbl:methods lists how scatter is dealt with today. Except for the last, none of",
            "these methods says anything about a material that does not follow one of the laws",
            "that were run.",
        ),
        tables.methods(),
        "### What is claimed",
        steps(
            f"*Two runs, slow and fast, bound the creep strain of every material* if the structure "
            "has one displacement, or is a set of such structures, and no curve of the band falls "
            f"with stress ({n.name('two-runs')}). Where a point is pushed, the fast run is the one "
            "with the slow metal there. With the lowest ductility the two runs bound the damage as "
            "well, if the load and the temperatures are steady, no stress is negative at the start "
            "and there is no creep "
            f"without stress ({n.name('two-runs-damage')}). *Among structures with one stress at "
            f"each point no other has this property* ({n.name('exactly')}). There a slower "
            f"material can creep more ({n.name('slower')}).",
            f"*One run bounds every material in any structure* ({n.name('one-run')}), any mesh and "
            f"any element with positive integration weights ({n.name('any-element')}). The "
            "quantity is a displacement or a mean strain.",
            f"*One run bounds the creep damage of every material*, too, as a mean over a region "
            f"({n.name('damage')}, {n.name('exhaustion')}). This is derived from equilibrium for a "
            f"body without a mesh ({n.name('body')}, {n.name('weak-damage')}).",
            "*The bound holds under real loads*: start-ups and shut-downs, thermal stress, a "
            "residual stress of which only the energy is limited, and metal that yields in every "
            "cycle and hardens in proportion to its plastic strain "
            f"({n.name('yield')}).",
            "*A locked-in stress in a body that carries no load can only spend what it stores*, "
            f"while the temperatures are steady ({n.name('locked-in')}). In the cases computed the "
            "scatter in creep matters much less for thermal and residual stress than for pressure.",
            "*How much a thin carburised layer changes the steady creep of a flat wall below it* "
            "follows from its share of the area, one number of the creep data and the support: "
            f"held straight or free to bend ({n.name('layer')}).",
        ),
        text(
            "How close the bounds are depends on the scatter. For the pipe of @sec:pipe and data",
            f"within a factor of 1.2, the bound is {span(f.pipe_excess[1.2])} % above a material",
            f"that exists. For a factor of 2 it is {span(f.pipe_excess[2.0])} % above. In the",
            "carburised wall of @sec:wall, free to bend, it is at most",
            f"{percent(max(f.wall_excess))} % above.",
        ),
        "### What is known already",
        text(
            "Each idea behind these results is known for *one known* creep law. Martin, Leckie and",
            "Ponter bounded the displacement of a creeping body with a small extra load that",
            "brings it out [@martin1966; @leckiemartin1967; @leckieponter1970; @ponter1974].",
            "Edelstein and Reichel bounded transient creep in bending, torsion and pressure",
            "vessels, also with a damage law [@edelsteinreichel1980; @reicheledelstein1980].",
            "Ladevèze measures by how much a computed history misses the material law, and bounds",
            "the numerical error of finite elements with it [@ladeveze2006]. The comparison",
            "argument behind the two runs is classical in the theory of differential equations",
            "[@walter1998], and so is the form of a non-negative projection, which decides where",
            "it applies [@flor1969].",
        ),
        text(
            "What we add is a *set* of laws in place of one. Lone and co-authors do this for the",
            "energy of a load step, without creep and without a bound on strains [@lone2026]. A",
            "review by Boyle found three serious attempts to follow creep scatter through a",
            "structure, all by probability [@boyle2013]. We found no source that bounds creep",
            "strain or damage over a band of data. Several of the papers above were read in part",
            "or only as abstracts (@sec:limits), so *new* means here *not found in the sources",
            "read*.",
        ),
        "### Place in the series",
        text(
            "Parts I to VI studied creep damage in carburised Type 316H steel with creep laws that",
            "were taken as known [@cakstins2026; @cakstins2026b; @cakstins2026c; @cakstins2026d;",
            "@cakstins2026e; @cakstins2026f]. The present part takes that assumption away.",
            "@sec:two gives the theorems for two runs, @sec:one those for one run, and @sec:weak",
            "their derivation from equilibrium. @sec:loads takes up loads that come and go.",
            "@sec:fe checks the theorems on finite element models, and",
            "@sec:tests compares the band with published tests. @sec:r5 returns to the R5",
            "procedure, and @sec:layer asks when a carburised layer matters.",
        ),
    ]
