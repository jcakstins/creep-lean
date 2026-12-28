"""Section 1: background, literature, objectives and contributions."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, steps, text

import schematic
import tables
from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Introduction {#sec:introduction}",
        "### Background",
        text(
            "The deformation of a component under load at high temperature increases with time by",
            "creep. The creep rate depends strongly on the stress, and it varies between casts of",
            "a steel and between tests. In one study of Type 316H steel the creep rates at nearly",
            "equal stress differed by a factor of 11 [@wang2016]. In the assessment of a component",
            "it is therefore not known which curve within the scatter band describes its material",
            "(@fig:band a). The material need not follow any single curve, since the creep rate",
            "may vary within the band with time, with strain and with position.",
        ),
        tb.figure(
            schematic.scatter_band(),
            caption=(
                "Scatter of creep data and its effect on a structure (schematic). (a) Results of "
                "creep tests at several stresses $sigma$, which define a band of creep rates "
                "$dot(epsilon)^c$ between a lower curve $g$ and an upper curve $h$. The creep rate "
                "of the component "
                "may lie anywhere in the band. (b) Structure under the load $Q(t)$. Each point has "
                "its own stress and its own creep rate, and $P(u)$ is the displacement to be "
                "bounded."
            ),
            label="fig:band",
        ),
        text(
            "The present work considers the largest value that a displacement, a strain or the",
            "creep damage of a structure can attain over all materials within the band. Since the",
            "number of such materials is infinite, this value cannot be established by separate",
            "analyses and requires a proof.",
        ),
        "### Treatment of scatter in current methods {#sec:usual}",
        text(
            "@tbl:methods summarises the methods that are used to account for scatter in creep",
            "data. With the exception of the last, none of them provides information on a material",
            "that does not follow one of the creep laws analysed.",
        ),
        tables.methods(),
        "### Previous work",
        text(
            "The concepts on which the results are based are established for a *single known*",
            "creep law. Martin, Leckie and Ponter bounded the displacement of a creeping body by",
            "means of a small additional load that acts on the displacement of interest",
            "[@martin1966; @leckiemartin1967; @leckieponter1970; @ponter1974]. Edelstein and",
            "Reichel bounded transient creep in bending, torsion and pressure vessels, also with",
            "a damage law [@edelsteinreichel1980; @reicheledelstein1980]. Ladevèze measured the",
            "extent to which a computed solution violates the constitutive law, and derived",
            "bounds on the discretisation error of finite element solutions from it",
            "[@ladeveze2006]. The comparison argument for two solutions is classical in the",
            "theory of differential equations [@walter1998], as is the structure of a",
            "non-negative projection, which determines where the argument applies [@flor1969].",
        ),
        text(
            "In the present work the single law is replaced by a *set* of laws. Lone et al.",
            "introduced such a set for the energy of a load step, without creep and without a",
            "bound on the strains [@lone2026]. A review by Boyle identified three substantial",
            "attempts to propagate creep scatter through a structure, all of them probabilistic",
            "[@boyle2013]. No published source was identified that bounds creep strain or creep",
            "damage over a band of data. Several of the papers cited above were consulted only in",
            "part or as abstracts (@sec:limits). A result is therefore described as *new* only in",
            "the sense that it was not found in the sources consulted.",
        ),
        text(
            "Creep damage in carburised Type 316H steel was analysed in [@cakstins2026;",
            "@cakstins2026b; @cakstins2026c; @cakstins2026d; @cakstins2026e; @cakstins2026f] for",
            "creep laws that were assumed to be known. This assumption is not made here.",
        ),
        "### Objectives and contributions",
        text(
            "The objective of the present work is to establish bounds on the deformation and the",
            "creep damage of a structure that hold for every material within a scatter band. The",
            "contributions are as follows.",
        ),
        steps(
            "*Bounds from two solutions.* The solutions for the slowest and the fastest creep data "
            "bound the creep strain of every material in the band if the structure has a single "
            "displacement, or is a set of such structures, and no curve of the band decreases with "
            f"stress ({n.name('two-runs')}). At a point in compression the fast solution takes the "
            "slowest creep data. With the minimum ductility the fast solution also gives an upper "
            "bound on the damage, if the load and the temperatures are steady, no stress is "
            "negative initially and there is no creep at zero stress "
            f"({n.name('two-runs-damage')}). Among structures "
            "with one stress at each point, no others have the property that two solutions bound "
            f"the creep strain ({n.name('exactly')}). In the others a material with a lower creep "
            f"rate can accumulate more creep strain ({n.name('slower')}).",
            "*Bound on a displacement from one solution.* A single trial solution bounds a "
            "displacement or a mean strain for every material in the band, in any structure "
            f"({n.name('one-run')}), for any mesh and any element with positive integration "
            f"weights ({n.name('any-element')}).",
            "*Bound on creep damage from one solution.* With the minimum ductility a single trial "
            "solution also bounds the mean creep damage of a region for every material in the band "
            f"({n.name('damage')}, {n.name('exhaustion')}). The bound is derived from equilibrium "
            f"for a continuous body ({n.name('body')}, {n.name('weak-damage')}).",
            "*Variable loading, yielding and hardening.* The bounds hold for start-up and "
            "shut-down, thermal stress, a residual stress of which only the energy is limited, and "
            "materials that yield in every cycle and harden in proportion to the plastic strain "
            f"({n.name('yield')}).",
            "*Self-equilibrated stress.* In a body without load the creep work of a residual or "
            "thermal stress does not exceed the energy stored initially, while the temperatures "
            f"are steady ({n.name('locked-in')}). Where creep relaxes most of a thermal or "
            "residual stress, the scatter in creep rate has a much smaller influence than for "
            "pressure.",
            "*Carburised layers.* The effect of a thin carburised layer on the steady-state creep "
            "of the flat wall below it depends on the area fraction of the layer, on a single "
            "parameter of the creep data and on the support, which either keeps the wall straight "
            f"or leaves it free to bend ({n.name('layer')}).",
        ),
        text(
            "The sharpness of the bounds depends on the scatter. For the pipe of @sec:pipe and",
            f"data within a factor of 1.2, the bound is {span(f.pipe_excess[1.2])} % above the",
            "most adverse material found in the band. For a factor of 2 it is",
            f"{span(f.pipe_excess[2.0])} % above. For the carburised wall of @sec:wall, a",
            f"{f.wall_case}, it is {span(f.wall_excess)} % above.",
        ),
        text(
            "The theorems for two solutions are given in @sec:two and those for one solution in",
            "@sec:one. Their derivation from equilibrium follows in @sec:weak, and variable",
            "loading and self-equilibrated stresses are treated in @sec:loads. The theorems are",
            "applied to finite element models in @sec:fe, and the band is compared with",
            "published tests in @sec:tests. The implications for assessments according to the R5",
            "procedure are discussed in @sec:r5, and the influence of a carburised layer is",
            "quantified in @sec:layer.",
        ),
        "### Formal verification",
        text(
            "The theorems are proved in Lean 4, a proof assistant [@demoura2021], with the library",
            "Mathlib [@mathlib2020]. The statement and its proof are written in a formal language,",
            "and every step is checked by a small, fixed program. A result described as *proved*",
            "therefore holds for the model exactly as it is stated. A result described as",
            "*computed* rests on computer algebra or on a numerical solver, which were tested but",
            "not proved. The verification concerns the model and not the material: whether the",
            "material of a component remains within the band can only be established by tests. The",
            "proofs were generated by an AI model, as described in @sec:ai.",
        ),
    ]
