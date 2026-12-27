"""Section 1: the question, what is claimed and what is known."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, steps, text

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Introduction {#sec:introduction}",
        "### The question",
        text(
            "The boilers of the advanced gas-cooled reactors have tubes of Type 316H steel at",
            "about 550 °C. The gas around them is mostly carbon dioxide. The steel takes up carbon",
            "from it, and a hard layer of about 0.25 mm forms on the outside [@cakstins2020;",
            "@eatonmckay2021]. The layer is stiffer and stronger than the metal below, creeps more",
            "slowly and breaks at a smaller strain.",
        ),
        text(
            "The creep tests of this layer that we found were made on bars that were carburised",
            "*first* and loaded *afterwards*. The layer cracked at small strains [@nasser2016;",
            "@eatonmckay2022], and the bars broke sooner than plain ones [@nasser2016]. In service",
            "the order is the other way round. The tube is loaded on its first day, and the layer",
            "forms over the next years (@fig:problem). The question of this paper is:",
            "**how much creep damage does a layer take that forms while the part is under load?**",
        ),
        tb.figure(
            schematic.problem(),
            caption=(
                "The question. (a) A strip of a wall carries the mean stress $P$ while a gas acts "
                "on one face. (b) After the time $t$ a layer of the depth $d(t)$ has formed. (c) "
                "The modulus, the yield stress and the creep resistance through the depth, at "
                "three times (sketch). The change moves inwards while the metal creeps."
            ),
            label="fig:problem",
        ),
        "### What is claimed",
        steps(
            "*New stiffness must be put in as a rate.* If a program multiplies the modulus of the "
            "instant by the whole elastic strain, the stress jumps when the modulus grows, and the "
            f"metal can give out energy that no load has put in ({n.name('loop')}).",
            "*Growth of the stiffness costs nothing.* It adds nothing to the energy of the "
            f"difference between two runs in which the stiffness grows alike ({n.name('growth')}). "
            "So take two histories of one part under the same loads, and a creep law in which more "
            "stress never means less creep. From the time when both have the same properties and "
            "the same thermal strains and swelling, the energy of the difference of their stresses "
            f"never grows ({n.name('forget')}).",
            "*One run bounds the damage of every metal in a band, while the metal changes* "
            f"({n.name('damage')}). The modulus and the hardening may grow, and the yield stress, "
            "the creep rate and the ductility may change in any way, at any place and time.",
            "*One steady state bounds the damage for every course of the change* "
            f"({n.name('every-course')}), if the load, the thermal strains and the swelling are "
            "steady. Nobody needs to know how fast the layer forms. A layer that still swells "
            "while it forms is not covered by this one.",
            "*In a straight section in steady tension, a layer that forms under load, and changes "
            f"all at once over its depth, never leads* ({n.name('lag')}). It creeps no more than "
            "the plain metal would, if it creeps no faster than the metal does at the same stress, "
            "and if the creep rate of the metal depends on its stress alone and does not fall with "
            f"it. So the usual assessment is safe for it ({n.name('usual')}).",
        ),
        "### What is known already",
        text(
            "That new stiffness needs an elastic law in rates is known for other materials.",
            "Bažant showed for concrete, which hardens under load, that the dissipated energy is",
            "positive only if the elastic law is written in the *rates* of stress and strain while",
            "a material solidifies, and in stress and strain themselves while it melts",
            "[@bazant1979; @bazantprasannan1989]. Models for resins that cure under load use the",
            "same form [@hossain2009]. We found no source that uses it for a carburised layer.",
            f"{n.name('loop')} is the simplest case of this argument, and we claim nothing new in",
            "it.",
        ),
        text(
            "Bounds on creep strain by energy go back to Martin, Leckie and Ponter [@martin1966;",
            "@leckiemartin1967; @ponter1974]. They are for metals that do not change. We found no",
            "bound for a creeping body whose stiffness or strength grows with time. *New* in this",
            "paper means *not found in the sources read* (@sec:limits).",
        ),
        "### Place in the series",
        text(
            "This part builds on the seven before it (@tbl:earlier). It takes one assumption away",
            "that all of them share: that the layer is there, with its final stiffness, when the",
            "load comes, or that its stiffness never changes. @sec:growth states how stiffness",
            "grows. @sec:bounds gives the theorems for any body, and @sec:layer those for a layer",
            "in tension. @sec:wall and @sec:tube compute a wall and a boiler tube.",
            "@sec:assessment says what this means for an assessment and for tests.",
        ),
        tables.earlier(),
    ]
