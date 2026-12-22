"""Section 2: the general model of a growing creep crack."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, text

import schematic
import tables
from facts import facts


def section(paper: Context) -> list:
    f = facts(paper)
    law = f.results["law"]
    return [
        "## The model {#sec:model}",
        text(
            "A crack of depth $a (t)$ grows in a body that creeps (@fig:model). Take the stress",
            "$sigma (t)$ and the creep rate $dot(epsilon) (t)$ at the place of the crack as they",
            "would be without it. Their product is the creep power per unit volume,",
            "$p = sigma dot(epsilon)$. The crack-tip parameter is",
        ),
        tb.equation("C^* (t) = p(t) R(a), quad p = sigma dot(epsilon)", label="eq:cstar"),
        text(
            "where $R$ has the dimension of length and is called the *driving length* here. It",
            "holds the geometry. The reference stress estimate has this form, with",
            "$R = (K \\/ sigma)^2$ and $K$ the stress intensity factor [@hughes2019].",
            "The crack grows at the rate",
        ),
        tb.equation("dot(a) = D (C^*)^q / (epsilon_f (a))", label="eq:law"),
        text(
            "where $epsilon_f (a)$ is the creep ductility at the depth of the tip. For the",
            f"numbers, $D = {law['coefficient']:g}$ and $q = {law['exponent']:g}$ are used, with",
            "$dot(a)$ in mm/h, $C^*$ in MJ/m²h and the ductility as a fraction. These are the",
            "values of the approximate law for a wide range of metals [@nikbin1986], as quoted in",
            "[@zhou2020]. The results of @sec:general and @sec:dwell hold for any $D$ and for the",
            "range of $q$ they name.",
        ),
        tb.figure(schematic.model(), caption=schematic.CAPTION, label="fig:model"),
        text("**Assumptions.** The model rests on five."),
        bullets(
            "The crack is described by $C^*$. The zone at its tip where material fails is small "
            "against its depth.",
            "The driving length depends on the geometry and not on time. This is exact for "
            "power-law creep with one exponent.",
            "The crack does not change the stress and creep rate that load it. It is small "
            "against the section.",
            "A crack of depth $a_0$ is there at the start. Its formation is not modelled.",
            "Growth is by creep. Fatigue growth is left out and would be added cycle by cycle.",
        ),
        tables.symbols(),
        text(
            "The transient after an elastic start is not in @eq:cstar. @sec:dwell adds it.",
            "Numbers for steel use",
            f"$n = {sig(f.results['exponent'], 3)}$, the exponent of the cast of @sec:tests,",
            "unless stated otherwise.",
        ),
    ]
