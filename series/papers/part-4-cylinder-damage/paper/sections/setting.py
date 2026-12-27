"""Section 2: the model, and the known results the paper uses, each in a line or two."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    KIT,
    Context,
    text,
)

import schematic


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## The setting: the model and what is known {#sec:model}",
        text(
            "A long cylinder has inner radius $a$ and outer radius $b$, closed ends, a",
            "pressure $P$ inside and none outside. The radial, hoop and axial stresses",
            "$sigma_r$, $sigma_theta$ and $sigma_z$ obey",
            "$r dif sigma_r \\/ dif r = sigma_theta - sigma_r$. Creep is incompressible and",
            "follows the von Mises stress $overline(sigma)$ by the Levy-Mises flow rule, with",
            "Norton's law of one exponent $n$ and a creep strength $kappa (r)$, the stress",
            "for unit creep rate: $dot(overline(epsilon))^c = (overline(sigma) \\/ kappa)^n$.",
            "The strength is positive and may vary with radius in any way that is continuous",
            "but for jumps, as at the interfaces of rings. A carburised layer is",
            "a rise of $kappa$ towards the outer surface. In the steady state the stresses do",
            "not change and there is no axial creep.",
        ),
        text(
            "Creep damage is ductility exhaustion: the equivalent creep strain over a",
            "multiaxial ductility, which is the uniaxial ductility $d$ of the material at that",
            "depth times a factor $F$ of the stress state. Spindler's form of the factor",
            "[@spindler2004], as given in [@wen2016], uses the largest principal stress",
            "$sigma_1$ and the mean stress $sigma_m$:",
        ),
        tb.equation(
            "F = exp[p (1 - sigma_1 / overline(sigma)) + "
            "q (1/2 - (3 sigma_m) / (2 overline(sigma)))]",
            label="eq:spindler",
        ),
        tb.figure(schematic.tube(KIT), caption=schematic.TUBE, label="fig:model"),
        text(
            "The other published forms used here are functions of the triaxiality",
            "$sigma_m \\/ overline(sigma)$ alone (Appendix A). Four results follow. All are",
            "known, at least for a wall of one or two materials, and none is claimed. Lean",
            "proves them here from the equations above, as the base of what follows.",
            "Appendix C gives the steps.",
        ),
        n.line(
            "closed-ends",
            """With no axial creep the axial stress is the mean of the other two, and the
            axial force is that of the pressure on closed ends. This holds for any creep law
            that follows the von Mises stress, if the wall creeps at every radius, and for
            any variation of the law through the wall. Section 4.3 of [@boyle1983] has it
            for a uniform wall.""",
        ),
        tb.equation(
            "dot(overline(epsilon))^c (r) = 2 / sqrt(3) (b / r)^2 dot(epsilon)_theta (b)",
            label="eq:record",
        ),
        n.line(
            "surface-strain",
            """In the steady state $r dot(u)$ is the same at every radius, where $u$ is the
            radial displacement, so the equivalent creep strain rate at radius $r$ follows
            from the hoop strain rate of the outer surface by @eq:record, whatever the wall
            is made of [@boyle1983; @webster1994, Section 3.2]. A measurement of the diameter
            records the creep strain rate at every depth. In a tube that is in its steady
            state from the start, it also records when the material at a depth has used up
            its ductility (@eq:tube).""",
        ),
        tb.equation(
            "overline(sigma) (r) = sqrt(3) / 2 P (kappa (r) r^(-2 / n)) / W, quad "
            "W = integral_a^b kappa (s) s^(-1 - 2 / n) dif s",
            label="eq:steady",
        ),
        n.line(
            "steady",
            """The von Mises stress is @eq:steady, and the equivalent creep rate is
            $[sqrt(3) P \\/ (2 W)]^n \\/ r^2$. A wall of uniform rings, ring $j$ from $a_j$
            to $b_j$ with strength $kappa_j$, has $W = sum_j w_j kappa_j$ with
            $w_j = n (a_j^(-2 \\/ n) - b_j^(-2 \\/ n)) \\/ 2$: bars in parallel, with the
            weights $w_j$ in place of shares of the section. The stronger ring carries the
            greater reduced stress
            $overline(sigma) r^(2 \\/ n)$. In a ring the stress itself falls with
            the radius, so in a thick wall a stronger ring may carry less of it than the bore.
            This is known for two
            rings [@hyde1996], for a creep coefficient graded by temperature [@boyle1983],
            for a graded sphere [@chen2011] and for graded rings [@cakstins2020].""",
        ),
        n.line(
            "uniform",
            """Let a layer consist of the rings from some radius to the outer surface. It can
            be replaced by one uniform layer of strength
            $overline(kappa) = sum w_j kappa_j \\/ sum w_j$, the sums over the layer, without
            changing the creep rate anywhere or the stress outside the layer. Within it,
            ring $j$ carries $kappa_j \\/ overline(kappa)$ times the von Mises stress of the
            uniform layer. This is the uniform layer of Part II [@cakstins2026b] with the
            weights $w_j$ in place of the shares.""",
        ),
    ]
