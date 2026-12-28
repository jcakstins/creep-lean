"""Section 2: the model, and the known results that are used."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    KIT,
    Context,
    text,
)

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Model and governing equations {#sec:model}",
        text(
            "@tbl:symbols lists the symbols. Those used within a single result or derivation are",
            "defined there.",
        ),
        tables.symbols(n),
        "### Equilibrium and creep law",
        text(
            "A long cylinder with closed ends has the inner radius $a$ and the outer radius $b$",
            "(@fig:model). It carries an internal pressure $P$ and no external pressure. The",
            "radial, hoop and axial stresses $sigma_r$, $sigma_theta$ and $sigma_z$ satisfy $r",
            "dif sigma_r \\/ dif r = sigma_theta - sigma_r$. Creep is incompressible and follows",
            "the von Mises stress $overline(sigma)$ by the Levy-Mises flow rule, with Norton's",
            "law with a single exponent $n > 0$ and a creep strength $kappa (r)$, defined as the",
            "stress for unit creep rate, so that the equivalent creep strain rate is",
            "$dot(overline(epsilon))^c = (overline(sigma) \\/ kappa)^n$. The strength is positive",
            "and may vary arbitrarily with radius, provided that it is continuous except for",
            "jumps, as at the interfaces of rings. A carburised layer is represented by an",
            "increase of $kappa$ towards the outer surface. In the steady state the stresses are",
            "constant in time and there is no axial creep. Strains are small, so that the change",
            "of the radii is neglected.",
        ),
        tb.figure(schematic.tube(KIT), caption=schematic.TUBE, label="fig:model"),
        "### Creep damage",
        text(
            "Creep damage is evaluated by ductility exhaustion, as the equivalent creep strain",
            "divided by the multiaxial ductility. The latter is the uniaxial ductility $d$ of the",
            "material at the given depth multiplied by a factor $F$ of the stress state.",
            "Spindler's form of the factor [@spindler2004], as given in [@wen2016], depends on",
            "the largest principal stress $sigma_1$ and the mean stress $sigma_m$:",
        ),
        tb.equation(
            "F = exp[p (1 - sigma_1 / overline(sigma)) + "
            "q (1/2 - (3 sigma_m) / (2 overline(sigma)))]",
            label="eq:spindler",
        ),
        text(
            "Here $p$ and $q$ are constants that were fitted to uncarburised steel. The other",
            "published forms considered here are functions of the triaxiality $T = sigma_m \\/",
            "overline(sigma)$ alone (Appendix A).",
        ),
        "### Steady-state solution",
        text(
            "The analysis requires the following four results. They are known, at least for a wall",
            "of one or two materials, and no novelty is claimed for them. They were proved in Lean",
            "from the equations above, and the derivations are given in Appendix C.",
        ),
        n.line(
            "closed-ends",
            """With no axial creep the axial stress is the mean of the other two, and the
            axial force is that of the pressure on closed ends. This holds for any creep law
            that follows the von Mises stress, if the wall creeps at every radius, and for
            any variation of the law through the wall. The result for a uniform wall is given in
            Section 4.3 of [@boyle1983].""",
        ),
        tb.equation(
            "dot(overline(epsilon))^c (r) = 2 / sqrt(3) (b / r)^2 dot(epsilon)_theta (b)",
            label="eq:record",
        ),
        n.line(
            "surface-strain",
            """In the steady state $r dot(u)$ is the same at every radius, where $u$ is the radial
            displacement, so the equivalent creep strain rate at radius $r$ follows from the hoop
            strain rate of the outer surface by @eq:record, for any distribution of the creep
            strength through the wall [@boyle1983; @webster1994, Section 3.2]. The measured rate of
            increase of the diameter therefore determines the creep strain rate at every depth. In
            a tube that is in its steady state from the start, the hoop creep strain of the outer
            surface also determines when the material at a given depth $x$ has exhausted a given
            multiaxial ductility $F d(x)$ (@eq:tube).""",
        ),
        tb.equation(
            "overline(sigma) (r) = sqrt(3) / 2 P (kappa (r) r^(-2 / n)) / W, quad "
            "W = integral_a^b kappa (s) s^(-1 - 2 / n) dif s",
            label="eq:steady",
        ),
        n.line(
            "steady",
            """In the steady state the von Mises stress is given by @eq:steady, and the equivalent
            creep rate is $[sqrt(3) P \\/ (2 W)]^n \\/ r^2$. A wall of uniform rings, ring $j$ from
            $a_j$ to $b_j$ with strength $kappa_j$, has $W = sum_j w_j kappa_j$ with $w_j = n
            (a_j^(-2 \\/ n) - b_j^(-2 \\/ n)) \\/ 2$. This has the form of the solution for bars in
            parallel, with the reduced stress $overline(sigma) r^(2 \\/ n)$ in place of the stress
            and the weights $w_j$ in place of the area fractions. A ring of higher strength carries
            a higher reduced stress. Within a ring the von Mises stress decreases with the radius,
            so that in a thick wall a ring of higher strength may carry a lower von Mises stress
            than the bore. Corresponding solutions are known for two rings [@hyde1996], for a creep
            coefficient graded by temperature [@boyle1983], for a graded sphere [@chen2011] and for
            graded rings [@cakstins2020].""",
        ),
        n.line(
            "uniform",
            """In the steady state, a layer that consists of the rings from some radius to the
            outer surface can be replaced by one uniform layer of strength $overline(kappa) = sum
            w_j kappa_j \\/ sum w_j$, with the sums taken over the layer, without a change of the
            creep rate at any radius or of the stresses outside the layer. Within the layer, ring
            $j$ carries $kappa_j \\/ overline(kappa)$ times the von Mises stress of the uniform
            layer at the same radius. This is the equivalent uniform layer of [@cakstins2026b],
            with the weights $w_j$ in place of the area fractions.""",
        ),
    ]
