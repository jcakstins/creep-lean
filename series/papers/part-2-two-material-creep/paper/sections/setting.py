"""Section 2: the model, and the three known results that carry the proofs."""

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
        "## The model and the known results used {#sec:model}",
        text(
            "Two bars are joined at their ends. Bar $i$ has Young's modulus $E_i$, a share",
            "$phi_i$ of the cross-section, stress $sigma_i$, creep law $f_i$ (creep strain",
            "rate as a function of stress) and creep strain $c_i$ accumulated in the dwell.",
            "In the application bar 1 is the bulk and bar 2 the layer. The bars carry the mean",
            "stress $P$ between them and have one total strain. The moduli and the shares are",
            "positive. The shares of a whole section add up to 1, and the statements that need",
            "this say so:",
        ),
        tb.figure(schematic.two_bars(KIT), caption=schematic.TWO_BARS, label="fig:model"),
        tb.equation(
            "phi_1 sigma_1 + phi_2 sigma_2 = P, quad "
            "sigma_1 / E_1 + c_1 = sigma_2 / E_2 + c_2 + m, quad D^+ c_i = f_i (sigma_i), quad "
            "c_i (0) = 0",
            label="eq:model",
        ),
        text(
            "$D^+$ is the right derivative, and the creep strains are continuous in time: a creep",
            "strain that jumps is not a solution. The *mismatch strain* $m$ is zero after elastic",
            "loading; plastic strain on loading, a difference in thermal expansion and a",
            "residual stress all enter through it, so the results hold for any start of the",
            "dwell. The creep laws are assumed non-decreasing in stress and nothing more,",
            "unless a result says otherwise. *Norton's law* is one of them. It is taken as odd",
            "in stress: the rate is $A sigma^n$ for $sigma >= 0$ and $-A abs(sigma)^n$ for",
            "$sigma < 0$, with $A > 0$ and $n > 0$, so that a bar in compression creeps as fast",
            "as one in tension, the other way. A *steady-state stress* $sigma_2^*$ is one at",
            "which both bars creep at one rate, $dot(epsilon)^* = f_2 (sigma_2^*) = f_1",
            "(sigma_1^*)$ with $sigma_1^* = (P - phi_2 sigma_2^*) \\/ phi_1$.",
        ),
        text(
            "A graded layer is cut into slices, each a bar. Bars $i = 1, ..., N$ have one",
            "total strain $epsilon(t)$ and mismatch strains $m_i$:",
        ),
        tb.equation(
            "sigma_i / E_i + c_i + m_i = epsilon, quad sum_i phi_i sigma_i = P, quad "
            "D^+ c_i = f_i (sigma_i), quad c_i (0) = 0",
            label="eq:bars",
        ),
        text(
            "The creep strains are again continuous in time.",
            "Steady-state stresses $sigma_i^*$ share the load, and at them every bar creeps at",
            "one rate $dot(epsilon)^*$. The *elastic over-strain* of bar $i$ at the start is",
            "$q_i = (sigma_i (0) - sigma_i^*) \\/ E_i$.",
        ),
        text(
            "Three known results carry the proofs of @sec:results. The first is the one tool:",
        ),
        n.statement(
            "comparison",
            """Let $u$ and $v$ be continuous on $[0, T]$ with right derivatives on $[0, T)$.
            If $u(0) <= v(0)$, and $D^+ u(t) <= D^+ v(t)$ at every instant at which
            $u(t) > v(t)$, then $u <= v$ on $[0, T]$.""",
        ),
        text(
            "It is proved in Part I [@cakstins2026] and needs no Lipschitz condition on the",
            "creep laws. The second is the elimination of $sigma_1$ from @eq:model:",
        ),
        tb.equation(
            "sigma_2 (t) = sigma_2 (0) - E_2 / Z (c_2 (t) - c_1 (t)), quad "
            "D^+ sigma_2 = - E_2 / Z thin h(sigma_2), quad "
            "h(s) = f_2 (s) - f_1 ((P - phi_2 s) / phi_1)",
            label="eq:reduction",
        ),
        n.statement(
            "reduction",
            """With $Z = 1 + (phi_2 E_2) \\/ (phi_1 E_1)$, the stress of bar 2 satisfies
            @eq:reduction at every instant: the relaxation equation of a single point with
            modulus $E_2$, follow-up factor $Z$ and the creep law $h$.""",
        ),
        text(
            "That the two equations reduce to one is noted by Boyle and Spence",
            "[@boylespence1983, Section 7.1]. $Z$ is the classical follow-up factor of bar 2",
            "beside an *elastic* bar 1 [@robinson1955; @boylenakamura1987]. That the same",
            "factor serves when the partner creeps, the creep entering only through the",
            "difference $h$ of the two rates, was not found stated in the sources read. Read",
            "the other way, the first relation says that the creep strains of the two bars",
            "differ by exactly the elastic follow-up strain of the stress change so far.",
        ),
        n.statement(
            "one-way",
            """Let $sigma_2^*$ be a steady-state stress and $sigma_2 (0) >= sigma_2^*$. Then
            $sigma_2$ never increases and stays in $[sigma_2^*, sigma_2 (0)]$, while $sigma_1$
            never decreases and never exceeds $sigma_1^*$. If the dwell has no end and $f_2$ is
            strictly increasing, $sigma_2 (t) -> sigma_2^*$. If $sigma_2 (0) < sigma_2^*$ all
            this holds with the labels of the bars exchanged, also in the condition on
            $f_2$.""",
        ),
        text(
            "One bar *sheds* stress, the other *gains* it, and neither overshoots. For two",
            "bars this is a case of the energy theorem of Boyle and Spence, their Result 1,",
            "taken up in @sec:prior: the stresses that carry no load form a one-parameter",
            "family, so an",
            "energy of the difference that never rises is a stress difference that never",
            "rises. Appendix A gives the proof by comparison, which is the route of the Lean",
            "proof, and proves their Result 1 for bars in parallel.",
        ),
    ]
