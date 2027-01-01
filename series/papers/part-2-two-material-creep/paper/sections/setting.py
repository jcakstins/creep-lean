"""Section 2: the governing equations, and the three known results used in the proofs."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    KIT,
    Context,
    proof,
    text,
)

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Formulation and preliminary results {#sec:model}",
        text(
            "@tbl:symbols lists the symbols. Those used within a single result or proof are",
            "defined there.",
        ),
        tables.symbols(n),
        "### Governing equations",
        text(
            "Two bars are connected at their ends (@fig:model). Bar $i$ has Young's modulus",
            "$E_i$, the area fraction $phi_i$ of the cross-section, the stress $sigma_i$, the",
            "creep law $f_i$, which gives the creep strain rate as a function of stress, and the",
            "creep strain $c_i$ accumulated during the dwell. In the application bar 1 represents",
            "the bulk and bar 2 the layer. The two bars together carry the mean stress $P$ and",
            "have a common total strain. The moduli and the area fractions are positive. The area",
            "fractions of a complete section add up to 1, and this condition is stated where it",
            "is required. The governing equations are",
        ),
        tb.equation(
            "phi_1 sigma_1 + phi_2 sigma_2 = P, quad "
            "sigma_1 / E_1 + c_1 = sigma_2 / E_2 + c_2 + m, quad D^+ c_i = f_i (sigma_i), quad "
            "c_i (0) = 0",
            label="eq:model",
        ),
        text(
            "$D^+$ denotes the right derivative, and the creep strains are continuous in time: a",
            "function with a discontinuous creep strain is not a solution. The *mismatch strain*",
            "$m$ is zero after elastic loading. Plastic strain on loading, a difference in",
            "thermal expansion and a residual stress are all represented by $m$, so that the",
            "results hold for any initial state of the dwell, except where a condition on this",
            "state is stated. The only inelastic strain of the dwell is creep strain. A bar that",
            "was loaded plastically and whose stress then increases can yield again, and the",
            "equations do not contain this plastic strain. The creep laws are assumed to be",
            "non-decreasing in stress, and no further assumption is made unless it is stated.",
            "*Norton's law* satisfies this condition. It is taken as odd in stress: the rate is",
            "$A sigma^n$ for $sigma >= 0$ and $-A abs(sigma)^n$ for $sigma < 0$, with $A > 0$ and",
            "$n > 0$, so that the creep rates in tension and compression are equal in magnitude",
            "and opposite in sign. A *steady-state stress* $sigma_2^*$ is one at which both bars",
            "creep at a common rate, $dot(epsilon)^* = f_2 (sigma_2^*) = f_1 (sigma_1^*)$ with",
            "$sigma_1^* = (P - phi_2 sigma_2^*) \\/ phi_1$.",
        ),
        tb.figure(schematic.two_bars(KIT), caption=schematic.TWO_BARS, label="fig:model"),
        text(
            "A graded layer is divided into slices, each of which is represented by a bar. The",
            "bars $i = 1, ..., N$ have a common total strain $epsilon(t)$ and the mismatch",
            "strains $m_i$:",
        ),
        tb.equation(
            "sigma_i / E_i + c_i + m_i = epsilon, quad sum_i phi_i sigma_i = P, quad "
            "D^+ c_i = f_i (sigma_i), quad c_i (0) = 0",
            label="eq:bars",
        ),
        text(
            "The creep strains are again continuous in time. The steady-state stresses",
            "$sigma_i^*$ carry the load $P$, and at these stresses every bar creeps at a common",
            "rate $dot(epsilon)^*$. The *elastic over-strain* of bar $i$ at the start of the",
            "dwell is $q_i = (sigma_i (0) - sigma_i^*) \\/ E_i$.",
        ),
        "### Preliminary results",
        text(
            "The proofs of @sec:results rest on three known results. The first is a comparison",
            "principle for two functions of time:",
        ),
        n.statement(
            "comparison",
            """Let $u$ and $v$ be continuous on $[0, T]$ with right derivatives on $[0, T)$.
            If $u(0) <= v(0)$, and $D^+ u(t) <= D^+ v(t)$ at every instant at which
            $u(t) > v(t)$, then $u <= v$ on $[0, T]$.""",
        ),
        proof(
            text(
                "For $eta > 0$ let $v_eta (t) = v(t) + eta (1 + t)$, so that $u(0) < v_eta (0)$.",
                "Suppose that $u > v_eta$ at some instants, and let $s$ be their greatest lower",
                "bound. Both functions are continuous, hence $s > 0$ and $u(s) = v_eta (s) >",
                "v(s)$. If $s < T$, then $D^+ u(s) <= D^+ v(s) < D^+ v_eta (s)$, and $u < v_eta$",
                "for some time after $s$, which contradicts the choice of $s$. If $s = T$, then",
                "$T$ itself is such an instant, which contradicts $u(s) = v_eta (s)$. Hence $u <=",
                "v_eta$ on $[0, T]$ for every $eta > 0$, and $u <= v$.",
            )
        ),
        text(
            "This lemma is classical. It is also proved in [@cakstins2026] and does not require a",
            "Lipschitz condition on the creep laws. The second is obtained by elimination of",
            "$sigma_1$ from @eq:model:",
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
            "The reduction of the two equations to one was noted by Boyle and Spence",
            "[@boylespence1983, Section 7.1]. $Z$ is the classical follow-up factor of bar 2",
            "adjacent to an *elastic* bar 1 [@robinson1955; @boylenakamura1987]. No statement was",
            "found in the sources consulted that the same factor applies when the adjacent bar",
            "creeps, with the creep entering only through the difference $h$ of the two rates.",
            "Equivalently, the first relation states that the creep strains of the two bars",
            "differ by exactly the elastic follow-up strain of the stress change up to that time.",
        ),
        n.statement(
            "one-way",
            """Let $sigma_2^*$ be a steady-state stress and $sigma_2 (0) >= sigma_2^*$. Then
            $sigma_2$ does not increase and remains in $[sigma_2^*, sigma_2 (0)]$, while $sigma_1$
            does not decrease and does not exceed $sigma_1^*$. If the dwell is of unlimited
            duration and $f_2$ is strictly increasing, $sigma_2 (t) -> sigma_2^*$. If $sigma_2 (0) <
            sigma_2^*$, all of these statements hold with the labels of the bars exchanged, also in
            the condition on $f_2$.""",
        ),
        text(
            "One bar *sheds* stress, the other *gains* it, and neither stress passes its",
            "steady-state value. For two bars this is a case of the energy theorem of Boyle and",
            "Spence, their Result 1, which is discussed in @sec:prior: the stresses that are in",
            "equilibrium with zero load form a one-parameter family, so that the magnitude of the",
            "stress difference does not increase if the energy of the difference does not.",
            "Appendix A gives the proof by comparison, which is the route of the Lean proof, and",
            "proves Result 1 for bars in parallel.",
        ),
    ]
