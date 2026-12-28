"""Section 2: the dwell model, limited to what the results require. Nothing in it is new; the
published source of each part is cited."""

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
        "## Model of a relaxation dwell {#sec:model}",
        text(
            "@tbl:symbols lists the symbols. Those used within a single result or proof are",
            "defined there.",
        ),
        tables.symbols(n),
        text(
            "The formulation in this section is established, and no novelty is claimed for it. All",
            "quantities are scalars. For a multiaxial stress state they are von Mises equivalents,",
            "with the modulus $overline(E) = (3 E)/(2 (1 + nu))$ in place of $E$",
            "[@ainsworth2006].",
        ),
        "### Stress relaxation with elastic follow-up",
        text(
            "In a dwell the creep strain rate is $dot(epsilon)_c = f(sigma)$, and the total strain",
            "rate is $-(Z - 1)$ times the elastic strain rate, so that",
            "[@ainsworth2006, Eq. 16]",
        ),
        tb.equation("D^+ sigma(t) = -E/Z f(sigma(t)), quad sigma(0) = sigma_0", label="eq:relax"),
        tb.figure(
            schematic.follow_up(KIT), caption=schematic.FOLLOW_UP, label="fig:model", place="top"
        ),
        text(
            "The case $Z = 1$ is relaxation at fixed total strain, and in the limit of large $Z$",
            "the stress remains constant. $D^+$ is the right derivative, which admits creep laws",
            "that are not smooth. A *dwell* of length $T$ is a continuous $sigma$ on $[0, T]$ that",
            "satisfies @eq:relax on $[0, T)$. The start-of-dwell stress $sigma_0$ is referred to",
            "below as the *start stress*. $Z$ is a positive constant unless stated otherwise. With",
            'a primary load that sustains a stress $sigma_"ss" <= sigma_0$, only the excess of the',
            "creep rate over the rate at that stress relaxes the stress,",
        ),
        tb.equation(
            'D^+ sigma(t) = -E/Z_s (f(sigma(t)) - f(sigma_"ss"))',
            label="eq:floor",
        ),
        text(
            "where $Z_s$ is the follow-up factor that refers to this excess, and the creep strain",
            "of the dwell is the forward creep at the primary stress plus",
            "$Z_s (sigma_0 - sigma) \\/ E$. Both relations have been published for a reference",
            "stress [@hughes2019, Eqs 8 to 10]. A power of the stress in a creep law is odd: for",
            "a negative stress $sigma^n$ denotes $-abs(sigma)^n$. Norton creep denotes $f = A",
            "sigma^n$ with $A > 0$ and $n > 1$, unless a result states another range of $n$.",
            "Without a primary load the dwell is then",
        ),
        tb.equation("sigma(t) = (sigma_0^(1-n) + (n - 1) (E A)/Z t)^(-1/(n-1))", label="eq:norton"),
        "### Creep damage by ductility exhaustion",
        text(
            "The increment of creep damage is the increment of creep strain divided by the",
            "ductility at the current strain rate [@hales1994, Eq. 28; @ainsworth2006, Eq. 38],",
        ),
        tb.equation(
            "d_c = integral_0^T D(sigma(t)) dif t, quad "
            "D(sigma) = f(sigma) / (epsilon_f (f(sigma), sigma))",
            label="eq:damage",
        ),
        text(
            "Three regimes of ductility against strain rate are distinguished in [@hales1994]: a",
            "constant upper shelf at high rates, a constant lower shelf at low rates, where",
            "cavity growth is constrained, and an intermediate transition region in which the",
            "ductility increases with strain rate. The strain rates of a relaxation dwell often",
            "extend over the transition [@hales1994]. In the stress-modified form the ductility",
            "also depends on stress [@spindler2006; @spindler2007]. In the transition region it",
            "is taken as",
        ),
        tb.equation("epsilon_f = C dot(epsilon)_c^(n_1) sigma^(-m_1)", label="eq:smde"),
        text(
            "Two bounded forms are used: @eq:smde with a constant lower shelf $epsilon_L$ and a",
            "constant upper shelf $epsilon_U$, and the form quoted from R5 in public notes,",
            "$max(C dot(epsilon)_c^(n_1) sigma^(-m_1), min(epsilon_L, C_2 sigma^(-m_2)))$ with",
            "$C_2 > 0$ and $m_2 >= 0$ [@bradford31], which is referred to below as the R5 form.",
            "If the stress components relax in proportion, a multiaxial ductility factor is a",
            "constant multiple and forms part of $C$. A mean stress that does not relax is treated",
            "in @sec:constraint.",
        ),
        text(
            "Without a primary load and for a constant $Z$, the change of variable",
            "$dif sigma = -(E\\/Z) f dif t$ transforms the damage into an integral over stress,",
        ),
        tb.equation(
            "d_c = Z/E integral_(sigma_T)^(sigma_0) (dif s)/(epsilon_f (f(s), s))", label="eq:e1"
        ),
        text(
            "where $sigma_T$ is the stress at the end of the dwell. For a constant ductility",
            "$epsilon_L$ this is the lower-shelf estimate",
            "$Z (sigma_0 - sigma_T) \\/ (E epsilon_L)$ [@ainsworth2006, Eq. 39]. For Norton",
            "creep with @eq:smde the damage rate is $D = (A^(1 - n_1) \\/ C) sigma^p$ and",
        ),
        tb.equation(
            "d_c = Z/(E C A^(n_1)) (sigma_0^q - sigma_T^q)/q, quad "
            "p = n (1 - n_1) + m_1, quad q = 1 + m_1 - n n_1",
            label="eq:closed",
        ),
        text(
            "with a logarithm in place of the quotient if $q = 0$. The relaxation ratio is $x =",
            "sigma_T \\/ sigma_0$. These supporting results are listed with their Lean",
            "statements in Appendix A and derived in A.10. A dwell exists and is unique if the",
            "creep law is zero at zero stress, non-decreasing and locally Lipschitz, as Norton's",
            f"law is for $n >= 1$ ({n.name('basics')}). For a creep law with discontinuities,",
            "for Norton's law with $n < 1$ and for a law with strain hardening, the existence of",
            "the dwell is a hypothesis of the theorems.",
        ),
    ]
