"""Section 2: the dwell model, as briefly as the claims need it. Nothing in it is new; each
part carries the published source it is taken from."""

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
        "## The model {#sec:model}",
        text(
            "Nothing in this section is new. All quantities are scalars; for a multiaxial",
            "stress state they are von Mises equivalents, with the modulus",
            "$overline(E) = (3 E)/(2 (1 + nu))$ in place of $E$ [@ainsworth2006].",
        ),
        text(
            "**Relaxation.** In a dwell the creep strain rate is $dot(epsilon)_c = f(sigma)$,",
            "and the total strain rate is $-(Z - 1)$ times the elastic strain rate, so",
            "[@ainsworth2006, Eq. 16]",
        ),
        tb.equation("D^+ sigma(t) = -E/Z f(sigma(t)), quad sigma(0) = sigma_0", label="eq:relax"),
        tb.figure(schematic.follow_up(KIT), caption=schematic.FOLLOW_UP, label="fig:model"),
        text(
            "$Z = 1$ is relaxation at fixed strain, and a very large $Z$ holds the stress.",
            "$D^+$ is the right derivative, which admits creep laws with kinks. A *dwell* of",
            "length $T$ is a continuous $sigma$ on $[0, T]$ that satisfies @eq:relax on",
            "$[0, T)$; $Z$ is a positive constant unless a result says otherwise. With a",
            'primary load that sustains a stress $sigma_"ss" <= sigma_0$, only the creep',
            "rate in excess of the rate at that stress relaxes the stress,",
        ),
        tb.equation(
            'D^+ sigma(t) = -E/Z_s (f(sigma(t)) - f(sigma_"ss"))',
            label="eq:floor",
        ),
        text(
            "and the creep strain of the dwell is forward creep at the primary stress plus",
            "$Z_s (sigma_0 - sigma) \\/ E$. Both are published for a reference stress",
            "[@hughes2019, Eqs 8 to 10]. A power of the stress in a creep law is odd: for a",
            "negative stress $sigma^n$ stands for $-abs(sigma)^n$. For Norton creep,",
            "$f = A sigma^n$ with $n > 1$, and no primary load, the dwell is",
        ),
        tb.equation("sigma(t) = (sigma_0^(1-n) + (n - 1) (E A)/Z t)^(-1/(n-1))", label="eq:norton"),
        text(
            "**Damage** is ductility exhaustion: the increment of creep strain over the",
            "ductility at the current strain rate [@hales1994, Eq. 28; @ainsworth2006, Eq. 38],",
        ),
        tb.equation(
            "d_c = integral_0^T D(sigma(t)) dif t, quad "
            "D(sigma) = f(sigma) / (epsilon_f (f(sigma), sigma))",
            label="eq:damage",
        ),
        text(
            "Hales gives three regimes of ductility against strain rate: a constant upper",
            "shelf at high rates, a constant lower shelf at low rates, where cavity growth is",
            "constrained, and between them a transition in which the ductility rises with",
            "strain rate. He notes that the strain rates of a relaxation often straddle the",
            "transition [@hales1994]. Spindler's stress-modified form adds a dependence on",
            "stress [@spindler2006; @spindler2007]. In the transition region the ductility is",
            "taken as",
        ),
        tb.equation("epsilon_f = C dot(epsilon)_c^(n_1) sigma^(-m_1)", label="eq:smde"),
        text(
            "Two bounded forms are used: @eq:smde clamped between constant shelves",
            "$epsilon_L$ and $epsilon_U$, and the form that public notes quote from R5,",
            "$max(C dot(epsilon)_c^(n_1) sigma^(-m_1), min(epsilon_L, C_2 sigma^(-m_2)))$",
            "[@bradford31]. A multiaxial ductility factor is a constant multiple, and part",
            "of $C$, when the stress components relax in proportion; @sec:constraint treats",
            "a mean stress that does not relax.",
        ),
        text(
            "With a constant $Z$ the change of variable",
            "$dif sigma = -(E\\/Z) f dif t$ turns the damage into an integral over stress,",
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
            "with a logarithm in place of the quotient when $q = 0$. The relaxation ratio is $x =",
            "sigma_T \\/ sigma_0$. Appendix A lists these setting results with their Lean",
            "statements and gives their derivations (A.10). A dwell exists, and is the only one,",
            "if the creep law is zero at zero stress, non-decreasing and locally Lipschitz, as",
            f"Norton's is for $n >= 1$ ({n.name('basics')}). For a creep law with jumps, for",
            "Norton's with $n < 1$ and for one with strain hardening, the theorems assume that the",
            "dwell exists.",
        ),
    ]
