"""Appendix A: the supporting results in full, with their proofs in ordinary mathematics.

One subsection for each result that sets the scene, under the number it has in the text:
its statement with every hypothesis, its proof and a remark on what it means for practice.
The proofs are written to be checked by a reader who does not open Lean: each uses only the
results before it, and says so where the Lean proof takes a different route or needs less.
The numerical study of these rules closes the appendix (sections/supporting_study.py). The
new results are stated and proved in the body (sections/new_results.py).
"""

from __future__ import annotations

import tabard as tb

from context import Context
from numbered import Numbered
from sections import supporting_study
from wording import closing, proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    parts = (
        _comparison,
        _calculus,
        _basics,
        _ordering,
        _follow_up,
        _primary,
        _stress_integral,
        _direction,
        _bounding_cycle,
        _hardening,
        _proportional,
        _conversion,
    )
    assert len(parts) == len(n.setting()), "one subsection for each supporting result"
    blocks = [
        "## Appendix A. Supporting results and their proofs {#app:proofs}",
        text(
            "The twelve results of @sec:rules are given here in full, each",
            "under the number it has in the text: the statement with every hypothesis, the",
            "proof, and a remark. The proofs are complete and use only the results that come",
            "before them. Appendix B gives, for each, the Lean statements that were",
            f"machine-checked. {n.study('study-follow-up')} and",
            f"{n.study('study-stepped-bar')} are the part of the numerical study that concerns",
            "these rules. The mark $square$ ends a proof.",
            "Conventions: functions are real-valued; $D^+ g(t)$ is the limit of",
            "$(g(t + h) - g(t)) \\/ h$ as $h$ decreases to zero; non-decreasing and",
            "non-increasing are meant in the weak sense. Two standard facts are used without",
            "further comment. If $g$ has a right derivative at $t$ and $H$ is differentiable",
            "at $g(t)$, then $H compose g$ has the right derivative $H'(g(t)) D^+ g(t)$ at",
            "$t$, by the usual proof of the chain rule. A monotone function on a closed",
            "interval is integrable.",
        ),
    ]
    for part in parts:
        blocks += part(n)
    return blocks + supporting_study.blocks(paper)


def _comparison(n: Numbered) -> list:
    return [
        n.heading("comparison"),
        n.statement(
            "comparison",
            """Let $u$ and $v$ be continuous on $[a, b]$ and have right derivatives at every
            $t in (a, b)$. If $u(a) <= v(a)$, and $D^+ u(t) <= D^+ v(t)$ at every
            $t in (a, b)$ at which $u(t) > v(t)$, then $u <= v$ on $[a, b]$.""",
        ),
        proof(
            "Fix $epsilon > 0$ and put $w(t) = v(t) + epsilon (1 + t - a)$. Then $w$ is",
            "continuous on $[a, b]$, $u(a) <= v(a) < w(a)$, and",
            "$D^+ w(t) = D^+ v(t) + epsilon$ for $t in (a, b)$. Let $c$ be the supremum of",
            "the $t in [a, b]$ such that $u <= w$ on $[a, t]$. By continuity $u <= w$ on",
            "$[a, c]$, and $c > a$ because $u(a) < w(a)$. Suppose that $c < b$. If",
            "$u(c) < w(c)$, continuity would give $u < w$ on a neighbourhood of $c$, against",
            "the choice of $c$. So $u(c) = w(c) > v(c)$, and the hypothesis gives",
            "$D^+ u(c) <= D^+ v(c) < D^+ w(c)$. The function $w - u$ therefore vanishes at",
            "$c$ and has a positive right derivative there, so it is positive on",
            "$(c, c + delta)$ for some $delta > 0$. Then $u <= w$ on $[a, c + delta)$, again",
            "against the choice of $c$. Hence $c = b$, and",
            "$u(t) <= v(t) + epsilon (1 + b - a)$ on $[a, b]$. Since $epsilon$ was arbitrary,",
            "$u <= v$. The derivatives were used at the one point $c in (a, b)$, where",
            "$u > v$.",
        ),
        text(
            "*Remark.*",
            "No Lipschitz condition on the right-hand side of a differential equation is",
            "needed, and the derivative condition is used only where $u$ is above $v$.",
        ),
    ]


def _calculus(n: Numbered) -> list:
    return [
        n.heading("calculus"),
        n.statement(
            "calculus",
            """Let $g$ be continuous on $[a, b]$ with a right derivative at every
            $t in (a, b)$.""",
            "(i) If $D^+ g <= 0$ on $(a, b)$, then $g$ is non-increasing on $[a, b]$.",
            """(ii) If $D^+ g = h$ on $(a, b)$ for a function $h$ that is continuous on
            $[a, b]$, then $g(b) - g(a) = integral_a^b h(t) dif t$.""",
            """(iii) Let $sigma$ be continuous and non-increasing on $[0, T]$ with
            $D^+ sigma(t) = -k f(sigma(t))$ on $[0, T)$, where $k > 0$ and $f$ is continuous,
            and let $G$ be continuous on $[sigma(T), sigma(0)]$. Then
            $integral_0^T G(sigma(t)) f(sigma(t)) dif t
            = 1/k integral_(sigma(T))^(sigma(0)) G(s) dif s$.""",
        ),
        proof(
            f"(i) Let $a <= s < t <= b$ and apply {n.name('comparison')} on $[s, t]$ to $g$",
            "and the constant $g(s)$. They agree at $s$, and $D^+ g <= 0$, the right",
            "derivative of a constant. So $g(t) <= g(s)$.",
        ),
        text(
            "(ii) Let $H(t) = integral_a^t h(tau) dif tau$. Since $h$ is continuous, $H$ is",
            "differentiable with $H' = h$. Both $g - H$ and $H - g$ are continuous on",
            "$[a, b]$ with right derivative zero on $(a, b)$, so by (i) both are",
            "non-increasing. Hence $g - H$ is constant, and",
            "$g(b) - H(b) = g(a) - H(a) = g(a)$. $square$",
        ),
        text(
            "(iii) Extend $G$ to all stresses by the constants $G(sigma(T))$ below",
            "$sigma(T)$ and $G(sigma(0))$ above $sigma(0)$, and let",
            "$H(s) = integral_(sigma(T))^s G(r) dif r$. Then $H$ is differentiable with",
            "$H' = G$. The function $t |-> H(sigma(t))$ is continuous on $[0, T]$, and by the",
            "chain rule its right derivative at $t in [0, T)$ is",
            "$G(sigma(t)) D^+ sigma(t) = -k G(sigma(t)) f(sigma(t))$, which is continuous on",
            "$[0, T]$. By (ii),",
            "$H(sigma(T)) - H(sigma(0)) = -k integral_0^T G(sigma(t)) f(sigma(t)) dif t$.",
            "Since $H(sigma(T)) = 0$ and",
            "$H(sigma(0)) = integral_(sigma(T))^(sigma(0)) G(s) dif s$, this is the claim.",
            "$square$",
        ),
    ]


def _basics(n: Numbered) -> list:
    return [
        n.heading("basics"),
        n.statement(
            "basics",
            "Let $E > 0$, let $Z$ be positive on $[0, T)$ and let $f$ be non-decreasing.",
            "(i) *Uniqueness.* Two dwells from the same start stress coincide on $[0, T]$.",
            """(ii) *Bounds.* If $f(sigma_"eq") = 0$ and $sigma_"eq" <= sigma_0$, a dwell
            satisfies $sigma_"eq" <= sigma(t) <= sigma_0$ and is non-increasing. For an
            ordinary creep law $sigma_"eq" = 0$.""",
            """(iii) *Creep strain.* If $Z$ is constant and $f$ is continuous (it need not be
            monotone), then $epsilon_c (t) = (Z\\/E) (sigma_0 - sigma(t))$ on $[0, T]$.""",
            """(iv) *Norton creep.* For $f(sigma) = A sigma^n$ with $A > 0$ and $n > 1$,
            constant $Z$ and $sigma_0 > 0$, the dwell is @eq:norton.""",
        ),
        proof(
            f"(i) Let $sigma_1$ and $sigma_2$ be two dwells. In {n.name('comparison')} take",
            "$u = sigma_1$ and $v = sigma_2$; they agree at $t = 0$. At an instant when",
            "$sigma_1 > sigma_2$, $f(sigma_1) >= f(sigma_2)$ and $E\\/Z > 0$, so",
            "$D^+ sigma_1 = -(E\\/Z) f(sigma_1) <= -(E\\/Z) f(sigma_2) = D^+ sigma_2$. Hence",
            "$sigma_1 <= sigma_2$ on $[0, T]$, and by symmetry they are equal.",
        ),
        text(
            f'(ii) In {n.name("comparison")} take $u$ to be the constant $sigma_"eq"$ and',
            '$v = sigma$. Then $u(0) <= v(0)$. At an instant when $sigma(t) < sigma_"eq"$,',
            '$f(sigma(t)) <= f(sigma_"eq") = 0$, so $D^+ sigma(t) >= 0 = D^+ u$. Hence',
            '$sigma >= sigma_"eq"$ on $[0, T]$. It follows that $f(sigma(t)) >= 0$ and',
            "$D^+ sigma(t) <= 0$ at every instant, so $sigma$ is non-increasing by",
            f"{n.name('calculus')}(i), and in particular $sigma <= sigma_0$. $square$",
        ),
        text(
            "(iii) The right derivative of $sigma$ is $-(E\\/Z) f(sigma(t))$, which is",
            f"continuous on $[0, T]$ because $f$ and $sigma$ are. By {n.name('calculus')}(ii)",
            "on $[0, t]$,",
            "$sigma(t) - sigma_0 = -(E\\/Z) integral_0^t f(sigma(s)) dif s",
            "= -(E\\/Z) epsilon_c (t)$.",
            "$square$",
        ),
        text(
            "(iv) Let $y(t) = sigma_0^(1-n) + (n - 1)(E A\\/Z) t$, which is positive for",
            "$t >= 0$, and $sigma = y^(-1\\/(n-1))$. Then $sigma(0) = sigma_0$, and",
            "$sigma' = -1/(n-1) y^(-n\\/(n-1)) y' = -(E A\\/Z) y^(-n\\/(n-1))",
            "= -(E\\/Z) A sigma^n$.",
            "So $sigma$ is a dwell of any length, and by (i) it is the only one. Norton's",
            "law, continued to negative stress as $A sigma abs(sigma)^(n-1)$, is continuous,",
            "zero at zero and non-decreasing for $A >= 0$ and $n > 0$, and strictly increasing",
            "for $A > 0$. $square$",
        ),
        text(
            "*Remark.*",
            "Part (iii) is the relation that R5 uses to obtain the creep strain of a dwell",
            "from its stress drop [@ainsworth2006], here with its exact conditions: a constant",
            "follow-up factor and a continuous creep law. Norton's law, continued to negative",
            "stress as an odd function, is non-decreasing, continuous and zero at zero stress",
            "(statements A5 and A6), so it satisfies the hypotheses of every result below.",
        ),
    ]


def _ordering(n: Numbered) -> list:
    return [
        n.heading("ordering"),
        n.statement(
            "ordering",
            """Let $E > 0$, and for $i = 1, 2$ let $sigma_i$ be a dwell of length $T$ from
            $sigma_(0 i)$ with follow-up factor $Z_i$ and creep law $f_i$. Suppose that
            $0 < Z_1 (t) <= Z_2 (t)$ on $[0, T)$; that $f_1$ is non-decreasing and
            $f_1 (sigma_"eq") = 0$ for some $sigma_"eq" <= sigma_(0 1)$; that
            $sigma_(0 1) <= sigma_(0 2)$; and that $f_2 (sigma_2 (t)) <= f_1 (sigma_2 (t))$
            on $[0, T)$. Then $sigma_1 (t) <= sigma_2 (t)$ for every $t in [0, T]$.""",
        ),
        proof(
            f"In {n.name('comparison')} take $u = sigma_1$ and $v = sigma_2$ on $[0, T]$.",
            "Then $u(0) = sigma_(0 1) <= sigma_(0 2) = v(0)$. Let $t in (0, T)$ be an instant",
            "at which $sigma_1 (t) > sigma_2 (t)$; all functions below are taken at $t$.",
            f'{n.name("basics")}(ii) applies to $sigma_1$, so $sigma_1 >= sigma_"eq"$ and',
            '$f_1 (sigma_1) >= f_1 (sigma_"eq") = 0$. Since $f_1$ is non-decreasing and',
            "$f_2 (sigma_2) <= f_1 (sigma_2)$,",
            "$f_2 (sigma_2) <= f_1 (sigma_2) <= f_1 (sigma_1)$. Finally",
            "$0 < E\\/Z_2 <= E\\/Z_1$. Therefore",
            end=False,
        ),
        tb.equation(
            "D^+ sigma_1 = -E/Z_1 f_1 (sigma_1) <= -E/Z_2 f_1 (sigma_1) <= "
            "-E/Z_2 f_2 (sigma_2) = D^+ sigma_2"
        ),
        closing(
            "where the first inequality uses $f_1 (sigma_1) >= 0$ and the second uses",
            f"$f_1 (sigma_1) >= f_2 (sigma_2)$. {n.name('comparison')} gives",
            "$sigma_1 <= sigma_2$ on $[0, T]$. Nothing was asked of $f_2$ except the",
            "inequality along $sigma_2$.",
        ),
        text(
            "*Remark.*",
            "Nothing is asked of the second creep law except that it is no faster than the",
            "first along the second history.",
        ),
    ]


def _follow_up(n: Numbered) -> list:
    return [
        n.heading("follow-up"),
        n.statement(
            "follow-up",
            "Let $E > 0$, let $f$ be non-decreasing with $f(0) = 0$, and let $sigma_0 >= 0$.",
            """(i) Let $sigma_1$ and $sigma_2$ be the dwells from $sigma_0$ with constant
            follow-up factors $0 < Z_1 <= Z_2$. Then $sigma_1 <= sigma_2$ on $[0, T]$, and
            $integral_0^T h(sigma_1) dif t <= integral_0^T h(sigma_2) dif t$ for every $h$
            that is non-decreasing on $[0, sigma_0]$. With $h = f$ this is the creep strain of
            the dwell. With $h = D$ it is the creep damage, provided the damage rate $D$ is
            non-decreasing on $[0, sigma_0]$.""",
            """(ii) If the follow-up factor varies during the dwell but
            $0 < Z_"lo" <= Z(t) <= Z_"hi"$, then the stress, and every such integral, lies
            between those of the dwells with the constant factors $Z_"lo"$ and $Z_"hi"$.""",
            """(iii) Every such integral is at most $T h(sigma_0)$, its value when the stress
            does not relax at all.""",
        ),
        proof(
            f'(i) {n.name("ordering")} with $f_1 = f_2 = f$ and $sigma_"eq" = 0$ gives',
            f"$sigma_1 <= sigma_2$. By {n.name('basics')}(ii) both stresses are non-increasing",
            "with values in $[0, sigma_0]$. So $h(sigma_1 (t)) <= h(sigma_2 (t))$ at every",
            "instant, both sides are monotone functions of $t$, and integrating over",
            "$[0, T]$ gives the inequality. The creep strain of a dwell is the case $h = f$.",
            f"(ii) Apply {n.name('ordering')} twice: to the dwell with the constant factor",
            '$Z_"lo"$ and the given dwell, and to the given dwell and the dwell with',
            f'$Z_"hi"$. The integrals follow as in (i). (iii) By {n.name("basics")}(ii),',
            "$0 <= sigma(t) <= sigma_0$, so $h(sigma(t)) <= h(sigma_0)$; integrate over",
            "$[0, T]$.",
        ),
        text(
            "*Remark.*",
            "This is the published guidance in exact form.",
            f"{n.name('direction')} below says when the proviso on the damage rate holds.",
        ),
    ]


def _primary(n: Numbered) -> list:
    return [
        n.heading("primary"),
        n.statement(
            "primary",
            """Let $E > 0$ and $Z_s > 0$, let $f$ be non-decreasing, and let $sigma$ be a dwell
            with a primary load, @eq:floor, with $sigma_"ss" <= sigma_0$.""",
            """(i) $sigma_"ss" <= sigma(t) <= sigma_0$, and $sigma$ is non-increasing.""",
            """(ii) If $f$ is strictly increasing and the dwell continues for all time, then
            $sigma(t) -> sigma_"ss"$ as $t -> oo$.""",
            """(iii) If $f$ is continuous, then
            $epsilon_c (t) = f(sigma_"ss") t + (Z_s\\/E) (sigma_0 - sigma(t))$ on $[0, T]$:
            forward creep at the primary stress plus the strain of relaxation.""",
            """(iv) For two such dwells with $Z_1 <= Z_2$: $sigma_1 <= sigma_2$ on $[0, T]$,
            and $integral_0^T h(sigma_1) dif t <= integral_0^T h(sigma_2) dif t$ for every $h$
            that is non-decreasing on $[sigma_"ss", sigma_0]$, so creep strain and (if $D$ is
            non-decreasing there) creep damage are non-decreasing in $Z_s$.""",
            """(v) For two such dwells with the same $Z_s$, primary stresses
            $sigma_("ss" 1) <= sigma_("ss" 2)$ and start stresses
            $sigma_("ss" 1) <= sigma_(0 1) <= sigma_(0 2)$: $sigma_1 <= sigma_2$ on $[0, T]$.
            A higher primary stress or a higher start stress gives a stress history that is
            at least as high at every instant.""",
            """(vi) Suppose also $f(0) = 0$ and $sigma_"ss" >= 0$, and let $sigma_"old"$ be
            the dwell without primary load for the same $Z_s$, $f$ and $sigma_0$. Then
            $max(sigma_"old" (t), sigma_"ss") <= sigma(t)$ on $[0, T]$, and
            $integral_0^T h(max(sigma_"old", sigma_"ss")) dif t <= integral_0^T h(sigma) dif t$
            for every $h$ that is non-decreasing on $[sigma_"ss", sigma_0]$.""",
        ),
        proof(
            'Let $phi = f - f(sigma_"ss")$. It is non-decreasing and vanishes at',
            '$sigma_"ss"$, and a dwell with a primary load is a dwell for the creep law',
            "$phi$ with the constant factor $Z_s$.",
            f'(i) is {n.name("basics")}(ii) with $sigma_"eq" = sigma_"ss"$.',
        ),
        closing(
            "(ii) By (i), $sigma$ is non-increasing and bounded below, so it has a limit",
            '$L >= sigma_"ss"$, and $sigma(t) >= L$ for all $t$. Suppose $L > sigma_"ss"$.',
            "Since $f$ is strictly increasing,",
            '$phi(sigma(t)) >= phi(L) = f(L) - f(sigma_"ss") > 0$, so',
            f"$D^+ sigma(t) <= -(E\\/Z_s) phi(L)$ for all $t$. By {n.name('comparison')},",
            "$sigma(t) <= sigma_0 - (E\\/Z_s) phi(L) t$, which is below",
            '$sigma_"ss"$ for large $t$. This contradicts (i), so $L = sigma_"ss"$.',
        ),
        text(
            '(iii) $epsilon_c (t) = integral_0^t f(sigma) dif s = f(sigma_"ss") t +',
            f"integral_0^t phi(sigma) dif s$, and by {n.name('basics')}(iii) for the",
            "continuous law $phi$ the last integral is $(Z_s\\/E)(sigma_0 - sigma(t))$.",
            "$square$",
        ),
        text(
            f'(iv) {n.name("ordering")} with $f_1 = f_2 = phi$ and $sigma_"eq" = sigma_"ss"$',
            "gives $sigma_1 <= sigma_2$. Both are non-increasing with values in",
            '$[sigma_"ss", sigma_0]$ by (i), so the integrals follow as in',
            f"{n.name('follow-up')}(i). $square$",
        ),
        text(
            f'(v) {n.name("ordering")} with $f_1 = f - f(sigma_("ss" 1))$,',
            '$f_2 = f - f(sigma_("ss" 2))$ and $sigma_"eq" = sigma_("ss" 1)$: $f_1$ is',
            'non-decreasing and vanishes at $sigma_("ss" 1) <= sigma_(0 1)$, and',
            '$f_2 <= f_1$ everywhere because $f(sigma_("ss" 2)) >= f(sigma_("ss" 1))$.',
            "$square$",
        ),
        text(
            '(vi) Since $sigma_"ss" >= 0$ and $f(0) = 0$, $f(sigma_"ss") >= 0$ and',
            f"$phi <= f$. {n.name('ordering')} with $f_1 = f$, which vanishes at",
            '$sigma_"eq" = 0 <= sigma_0$, and $f_2 = phi$ gives $sigma_"old" <= sigma$.',
            'With (i), $max(sigma_"old", sigma_"ss") <= sigma$. The left-hand side is',
            'non-increasing with values in $[sigma_"ss", sigma_0]$, so the integrals follow',
            f"as in {n.name('follow-up')}(i). $square$",
        ),
        text(
            "*Remark.*",
            "Part (iii) is the separation of forward creep from the creep strain of relaxation",
            "that the R5 and R6 newsletter describes [@r5r6news56]. Part (vi) concerns the",
            "older treatment, in which the stress is relaxed as if there were no primary load",
            "and then held at the primary stress: for the same factor it under-estimates the",
            "stress, the creep strain and the damage.",
        ),
    ]


def _stress_integral(n: Numbered) -> list:
    return [
        n.heading("stress-integral"),
        n.statement(
            "stress-integral",
            """(i) Let $E > 0$, let $Z > 0$ be constant, let $f$ be continuous and
            non-decreasing with $f(0) = 0$, let $sigma_0 >= 0$, and suppose that
            $s |-> 1 \\/ epsilon_f (f(s), s)$ is continuous on $[sigma_T, sigma_0]$. Then the
            damage of the dwell is @eq:e1.""",
            """(ii) For Norton creep with $n > 1$, $sigma_0 > 0$ and the ductility @eq:smde
            without shelves ($C > 0$), the damage is @eq:closed, with
            $q = 1 + m_1 - n n_1$ and $sigma_T$ from @eq:norton.""",
        ),
        proof(
            f"(i) By {n.name('basics')}(ii) the stress is non-increasing with values in",
            "$[sigma_T, sigma_0]$. The damage is",
            "$integral_0^T G(sigma(t)) f(sigma(t)) dif t$ with",
            f"$G(s) = 1 \\/ epsilon_f (f(s), s)$, and {n.name('calculus')}(iii) with",
            "$k = E\\/Z$ turns it into @eq:e1.",
            "(ii) For $s > 0$,",
            "$epsilon_f (A s^n, s) = C (A s^n)^(n_1) s^(-m_1) = C A^(n_1) s^(n n_1 - m_1)$,",
            "so $G(s) = s^(q-1) \\/ (C A^(n_1))$. It is continuous on $[sigma_T, sigma_0]$",
            "because $sigma_T > 0$ by @eq:norton. Integrating $s^(q-1)$ from $sigma_T$ to",
            "$sigma_0$ gives @eq:closed.",
        ),
        text(
            "*Remark.*",
            "The dwell time enters @eq:e1 only through the stress at the end of the dwell.",
            "@eq:closed extends the lower-shelf estimate of R5 [@ainsworth2006, Eq. 39] to a",
            "ductility that depends on strain rate and stress, and gives a hand check on the",
            "post-processing of a finite-element result.",
        ),
    ]


def _direction(n: Numbered) -> list:
    return [
        n.heading("direction"),
        n.statement(
            "direction",
            """Let $f(sigma) = A sigma^n$ with $A > 0$ and $n > 0$, let the ductility between
            its shelves be @eq:smde with $C > 0$, and let $p = n(1 - n_1) + m_1$.""",
            """(i) The damage rate is $D(sigma) = (A^(1 - n_1) \\/ C) sigma^p$ for
            $sigma > 0$. It is non-decreasing in stress if and only if $p >= 0$.""",
            """(ii) If $p >= 0$, the damage rate is also non-decreasing on $[0, oo)$ for the
            ductility with constant shelves ($epsilon_L > 0$) and for the R5 form
            ($epsilon_L > 0$, $C_2 > 0$, $m_2 >= 0$).""",
            """(iii) Hence, if $p >= 0$, the creep damage of a dwell is non-decreasing in the
            follow-up factor for both bounded forms, with a primary load
            $0 <= sigma_"ss" <= sigma_0$ or without one.""",
            """(iv) The condition is sharp. For $n > 1$, $T > 0$, $sigma_0 > 0$ and the
            ductility without shelves, the damage of a dwell is non-decreasing in $Z$ on
            $(0, oo)$ if and only if $p >= 0$.""",
        ),
        proof(
            "(i) For $sigma > 0$,",
            "$D(sigma) = A sigma^n \\/ (C (A sigma^n)^(n_1) sigma^(-m_1)) =",
            "(A^(1-n_1) \\/ C) sigma^p$. A positive multiple of $sigma^p$ is non-decreasing",
            "on $(0, oo)$ exactly when $p >= 0$.",
        ),
        text(
            "(ii) Write $P$ for the ductility @eq:smde. For positive numbers,",
            "$r \\/ max(a, b) = min(r\\/a, r\\/b)$ and $r \\/ min(a, b) = max(r\\/a, r\\/b)$.",
            "With constant shelves the ductility is $max(epsilon_L, min(epsilon_U, P))$. If",
            "$epsilon_U <= epsilon_L$ it is the constant $epsilon_L$. Otherwise, for",
            "$sigma > 0$, the damage rate is",
            "$min(f \\/ epsilon_L, max(f \\/ epsilon_U, f\\/P))$. Here $f \\/ epsilon_L$ and",
            "$f \\/ epsilon_U$ are non-decreasing because $f$ is, and $f\\/P$ is non-decreasing",
            "by (i). Minima and maxima of non-decreasing functions are non-decreasing. For",
            "the R5 form the damage rate is",
            "$min(f\\/P, max(f \\/ epsilon_L, f sigma^(m_2) \\/ C_2))$, and",
            "$f sigma^(m_2) \\/ C_2 = (A \\/ C_2) sigma^(n + m_2)$ is non-decreasing. At zero",
            "stress the creep rate, and with it the damage rate, is zero, and the damage rate",
            "is non-negative elsewhere. So both damage rates are non-decreasing on $[0, oo)$.",
            "$square$",
        ),
        text(
            f"(iii) is {n.name('follow-up')}(i) and {n.name('primary')}(iv) with $h = D$.",
            "(iv) If $p >= 0$, apply (iii); the stress stays positive, so only the damage",
            "rate on $(0, sigma_0]$ matters. If $p < 0$, the damage rate",
            "$(A^(1-n_1) \\/ C) sigma^p$ is strictly decreasing in stress. By @eq:norton the",
            "stress at any fixed $t > 0$ is strictly increasing in $Z$. So for $Z_1 < Z_2$",
            "the damage rate of the first dwell is strictly larger at every $t in (0, T]$,",
            "both are continuous, and the damage of the first dwell is strictly larger. The",
            "damage is then strictly decreasing in $Z$. $square$",
        ),
        text(
            "*Remark.*",
            "The guidance therefore holds exactly when $n_1 <= 1 + m_1 \\/ n$. A ductility",
            "that rises less than in proportion to the strain rate ($n_1 <= 1$) always",
            "satisfies it, whatever its other constants and its shelves.",
        ),
    ]


def _bounding_cycle(n: Numbered) -> list:
    return [
        n.heading("bounding-cycle"),
        n.statement(
            "bounding-cycle",
            """Let $E > 0$, let $f$ be non-decreasing with $f(0) = 0$, and let $h$ be
            non-decreasing and non-negative on $[0, overline(sigma)]$. Consider $N$ dwells
            with constant follow-up factors $0 < Z_i <= overline(Z)$, start stresses
            $0 <= sigma_(0 i) <= overline(sigma)$ and lengths $0 <= T_i <= overline(T)$, and
            let $sigma_"env"$ be the dwell of length $overline(T)$ from $overline(sigma)$
            with the factor $overline(Z)$. Then
            $sum_(i=1)^N integral_0^(T_i) h(sigma_i) dif t
            <= N integral_0^(overline(T)) h(sigma_"env") dif t$.""",
        ),
        proof(
            'The restriction of $sigma_"env"$ to $[0, T_i]$ is a dwell of length $T_i$.',
            f'{n.name("ordering")} with $f_1 = f_2 = f$ and $sigma_"eq" = 0$ gives',
            '$sigma_i <= sigma_"env"$ on $[0, T_i]$, and both have values in',
            f"$[0, overline(sigma)]$ by {n.name('basics')}(ii). Hence",
            end=False,
        ),
        tb.equation(
            'integral_0^(T_i) h(sigma_i) dif t <= integral_0^(T_i) h(sigma_"env") dif t <= '
            'integral_0^(overline(T)) h(sigma_"env") dif t'
        ),
        closing(
            "where the second inequality holds because $h >= 0$. Summing over the $N$",
            "dwells gives the claim.",
        ),
        text(
            "*Remark.*",
            "With $h$ the damage rate this is the bounding cycle used for operation that is",
            "not steady: dwells of different lengths between outages, at one temperature, are",
            "bounded by the dwell with the largest start stress, follow-up factor and length.",
        ),
    ]


def _hardening(n: Numbered) -> list:
    return [
        n.heading("hardening"),
        n.statement(
            "hardening",
            """Let $E > 0$, $0 < Z_1 <= Z_2$ and $sigma_0 >= 0$. Suppose that for every strain
            $e > epsilon_0$ the rate $F(s, e)$ is non-decreasing in the stress $s$ with
            $F(0, e) = 0$, and that for every stress $s >= 0$ it is non-increasing in $e$ on
            $(epsilon_0, oo)$. Let $epsilon_1$ and $epsilon_2$ be dwells with strain hardening
            for $Z_1$ and $Z_2$, and $sigma_i = sigma_0 - (E\\/Z_i) epsilon_i$.""",
            "(i) $sigma_i (t) >= 0$ on $[0, T]$.",
            "(ii) $epsilon_1 <= epsilon_2$ and $sigma_1 <= sigma_2$ on $[0, T]$.",
            """(iii) *Ductility independent of rate.* If $g = 1 \\/ epsilon_f$ is a
            continuous, non-negative, non-decreasing function of stress on $[0, sigma_0]$,
            the damage of the dwell is
            $integral_0^(epsilon_i (T)) g(sigma_0 - (E\\/Z_i) x) dif x$ and is non-decreasing
            in $Z$.""",
            """(iv) *Separable hardening.* Let $F(s, e) = a(s) \\/ c(e)$ with $sigma_0 > 0$,
            where $a$ is differentiable and non-decreasing, $a(0) = 0$, $a > 0$ and
            $a' \\/ a$ is non-increasing on $(0, oo)$; and $c$ is continuous and
            non-decreasing on $[epsilon_0, oo)$, positive and differentiable with
            $c' \\/ c$ non-increasing on $(epsilon_0, oo)$. If $sigma_1 > 0$ on $[0, T]$, then
            the creep rate of the first dwell is at most that of the second at every
            $t in (0, T]$. So is any damage rate that is non-decreasing in both the creep rate
            and the stress, and so is its integral over the dwell when both integrals
            exist.""",
        ),
        text(
            "*Remark.*",
            "Power laws $a = A sigma^n$ and $c = e^m$ satisfy (iv), and $c(epsilon_0) = 0$ is",
            "allowed, so primary creep restarted at the start of the dwell is covered. The",
            "SMDE damage rate is non-decreasing in creep rate and stress when $n_1 <= 1$ and",
            "$m_1 >= 0$, with or without shelves.",
        ),
        text(
            "**A counterexample without separability.** The conclusion of (iv) fails for a",
            "general hardening law, even one that satisfies the hypotheses of (i) and (ii).",
            "Take $E = sigma_0 = T = 1$ and $epsilon_0 = 0$. Let the creep rate be 1 for",
            "$sigma > 0.8$ and $1\\/2$ for $0 < sigma <= 0.8$, and let creep stop once the",
            "creep strain reaches $1\\/2$. Let the ductility be $max(1, 2 dot(epsilon))$, so",
            "that the damage rate is $1\\/2$ whenever the material creeps. With $Z = 1$ the",
            "material creeps for a time 0.8 and the damage is 0.4. With $Z = 2$ it creeps for",
            "0.6 and the damage is 0.3. With no relaxation it creeps for 0.5 and the damage",
            "is 0.25. More follow-up gives less damage, because the dwell with the higher",
            "stress uses up its creep capacity sooner. The statement checker reproduces the",
            "first two values in exact arithmetic.",
        ),
        proof(
            "Write $e_i = epsilon_0 + epsilon_i$ and",
            "$r_i (t) = F(sigma_i (t), e_i (t))$ for the creep rate. For $t in (0, T]$,",
            "$epsilon_i (t) > 0$ and so $e_i (t) > epsilon_0$.",
            f"(i) Drop the index. In {n.name('comparison')} take $u = epsilon$ and $v$ the",
            "constant $Z sigma_0 \\/ E$, the strain at which the stress is zero. Then",
            "$u(0) = 0 <= v$. At an instant when $epsilon > Z sigma_0 \\/ E$ the stress is",
            "negative, so $F(sigma, e) <= F(0, e) = 0$ and $D^+ epsilon <= 0$. Hence",
            "$epsilon <= Z sigma_0 \\/ E$, which is $sigma >= 0$.",
        ),
        text(
            f"(ii) In {n.name('comparison')} take $u = epsilon_1$ and $v = epsilon_2$; both",
            "start at zero. At an instant $t in (0, T)$ when $epsilon_1 > epsilon_2$,",
            "$sigma_1 = sigma_0 - (E\\/Z_1) epsilon_1 < sigma_0 - (E\\/Z_1) epsilon_2 <=",
            "sigma_0 - (E\\/Z_2) epsilon_2 = sigma_2$, and therefore",
            "$F(sigma_1, e_1) <= F(sigma_2, e_1) <= F(sigma_2, e_2)$: the first step because",
            "$F$ is non-decreasing in stress, the second because $sigma_2 >= 0$ by (i),",
            "$e_2 < e_1$ and $F$ is non-increasing in strain. So",
            "$D^+ epsilon_1 <= D^+ epsilon_2$ there, and $epsilon_1 <= epsilon_2$ on",
            "$[0, T]$. For the stresses take $u = sigma_1$ and $v = sigma_2$ in",
            f"{n.name('comparison')}; both start at $sigma_0$, and",
            "$D^+ sigma_i = -(E\\/Z_i) r_i$. At an instant when $sigma_1 > sigma_2$,",
            "$F(sigma_1, e_1) >= F(sigma_2, e_1) >= F(sigma_2, e_2)$, now because",
            "$e_1 <= e_2$, and $F(sigma_1, e_1) >= F(0, e_1) = 0$ because",
            "$sigma_1 > sigma_2 >= 0$. With $E\\/Z_1 >= E\\/Z_2 > 0$ this gives",
            "$D^+ sigma_1 <= D^+ sigma_2$, and so $sigma_1 <= sigma_2$ on $[0, T]$. $square$",
        ),
        text(
            "(iii) Drop the index. The damage is $integral_0^T g(sigma(t)) r(t) dif t$. The",
            "proof given here assumes in addition that $r$ is continuous on $(0, T)$. Extend",
            "$g$ by constants outside $[0, sigma_0]$ and let",
            "$K(x) = integral_0^x g(sigma_0 - (E\\/Z) y) dif y$, so that",
            "$K'(x) = g(sigma_0 - (E\\/Z) x)$. By the chain rule the continuous function",
            "$t |-> K(epsilon(t))$ has the right derivative $g(sigma(t)) r(t)$ on $(0, T)$.",
            f"For $0 < delta < tau < T$, {n.name('calculus')}(ii) on $[delta, tau]$ gives",
            "$K(epsilon(tau)) - K(epsilon(delta)) = integral_delta^tau g(sigma) r dif t$,",
            "and in the same way $epsilon(tau) - epsilon(delta) = integral_delta^tau r dif t$.",
            "By (i), $r >= 0$, so $r$ is integrable on $(0, T)$ with integral at most",
            "$epsilon(T)$, and $g(sigma) r$ is integrable because $g$ is bounded. Letting",
            "$delta -> 0$ and $tau -> T$, the damage is",
            "$K(epsilon(T)) = integral_0^(epsilon(T)) g(sigma_0 - (E\\/Z) x) dif x$. For the",
            "two dwells, $epsilon_1 (T) <= epsilon_2 (T)$ by (ii). For",
            "$0 <= x <= epsilon_1 (T)$ both $sigma_0 - (E\\/Z_1) x$ and",
            "$sigma_0 - (E\\/Z_2) x$ lie in $[0, sigma_0]$ and the first is the smaller, so",
            "$g$ is no larger at the first. Since $g >= 0$, extending the range of",
            "integration to $epsilon_2 (T)$ can only add. Hence the damage of the first dwell",
            "is at most that of the second. The Lean proof does not need the continuity of",
            "$r$: it uses Mathlib's theorem for functions with an integrable right",
            "derivative. $square$",
        ),
        text(
            "(iv) This $F$ satisfies the hypotheses of (i) and (ii): it is non-decreasing in",
            "stress, zero at zero stress, and for $s >= 0$ non-increasing in strain because",
            "$a(s) >= 0$ and $c$ is non-decreasing. So $sigma_2 >= sigma_1 > 0$ and",
            "$e_2 >= e_1$ on $[0, T]$. Let $w_i (t) = c(e_i (t)) \\/ a(sigma_i (t))$ on",
            "$[0, T]$. It is continuous, since $c$ is continuous on $[epsilon_0, oo)$ and",
            "$a(sigma_i) > 0$, and $w_1 (0) = w_2 (0) = c(epsilon_0) \\/ a(sigma_0)$. For",
            "$t in (0, T]$, $w_i = 1 \\/ r_i > 0$. For $t in (0, T)$ the chain rule, with",
            "$D^+ e_i = r_i$ and $D^+ sigma_i = -(E\\/Z_i) r_i$, gives",
        ),
        tb.equation(
            "D^+ w_i = (c'(e_i) r_i)/(a(sigma_i)) + E/Z_i (c(e_i) a'(sigma_i) r_i)/(a(sigma_i)^2) "
            "= (c'(e_i))/(c(e_i)) + E/Z_i (a'(sigma_i))/(a(sigma_i))"
        ),
        text(
            "using $r_i = a(sigma_i) \\/ c(e_i)$. Now $c' \\/ c$ is non-increasing and",
            "$e_2 >= e_1$; $a' \\/ a$ is non-increasing and non-negative and",
            "$sigma_2 >= sigma_1$; and $E\\/Z_2 <= E\\/Z_1$. So $D^+ w_2 <= D^+ w_1$ at every",
            f"$t in (0, T)$. {n.name('comparison')} with $u = w_2$ and $v = w_1$ gives",
            "$w_2 <= w_1$ on $[0, T]$, that is $r_1 <= r_2$ on $(0, T]$. The reciprocal is",
            "used because it stays finite at $t = 0$ when $c(epsilon_0) = 0$, where the rate",
            "itself is infinite. With $sigma_1 <= sigma_2$, any function that is",
            "non-decreasing in creep rate and stress is no larger for the first dwell at",
            "every instant, and so is its integral. $square$",
        ),
        text(
            "*The counterexample.* The rate $F$ of the counterexample is zero for",
            "$sigma <= 0$ and for creep strain of $1\\/2$ or more; otherwise it is $1\\/2$ for",
            "$sigma <= 0.8$ and 1 above. It is non-decreasing in stress, zero at zero stress",
            "and non-increasing in strain, so (i) and (ii) apply to it. With $Z = 1$ the",
            "stress is $1 - epsilon$: the rate is 1 until $epsilon = 0.2$ at $t = 0.2$, then",
            "$1\\/2$ until $epsilon = 0.5$ at $t = 0.8$, then zero. With $Z = 2$ the stress",
            "is $1 - epsilon \\/ 2$: the rate is 1 until $epsilon = 0.4$ at $t = 0.4$, then",
            "$1\\/2$ until $epsilon = 0.5$ at $t = 0.6$. With no relaxation the rate is 1",
            "until $t = 0.5$. The damage rate $dot(epsilon) \\/ max(1, 2 dot(epsilon))$ equals",
            "$1\\/2$ at both rates, so the damages are 0.4, 0.3 and 0.25.",
        ),
    ]


def _proportional(n: Numbered) -> list:
    return [
        n.heading("proportional"),
        n.statement(
            "proportional",
            """Let $E > 0$, let $f$ be continuous and non-decreasing with $f(0) = 0$, let
            $sigma_0 >= 0$, and let $sigma_1$ and $sigma_2$ be the dwells of length $T$ from
            $sigma_0$ with constant follow-up factors $0 < Z_1 <= Z_2$. Suppose that
            $s |-> 1 \\/ epsilon_f (f(s), s)$ is continuous and non-negative on
            $[sigma_1 (T), sigma_0]$. Then the damages of the two dwells satisfy
            $d_c (Z_2) \\/ Z_2 <= d_c (Z_1) \\/ Z_1$.""",
        ),
        proof(
            f"By {n.name('follow-up')}(i), $sigma_1 (T) <= sigma_2 (T)$, so",
            "$G = 1 \\/ epsilon_f$ is continuous and non-negative on",
            f"$[sigma_2 (T), sigma_0]$ as well. {n.name('stress-integral')}(i) for each dwell",
            "gives",
            end=False,
        ),
        tb.equation(
            "(d_c (Z_2))/Z_2 = 1/E integral_(sigma_2 (T))^(sigma_0) G(s) dif s <= "
            "1/E integral_(sigma_1 (T))^(sigma_0) G(s) dif s = (d_c (Z_1))/Z_1"
        ),
        closing("because $G >= 0$ and the second range of integration contains the first."),
        text(
            "*Remark.*",
            "The bound holds whatever the ductility law, as long as its reciprocal is",
            "continuous and non-negative. The result needs a constant factor, no primary load",
            "and no",
            f"hardening; {n.study('study-follow-up')} shows by how much it can fail when",
            "primary creep restarts.",
        ),
    ]


def _conversion(n: Numbered) -> list:
    return [
        n.heading("conversion"),
        n.statement(
            "conversion",
            """Let $sigma$ be a dwell with a primary load, with $f$ continuous and
            non-decreasing, $f(sigma_"ss") >= 0$ and $sigma_"ss" < sigma_0$. For
            $t in (0, T]$ with $sigma(t) < sigma_0$ let
            $Z_"tot" (t) = E epsilon_c (t) \\/ (sigma_0 - sigma(t))$, the follow-up factor
            defined on the whole creep strain. Then @eq:conv holds.""",
        ),
        proof(
            f"By {n.name('primary')}(iii),",
            '$epsilon_c (t) = f(sigma_"ss") t + (Z_s\\/E)(sigma_0 - sigma(t))$. Multiplying',
            "by $E \\/ (sigma_0 - sigma(t))$, which is positive, gives the equality in",
            f'@eq:conv. By {n.name("primary")}(i), $sigma(t) >= sigma_"ss"$, so',
            '$0 < sigma_0 - sigma(t) <= sigma_0 - sigma_"ss"$, and $f(sigma_"ss") t >= 0$;',
            'this gives the inequality. If $f(sigma_0) > f(sigma_"ss")$ then',
            "$D^+ sigma(0) < 0$, and since $sigma$ is non-increasing, $sigma(t) < sigma_0$",
            "for every $t > 0$.",
        ),
        text(
            "*Remark.*",
            "R5 has both definitions: the factor on the accumulated creep strain, and the",
            "factor after the steady-state creep strain has been subtracted",
            "[@ainsworthkim2020]. For the model @eq:floor, @eq:conv converts one into the",
            "other. Using a value of the first where $Z_s$ is meant over-estimates the damage",
            f"({n.name('primary')}(iv)); the opposite mistake under-estimates it.",
        ),
    ]
