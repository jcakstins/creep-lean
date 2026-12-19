"""Appendix A: the proofs in full, in ordinary mathematics.

One subsection for each numbered result, in the order of the text. They are written to be
checked by a reader who does not open Lean: each uses only the results before it, and says
so where the Lean proof takes a different route or needs less.
"""

from __future__ import annotations

import tabard as tb

from context import Context
from numbered import Numbered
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
        _clock,
        _master_curve,
        _worst_case,
        _shelves,
        _constraint,
    )
    assert len(parts) == len(list(n)), "one proof for each numbered result"
    blocks = [
        "## Appendix A. Proofs in full {#app:proofs}",
        text(
            "The proofs below are complete and use only the results that come before them.",
            "Appendix B gives, for each, the Lean statements that were machine-checked.",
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
    return blocks


def _heading(n: Numbered, key: str) -> str:
    return f"### A.{n.number(key)} Proof of {n.name(key)} {{#{n.anchor(key)}}}"


def _comparison(n: Numbered) -> list:
    return [
        _heading(n, "comparison"),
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
    ]


def _calculus(n: Numbered) -> list:
    return [
        _heading(n, "calculus"),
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
        _heading(n, "basics"),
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
    ]


def _ordering(n: Numbered) -> list:
    return [
        _heading(n, "ordering"),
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
    ]


def _follow_up(n: Numbered) -> list:
    return [
        _heading(n, "follow-up"),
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
    ]


def _primary(n: Numbered) -> list:
    return [
        _heading(n, "primary"),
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
    ]


def _stress_integral(n: Numbered) -> list:
    return [
        _heading(n, "stress-integral"),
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
    ]


def _direction(n: Numbered) -> list:
    return [
        _heading(n, "direction"),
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
    ]


def _bounding_cycle(n: Numbered) -> list:
    return [
        _heading(n, "bounding-cycle"),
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
    ]


def _hardening(n: Numbered) -> list:
    return [
        _heading(n, "hardening"),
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
        _heading(n, "proportional"),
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
    ]


def _conversion(n: Numbered) -> list:
    return [
        _heading(n, "conversion"),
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
    ]


def _clock(n: Numbered) -> list:
    return [
        _heading(n, "clock"),
        proof(
            "(i) Let $lambda = k_1 \\/ k_2$, so that $0 < lambda <= 1$, and",
            "$v(t) = sigma_2 (lambda t)$ on $[0, T]$. Then $v$ is continuous,",
            "$v(0) = sigma_0$, and",
            "$D^+ v(t) = lambda D^+ sigma_2 (lambda t) = -(E\\/Z) k_1 phi(v(t))$ on $[0, T)$.",
            f"So $v$ is a dwell for the law $k_1 phi$, and $v = sigma_1$ by {n.name('basics')}(i).",
            "Substituting $u = lambda t$,",
            end=False,
        ),
        tb.equation(
            "k_1 integral_0^T g(sigma_1 (t)) dif t "
            "= k_2 integral_0^(lambda T) g(sigma_2 (u)) dif u "
            "<= k_2 integral_0^T g(sigma_2 (u)) dif u"
        ),
        closing(
            "because $g(sigma_2) >= 0$: the stress stays in",
            f'$[sigma_"eq", sigma_0]$ by {n.name("basics")}(ii).',
        ),
        text(
            "(ii) With the ductility $e(sigma)$ the damage for the law $k f$ is",
            "$k integral_0^T g(sigma) dif t$ with $g = f\\/e$. Without a primary load take",
            '$phi = f$ and $sigma_"eq" = 0$: on $[0, sigma_0]$ both $f$ and $1\\/e$ are',
            "non-negative and non-decreasing, and so is $g$. With a primary load the stress",
            'is a dwell for the law $k phi$ with $phi = f - f(sigma_"ss")$ and',
            '$sigma_"eq" = sigma_"ss"$, while the damage uses the full rate $k f$. On',
            '$[sigma_"ss", sigma_0]$, $f >= f(sigma_"ss") >= 0$, so $g$ is again',
            "non-negative and non-decreasing. Apply (i). $square$",
        ),
        text(
            "(iii) @eq:norton depends on $A$ and $t$ only through the product $A t$, so",
            f"$sigma(t) = S(A t)$. By {n.name('direction')}(i) the damage rate is",
            "$(A^(1-n_1) \\/ C) sigma^p$, and the substitution $u = A t$ gives",
            "$d_c = (A^(1-n_1) \\/ C) integral_0^T S(A t)^p dif t =",
            "(A^(-n_1) \\/ C) integral_0^(A T) S(u)^p dif u$, which is @eq:clock. $S^p$ is",
            "continuous, so the product rule gives",
        ),
        tb.equation(
            "(partial d_c)/(partial A) = -n_1/A d_c + (A^(-n_1))/C T S(A T)^p = "
            "(T D(sigma_T) - n_1 d_c)/A"
        ),
        text(
            "since $(A^(-n_1) \\/ C) S(A T)^p = D(sigma_T) \\/ A$. (iv) If $n_1 <= 0$ both",
            "terms of the numerator are non-negative, so the derivative is non-negative for",
            "every $A > 0$. $square$",
        ),
    ]


def _master_curve(n: Numbered) -> list:
    return [
        _heading(n, "master-curve"),
        proof(
            "Substituting $s = sigma_0 r$ in @eq:e1 with",
            "$1 \\/ epsilon_f = s^(q-1) \\/ (C A^(n_1))$ gives",
            "$d_c = Z sigma_0^q \\/ (E C A^(n_1)) integral_x^1 r^(q-1) dif r$. By @eq:norton",
            "at $t = T$, $x^(1-n) = 1 + (n - 1)(E A\\/Z) sigma_0^(n-1) T$. With",
            "$X = (x^(1-n) - 1) \\/ (n - 1)$ this is",
            '$A = X Z \\/ (E T sigma_0^(n-1)) = X dot(epsilon)_"ref" sigma_0^(-n)$, so',
            '$A^(n_1) = X^(n_1) dot(epsilon)_"ref"^(n_1) sigma_0^(-n n_1)$. Since',
            "$q + n n_1 = 1 + m_1$,",
            end=False,
        ),
        tb.equation(
            'd_c = (Z sigma_0)/E (sigma_0^(m_1))/(C dot(epsilon)_"ref"^(n_1)) X^(-n_1) '
            'integral_x^1 r^(q-1) dif r = d_"ref" Phi(x)'
        ),
        closing(
            'because $epsilon_f (dot(epsilon)_"ref", sigma_0) =',
            'C dot(epsilon)_"ref"^(n_1) sigma_0^(-m_1)$. For $n_1 = m_1 = 0$, $q = 1$ and',
            "$Phi(x) = 1 - x$.",
        ),
    ]


def _worst_case(n: Numbered) -> list:
    return [
        _heading(n, "worst-case"),
        proof(
            "Let $k = (n - 1)(E\\/Z) sigma_0^(n-1)$, so that",
            "$S(u) = sigma_0 (1 + k u)^(-1\\/(n-1))$",
            "in @eq:clock, and let $b = p \\/ (n - 1)$, $y = 1 + k A T$ and",
            "$J(y) = integral_1^y s^(-b) dif s$. By @eq:norton, $x = y^(-1\\/(n-1))$: as $A$",
            "runs over $(0, oo)$, $y$ increases over $(1, oo)$ and $x$ decreases over",
            "$(0, 1)$. Substituting $s = 1 + k u$ in @eq:clock,",
            "$d_c = K A^(-n_1) J(y)$ with $K = sigma_0^p \\/ (k C) > 0$, and since",
            "$partial y \\/ partial A = k T$,",
            end=False,
        ),
        tb.equation(
            "(partial d_c)/(partial A) = K A^(-n_1 - 1) g(y), quad g(y) = (y - 1) y^(-b) - n_1 J(y)"
        ),
        text(
            "Differentiating, $g'(y) = y^(-b-1) [(1 - n_1) y - b (y - 1)] =",
            "y^(-b-1) [(1 - n_1) - c (y - 1)]$ with $c = b - 1 + n_1 =",
            "(1 + m_1 - n_1) \\/ (n - 1)$. Since $(1 - b) J(y) = y^(1-b) - 1$, also",
            "$g(y) = 1 - y^(-b) - c J(y)$.",
        ),
        text(
            "(i) to (iii). Here $0 < n_1 < 1$ and $m_1 >= 0$, so $c > 0$ and $b > 0$. Then",
            "$g(1) = 0$, and $g$ is strictly increasing on $[1, y_m]$ and strictly decreasing",
            "on $[y_m, oo)$, where $y_m = 1 + (1 - n_1) \\/ c$. In particular $g > 0$ on",
            "$(1, y_m]$. As $y -> oo$: if $b <= 1$ then $J(y) >= ln y -> oo$ and",
            "$g(y) -> -oo$; if $b > 1$ then $J(y) -> 1 \\/ (b - 1)$ and",
            "$g(y) -> 1 - c \\/ (b - 1) = -n_1 \\/ (b - 1) < 0$. So $g$ has exactly one zero",
            "$y^*$ in $(1, oo)$, with $g > 0$ before it and $g < 0$ after it. The damage is",
            "therefore strictly increasing in $A$ up to the value $A^*$ at which",
            "$1 + k A^* T = y^*$ and strictly decreasing beyond, and $A$ gives the most damage",
            "exactly when $y = y^*$, that is when $x = x^*$ with $x^* = (y^*)^(-1\\/(n-1))$.",
            "The function $g$ involves only $b$, $c$ and $n_1$, so $y^*$ and $x^*$ depend",
            f"only on the exponents. By {n.name('master-curve')} the damage is",
            '$d_"ref" Phi(x)$, and $d_"ref"$ does not involve $A$; so',
            '$d_c <= d_"ref" Phi(x^*)$ with equality exactly when $x = x^*$. To write',
            "$g(y) = 0$ in terms of $x$, substitute $s = r^(1-n)$ in $J$:",
            "$J(y) = (n - 1) integral_x^1 r^(p-n) dif r = (n - 1) integral_x^1 r^(q-1) dif r$,",
            "and $(y - 1) y^(-b) = (x^(1-n) - 1) x^p = x^q (1 - x^(n-1))$, because",
            "$p - n = q - 1$. So $g(y) = 0$ is @eq:root, and its solution in $(0, 1)$ is",
            "unique because $y^*$ is. $square$",
        ),
        text(
            "(iv) Here $0 < n_1 < 1 + m_1$, so $c > 0$, while $b$ may have either sign. The",
            "derivative has the sign of $g(y)$ with $y = 1 + k A T$, which grows without",
            "bound with $T$. If $b > 1$ or $0 < b <= 1$, the limits above show that $g(y)$ is",
            "negative for all large $y$. If $b <= 0$ then $y^(-b) >= 1$, so",
            "$g(y) = 1 - y^(-b) - c J(y) < 0$ for every $y > 1$. $square$",
        ),
    ]


def _shelves(n: Numbered) -> list:
    return [
        _heading(n, "shelves"),
        proof(
            "The stress history is @eq:norton whatever the ductility. Write $P$ for the",
            "ductility @eq:smde along it, which is positive. (i) The R5 form is",
            "$max(P, min(epsilon_L, C_2 sigma^(-m_2))) >= P$, so its damage rate is at most",
            "$f\\/P$ at every instant; integrate.",
            "(ii) The shelved form is $max(epsilon_L, min(epsilon_U, P))$. It is at least",
            "$epsilon_L$, so the damage is at most the creep strain of the dwell over",
            "$epsilon_L$, and the creep strain is $Z (sigma_0 - sigma_T) \\/ E$ by",
            f"{n.name('basics')}(iii). It is also at least $min(epsilon_U, P)$, so its",
            "reciprocal is at most $max(1 \\/ epsilon_U, 1\\/P) <= 1 \\/ epsilon_U + 1\\/P$,",
            "and the damage is at most $d_c$ plus the creep strain over $epsilon_U$.",
            '(iii) In (ii), $sigma_T >= 0$ and $d_c <= kappa d_"ref"$ by',
            f"{n.name('worst-case')}(iii).",
            '(iv) By @eq:ref, $d_"ref" = Z sigma_0 \\/ (E rho epsilon_L)$. Dividing both',
            "terms of @eq:bound by $Z sigma_0 \\/ (E epsilon_L)$, the second is the smaller",
            "exactly when $kappa \\/ rho + epsilon_L \\/ epsilon_U < 1$, which is @eq:useful.",
            "The same division shows that the bound is the lower-shelf estimate times",
            "$min(1, kappa \\/ rho + epsilon_L \\/ epsilon_U)$.",
        ),
    ]


def _constraint(n: Numbered) -> list:
    return [
        _heading(n, "constraint"),
        proof(
            "(i) Along the dwell the stress is @eq:norton whatever the ductility, and",
            "$1 \\/ epsilon_f = s^(q-1) e^(a sigma_0 \\/ s) \\/ (C A^(n_1))$ at the stress $s$.",
            "Substituting $u = A t$ in the damage integral as in the proof of",
            f"{n.name('clock')}(iii) gives @eq:clock with the integrand multiplied by",
            "$exp(a sigma_0 \\/ S(u))$. The integrand of @eq:e1 is continuous and positive on",
            "$[sigma_T, sigma_0]$, so @eq:e1 holds, and with $s = sigma_0 r$",
            end=False,
        ),
        tb.equation(
            "d_c = (Z sigma_0^q)/(E C A^(n_1)) J(x), quad "
            "J(x) = integral_x^1 r^(q-1) e^(a\\/r) dif r"
        ),
        text(
            f"From here the proof of {n.name('master-curve')} applies word for word, with",
            "$e^(a\\/r) = e^a e^(a (1\\/r - 1))$: the factor $e^a$ joins the reference damage,",
            "because the ductility @eq:held at the reference rate and the start stress is",
            '$C dot(epsilon)_"ref"^(n_1) sigma_0^(-m_1) e^(-a)$. This is @eq:heldcurve.',
            "$square$",
        ),
        text(
            "(ii) Let $K = Z sigma_0^q \\/ (E C) > 0$, so that $d_c = K A^(-n_1) J(x)$, where",
            "$x = (1 + (n - 1)(E\\/Z) sigma_0^(n-1) A T)^(-1\\/(n-1))$ decreases from 1 towards 0",
            "as $A$ runs over $(0, oo)$. Differentiating,",
            "$partial x \\/ partial A = -x (1 - x^(n-1)) \\/ ((n - 1) A)$, and",
            "$J'(x) = -x^(q-1) e^(a\\/x)$, so",
        ),
        tb.equation(
            "(partial d_c)/(partial A) = (K A^(-n_1 - 1))/(n - 1) g(x), quad "
            "g(x) = x^q e^(a\\/x) (1 - x^(n-1)) - n_1 (n - 1) J(x)"
        ),
        text(
            "Now $g(1) = 0$. Differentiating $g$ and collecting terms, with",
            "$q = 1 + m_1 - n n_1$,",
        ),
        tb.equation(
            "g'(x) = x^(q-2) e^(a\\/x) h(x), quad "
            "h(x) = (1 - x^(n-1)) [(1 + m_1 - n_1) x - a] - (n - 1)(1 - n_1) x^n"
        ),
        closing(
            "Let $0 < x < 1$. Then $1 - x^(n-1) > 0$. The bracket is not positive: if",
            "$1 + m_1 - n_1 > 0$ it is below $(1 + m_1 - n_1) - a <= 0$, and otherwise both of",
            "its terms are at most zero, because $a >= 0$. The last term of $h$ is negative,",
            "because $n > 1$ and $n_1 < 1$. So $h < 0$ and $g' < 0$ on $(0, 1)$, and since",
            "$g(1) = 0$, $g > 0$ on $(0, 1)$. The derivative of the damage with respect to $A$",
            "is therefore positive for every $A > 0$. For $a = 0$ the same $h$ gives",
            f"{n.name('worst-case')}: $h(x) \\/ x$ then falls from $1 + m_1 - n_1 > 0$ to a",
            "negative value, so $g'$ changes sign once, which is where that proof starts in",
            "the variable $y = x^(1-n)$. The Lean proof of (ii) takes a route",
            "without derivatives: it writes the damage as an integral over a fixed interval",
            "of an integrand that is strictly increasing in $A$.",
        ),
        closing(
            "(iii) By (i), $d_c = (C A^(n_1))^(-1) integral_0^(A T) G(u) dif u$ with",
            "$G(u) = S(u)^p exp(a sigma_0 \\/ S(u)) > 0$. As $u -> oo$, $S(u)$ decreases to",
            "zero, and $r^p e^(a sigma_0 \\/ r) -> oo$ as $r$ decreases to zero because",
            "$a sigma_0 > 0$; so $G(u) -> oo$. Given $M$, let $M' = |M| + 1$, choose $U_0$ with",
            "$G(u) >= 2 C M' \\/ T$ for $u >= U_0$, and let $A >= max(1, 2 U_0 \\/ T)$. Then",
            "$integral_0^(A T) G >= integral_(A T \\/ 2)^(A T) G >= A C M'$, so",
            "$d_c >= A^(1 - n_1) M' >= M' > M$, because $A >= 1$ and $n_1 <= 1$.",
        ),
    ]
