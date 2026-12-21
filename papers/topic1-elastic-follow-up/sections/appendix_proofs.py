"""Appendix A: the setting results in a line or two each, and the proofs of the results the
paper leads with, in ordinary mathematics.

The setting results are known or are short consequences of what is known, so each gets its
statement, a citation or the idea of its proof, and its Lean statements. The proofs of the
lead results are complete and are written to be checked by a reader who does not open Lean;
where the Lean proof takes a different route, the text says so.
"""

from __future__ import annotations

import tabard as tb

from context import Context
from numbered import Numbered
from wording import closing, proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    proofs = (
        _master_curve,
        _clock,
        _worst_case,
        _shelves,
        _conservative_law,
        _constraint,
        _follow_up,
    )
    proved = {"master-curve", "clock", "worst-case", "shelves", "conservative-law"} | {
        "constraint",
        "direction",
        "proportional",
    }
    assert proved == {result.key for result in n.findings()}, "one proof for each lead result"
    blocks = [
        "## Appendix A. Setting results and proofs {#app:proofs}",
        text(
            "Conventions: functions are real-valued; $D^+ g(t)$ is the limit of",
            "$(g(t + h) - g(t)) \\/ h$ as $h$ decreases to zero; non-decreasing and",
            "non-increasing are meant in the weak sense; $E > 0$ and follow-up factors are",
            "positive. The mark $square$ ends a proof. The proofs come in the order in which",
            "they depend on each other.",
        ),
        *_setting(n),
    ]
    for part in proofs:
        blocks += part(n)
    return blocks


def _heading(n: Numbered, number: int, *keys: str) -> str:
    names = " and ".join(n.name(key) for key in keys)
    return f"### A.{number} Proof of {names} {{#{n.anchor(keys[0])}}}"


def _setting(n: Numbered) -> list:
    assert len(n.setting()) == 8, "the list below has eight setting results"
    return [
        "### A.1 Setting results {#app:setting}",
        text(
            "These are known, or follow in a few lines from what is known. They are listed",
            "because the proofs below use them and because each is a Lean statement with",
            "exact hypotheses. Their proofs in ordinary mathematics are comparison arguments",
            "and changes of variable, and are not repeated here.",
        ),
        n.brief(
            "comparison",
            """If $u$ and $v$ are continuous on $[a, b]$ with right derivatives inside it,
            $u(a) <= v(a)$, and $D^+ u <= D^+ v$ wherever $u > v$, then $u <= v$ on
            $[a, b]$. Classical [@walter1998]; no Lipschitz condition is needed.""",
        ),
        n.brief(
            "basics",
            """Let $f$ be non-decreasing. (i) Two dwells from the same start stress
            coincide. (ii) If $f(sigma_"eq") = 0$ and $sigma_"eq" <= sigma_0$, a dwell is
            non-increasing and stays in $[sigma_"eq", sigma_0]$. (iii) For a constant $Z$
            and a continuous $f$, the creep strain is
            $epsilon_c (t) = (Z\\/E) (sigma_0 - sigma(t))$, the relation that R5 uses
            [@ainsworth2006]. (iv) For Norton creep with $n > 1$ and $sigma_0 > 0$ the
            dwell is @eq:norton.""",
        ),
        n.brief(
            "ordering",
            f"""Of two dwells of the same length, the one with the smaller follow-up factor
            at every instant, the lower start stress and the faster creep law has the lower
            stress throughout: if $Z_1 <= Z_2$, $sigma_(0 1) <= sigma_(0 2)$, $f_1$ is
            non-decreasing with a zero at or below $sigma_(0 1)$, and $f_2 <= f_1$ along
            the second history, then $sigma_1 <= sigma_2$. This is
            {n.name("comparison")} applied to the two histories.""",
        ),
        n.brief(
            "follow-up",
            """Let $f(0) = 0$ and $sigma_0 >= 0$. For constant factors $Z_1 <= Z_2$,
            $sigma_1 <= sigma_2$ throughout and
            $integral_0^T h(sigma_1) dif t <= integral_0^T h(sigma_2) dif t$ for every $h$
            that is non-decreasing on $[0, sigma_0]$: the creep strain ($h = f$), and the
            creep damage ($h = D$) if the damage rate does not fall with stress. A factor
            that varies between two values gives a stress, and integrals, between those of
            the two constant factors. Every such integral is at most $T h(sigma_0)$, its
            value without relaxation. This is the published guidance [@ainsworth2006] as a
            statement for one point; for the structure see [@ainsworth1977].""",
        ),
        n.brief(
            "primary",
            """For a dwell with a primary load, @eq:floor, with $sigma_"ss" <= sigma_0$: the
            stress is non-increasing, stays in $[sigma_"ss", sigma_0]$, and tends to
            $sigma_"ss"$ in a dwell without end if $f$ is strictly increasing. For
            continuous $f$ the creep strain is
            $f(sigma_"ss") t + (Z_s\\/E) (sigma_0 - sigma(t))$, as in
            [@hughes2019, Eq. 10]; dividing by $(sigma_0 - sigma) \\/ E$ converts between
            $Z_s$ and a factor defined on the whole creep strain. Stress, creep strain and
            (if $D$ is non-decreasing) damage are non-decreasing in $Z_s$, and the stress
            is non-decreasing in the primary stress and in the start stress. If
            $f(0) = 0$ and $sigma_"ss" >= 0$, relaxing the stress as if there were no
            primary load and then holding it at $sigma_"ss"$ under-estimates the stress,
            the creep strain and (if $D$ is non-decreasing) the damage.""",
        ),
        n.brief(
            "stress-integral",
            """For a constant $Z$, a continuous non-decreasing creep law with $f(0) = 0$
            and a ductility whose reciprocal is continuous along the dwell, the damage is
            @eq:e1; for Norton creep with $n > 1$ and the ductility @eq:smde it is
            @eq:closed. This is the damage increment of [@hales1994, Eq. 28] integrated
            along @eq:relax.""",
        ),
        n.brief(
            "bounding-cycle",
            f"""Let $f(0) = 0$. $N$ dwells with constant factors of at most $overline(Z)$,
            start stresses between zero and $overline(sigma)$ and lengths of at most
            $overline(T)$ accumulate at most $N$ times the damage of the one dwell with
            those three values, when the damage rate is non-decreasing and non-negative on
            $[0, overline(sigma)]$. This is {n.name("ordering")} applied to each dwell.""",
        ),
        n.brief(
            "hardening",
            f"""Let the creep rate $F(sigma, e)$ depend on the stress and on the creep
            strain $e$, so that the creep strain of the dwell satisfies
            $D^+ epsilon = F(sigma_0 - (E\\/Z) epsilon, epsilon_0 + epsilon)$, and let $F$ be
            non-decreasing in stress, zero at zero stress and non-increasing in creep
            strain. A larger constant $Z$ then gives at least as much creep strain and at
            least as high a stress at every instant. The damage is non-decreasing in $Z$ if
            the ductility depends on stress only and does not rise with it. With a
            ductility that depends on strain rate it is non-decreasing in $Z$ for a
            separable law $F = a(sigma) \\/ c(e)$ with $a' \\/ a$ and $c' \\/ c$
            non-increasing, which power laws satisfy, primary creep restarted included, and
            a damage rate that is non-decreasing in creep rate and in stress. The proofs
            are {n.name("comparison")} applied to the strains and, for the separable law,
            to the reciprocals of the creep rates, which stay finite at the start.""",
        ),
        text(
            "*A counterexample without separability.* Take $E = sigma_0 = T = 1$ and",
            "$epsilon_0 = 0$. Let the creep rate be 1 for $sigma > 0.8$ and $1\\/2$ for",
            "$0 < sigma <= 0.8$, let creep stop once the creep strain reaches $1\\/2$, and",
            "let the ductility be $max(1, 2 dot(epsilon))$, so that the damage rate is",
            "$1\\/2$ whenever the material creeps. With $Z = 1$ it creeps for a time 0.8 and",
            "the damage is 0.4; with $Z = 2$ for 0.6, damage 0.3; with no relaxation for",
            "0.5, damage 0.25. More follow-up gives less damage, because the dwell with the",
            "higher stress uses up its creep capacity sooner. The rule that a larger",
            "follow-up factor is conservative is therefore not a theorem for a general",
            "hardening law with a rate-dependent ductility.",
        ),
    ]


def _master_curve(n: Numbered) -> list:
    return [
        _heading(n, 2, "master-curve"),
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


def _clock(n: Numbered) -> list:
    return [
        _heading(n, 3, "clock"),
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
            "$sigma(t) = S(A t)$. The damage rate is $(A^(1-n_1) \\/ C) sigma^p$, and the",
            "substitution $u = A t$ gives",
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


def _worst_case(n: Numbered) -> list:
    return [
        _heading(n, 4, "worst-case"),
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
            "bound with $T$. If $b > 0$, the limits above show that $g(y)$ is negative for",
            "all large $y$. If $b <= 0$ then $y^(-b) >= 1$, so",
            "$g(y) = 1 - y^(-b) - c J(y) < 0$ for every $y > 1$. $square$",
        ),
    ]


def _shelves(n: Numbered) -> list:
    return [
        _heading(n, 5, "shelves"),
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
            "(iv) Let $rho$ be the left-hand side of @eq:useful. By @eq:ref,",
            '$d_"ref" = Z sigma_0 \\/ (E rho epsilon_L)$. Dividing both',
            "terms of @eq:bound by $Z sigma_0 \\/ (E epsilon_L)$, the second is the smaller",
            "exactly when $kappa \\/ rho + epsilon_L \\/ epsilon_U < 1$, which is @eq:useful.",
        ),
    ]


def _conservative_law(n: Numbered) -> list:
    return [
        _heading(n, 6, "conservative-law"),
        proof(
            f"(i) By {n.name('worst-case')}(ii) the damage rises strictly with $A$ up to",
            "$A^*$ and falls strictly beyond it, and $sigma_T$ falls strictly as $A$ rises",
            "(@eq:norton). On a band $[A_1, A_2]$ the largest damage is therefore at $A_2$",
            "exactly when $A_2 <= A^*$, that is when the fastest law leaves",
            "$sigma_T >= x^* sigma_0$, and at $A_1$ exactly when $A_1 >= A^*$.",
            f"(ii) is {n.name('clock')}(iv) and (ii).",
            "(iii) Let $p >= 0$ and $n_1 >= 1$. The damage rate $(A^(1-n_1) \\/ C) sigma^p$",
            "is non-decreasing in stress and the stress is non-increasing in time, so the",
            "damage rate is smallest at the end of the dwell and $T D(sigma_T) <= d_c$. By",
            "@eq:sens, $A partial d_c \\/ partial A <= (1 - n_1) d_c <= 0$ for every $A > 0$.",
            "For $n_1 = 1$ the damage rate is $sigma^(m_1) \\/ C$, which contains neither the",
            "creep rate nor $A$. For general laws $f_2 <= f_1$,",
            f"{n.name('ordering')} with equal follow-up factors and start stresses gives",
            "$sigma_1 <= sigma_2$ at every instant, hence $h(sigma_1) <= h(sigma_2)$ for a",
            "non-decreasing $h$; integrate.",
            "(iv) In @eq:closed the constants of the ductility appear only as $q$ and",
            "$C A^(n_1)$, and $sigma_T$, from @eq:norton, does not involve them.",
        ),
    ]


def _constraint(n: Numbered) -> list:
    return [
        _heading(n, 7, "constraint"),
        proof(
            "(i) Along the dwell the stress is @eq:norton whatever the ductility, and",
            "$1 \\/ epsilon_f = s^(q-1) e^(a sigma_0 \\/ s) \\/ (C A^(n_1))$ at the stress $s$.",
            "The integrand of @eq:e1 is continuous and positive on",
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
            "is therefore positive for every $A > 0$. The Lean proof of (ii) takes a route",
            "without derivatives: it writes the damage as an integral over a fixed interval",
            "of an integrand that is strictly increasing in $A$.",
        ),
        closing(
            "(iii) As in the proof of",
            f"{n.name('clock')}(iii), $d_c = (C A^(n_1))^(-1) integral_0^(A T) G(u) dif u$",
            "with $G(u) = S(u)^p exp(a sigma_0 \\/ S(u)) > 0$. As $u -> oo$, $S(u)$ decreases",
            "to zero, and $r^p e^(a sigma_0 \\/ r) -> oo$ as $r$ decreases to zero because",
            "$a sigma_0 > 0$; so $G(u) -> oo$. Given $M$, let $M' = |M| + 1$, choose $U_0$ with",
            "$G(u) >= 2 C M' \\/ T$ for $u >= U_0$, and let $A >= max(1, 2 U_0 \\/ T)$. Then",
            "$integral_0^(A T) G >= integral_(A T \\/ 2)^(A T) G >= A C M'$, so",
            "$d_c >= A^(1 - n_1) M' >= M' > M$, because $A >= 1$ and $n_1 <= 1$.",
        ),
    ]


def _follow_up(n: Numbered) -> list:
    return [
        _heading(n, 8, "direction", "proportional"),
        proof(
            "For $sigma > 0$,",
            "$D(sigma) = A sigma^n \\/ (C (A sigma^n)^(n_1) sigma^(-m_1)) =",
            "(A^(1-n_1) \\/ C) sigma^p$, which is non-decreasing exactly when $p >= 0$. With",
            "shelves the damage rate is a minimum and a maximum of this function and of",
            "$f \\/ epsilon_L$, $f \\/ epsilon_U$ and, for the R5 form,",
            "$(A \\/ C_2) sigma^(n + m_2)$, all non-decreasing; so it is non-decreasing too.",
            f"{n.name('follow-up')} and {n.name('primary')} with $h = D$ then give the",
            "monotonicity in $Z$. Conversely, if $p < 0$ the damage rate without shelves is",
            "strictly decreasing in stress, and by @eq:norton the stress at any fixed",
            "$t > 0$ is strictly increasing in $Z$; so the damage is strictly decreasing in",
            "$Z$.",
            head=f"Proof of {n.name('direction')}.",
        ),
        proof(
            f"By {n.name('follow-up')}, $sigma_1 (T) <= sigma_2 (T)$. Writing",
            "$G = 1 \\/ epsilon_f$, @eq:e1 for each dwell gives",
            head=f"Proof of {n.name('proportional')}.",
            end=False,
        ),
        tb.equation(
            "(d_c (Z_2))/Z_2 = 1/E integral_(sigma_2 (T))^(sigma_0) G(s) dif s <= "
            "1/E integral_(sigma_1 (T))^(sigma_0) G(s) dif s = (d_c (Z_1))/Z_1"
        ),
        closing("because $G >= 0$ and the second range of integration contains the first."),
    ]
