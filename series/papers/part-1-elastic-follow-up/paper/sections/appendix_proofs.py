"""Appendix A: the supporting results in brief, and the proofs of the principal results in
ordinary mathematics.

The supporting results are known or are short consequences of known results. Each is given with
its statement, a citation or the idea of its proof, and its Lean statements. The proofs of the
principal results are complete and can be checked without Lean. Where the Lean proof takes a
different route, this is stated.
"""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    closing,
    proof,
    text,
)

from numbered import Numbered


def section(paper: Context) -> list:
    n = paper.numbered
    proved = {"master-curve", "clock", "worst-case", "shelves", "conservative-law"} | {
        "constraint",
        "direction",
        "proportional",
        "primary-hardening",
    }
    assert proved == {result.key for result in n.standing("new")}, (
        "one proof for each principal result"
    )
    return [
        "## Appendix A. Supporting results and proofs {#app:proofs}",
        text(
            "Conventions: functions are real-valued; $D^+ g(t)$ is the limit of $(g(t + h) -",
            "g(t)) \\/ h$ as $h$ decreases to zero; non-decreasing and non-increasing are meant",
            "in the weak sense; $E > 0$ and follow-up factors are positive. The symbol $square$",
            "marks the end of a proof. The supporting results are stated in A.1 and proved in",
            "A.10. The proofs of the principal results follow the order of their logical",
            "dependence.",
        ),
        *_setting(n),
        *_master_curve(n),
        *_clock(n),
        *_worst_case(n),
        *_shelves(n),
        *_conservative_law(n),
        *_constraint(n),
        *_follow_up(n),
        *_primary_hardening(n, paper.results["counterexample"]),
        *_derivations(n, paper.results["creep_law_exponents"]),
    ]


def _heading(n: Numbered, number: int, *keys: str) -> str:
    names = " and ".join(n.name(key) for key in keys)
    return f"### A.{number} Proof of {names} {{#{n.anchor(keys[0])}}}"


def _setting(n: Numbered) -> list:
    assert len(n.standing("setting")) == 9, "the list below has nine supporting results"
    return [
        "### A.1 Supporting results {#app:setting}",
        text(
            "The following results are known, or are short consequences of known results. They",
            "are listed because they are used in the proofs below and because each is a Lean",
            "statement with exact hypotheses. Their proofs in ordinary mathematics, which are",
            "comparison arguments and changes of variable, are given in A.10. In all of them $f$",
            "is non-decreasing.",
        ),
        n.brief(
            "comparison",
            """If $u$ and $v$ are continuous on $[a, b]$ with right derivatives inside it,
            $u(a) <= v(a)$, and $D^+ u <= D^+ v$ wherever $u > v$, then $u <= v$ on
            $[a, b]$. Classical [@walter1998]; no Lipschitz condition is needed.""",
        ),
        n.brief(
            "basics",
            """(i) Two dwells from the same start stress coincide. (ii) If $f(sigma_"eq") = 0$ and
            $sigma_"eq" <= sigma_0$, a dwell is non-increasing and stays in $[sigma_"eq",
            sigma_0]$. (iii) For a constant $Z$ and a continuous $f$, the creep strain is
            $epsilon_c (t) = (Z\\/E) (sigma_0 - sigma(t))$, the relation used in R5
            [@ainsworth2006]. (iv) For Norton creep with $n > 1$ and $sigma_0 > 0$ the dwell is
            @eq:norton. (v) A dwell of any length exists if, as in (ii), $f(sigma_"eq") = 0$ and
            $sigma_"eq" <= sigma_0$, if $f$ is locally Lipschitz on $[sigma_"eq", sigma_0]$ and if
            $Z$ is positive and continuous in time. The same holds for a dwell with a primary load
            and a constant $Z_s$, @eq:floor, if $sigma_"ss" <= sigma_0$ and $f$ is locally
            Lipschitz on $[sigma_"ss", sigma_0]$. Norton creep with $n >= 1$ is locally Lipschitz,
            so all these dwells exist for it.""",
        ),
        n.brief(
            "ordering",
            f"""Of two dwells of the same length and with one modulus, the one with the smaller
            follow-up factor at every instant, the lower start stress and the creep law with the
            higher rate has the lower stress throughout: if $Z_1 <= Z_2$, $sigma_(0 1) <= sigma_(0
            2)$, $f_1$ is non-decreasing with a zero at or below $sigma_(0 1)$, and $f_2 <= f_1$
            along the second history, then $sigma_1 <= sigma_2$. This is {n.name("comparison")}
            applied to the two histories.""",
        ),
        n.brief(
            "follow-up",
            """Let $f$ be non-decreasing with $f(0) = 0$, and let $sigma_0 >= 0$. For constant
            factors $Z_1 <= Z_2$, $sigma_1 <= sigma_2$ throughout and
            $integral_0^T h(sigma_1) dif t <= integral_0^T h(sigma_2) dif t$ for every $h$
            that is non-decreasing on $[0, sigma_0]$: the creep strain ($h = f$), and the
            creep damage ($h = D$) if the damage rate does not decrease with stress. A factor
            that varies between two values gives a stress, and integrals, between those of
            the two constant factors. Every such integral is at most $T h(sigma_0)$, its
            value without relaxation. This is the published guidance [@ainsworth2006] stated for a
            single point; for the complete structure see [@ainsworth1977].""",
        ),
        n.brief(
            "primary",
            """For a dwell with a primary load, @eq:floor, with a non-decreasing $f$ and
            $sigma_"ss" <= sigma_0$: the stress is non-increasing, stays in $[sigma_"ss",
            sigma_0]$, and tends to $sigma_"ss"$ in a dwell of unlimited duration if $f$ is strictly
            increasing. For continuous $f$ the creep strain is $f(sigma_"ss") t + (Z_s\\/E)
            (sigma_0 - sigma(t))$, as in [@hughes2019, Eq. 10]; dividing by $(sigma_0 - sigma) \\/
            E$ converts between $Z_s$ and a factor defined on the whole creep strain. Stress, creep
            strain and (if $D$ is non-decreasing) damage are non-decreasing in $Z_s$, and the
            stress is non-decreasing in the primary stress and in the start stress. If $f(0) = 0$
            and $sigma_"ss" >= 0$, relaxing the stress with the same $Z_s$ as if there were no
            primary load, and then holding it at $sigma_"ss"$, does not overestimate the stress,
            the creep strain or (if $D$ is non-decreasing) the damage.""",
        ),
        n.brief(
            "stress-integral",
            """For a constant $Z$, a continuous non-decreasing creep law with $f(0) = 0$, $sigma_0
            >= 0$ and a ductility whose reciprocal is continuous along the dwell, the damage is
            @eq:e1. For Norton creep with $n > 1$ and $sigma_0 > 0$ and the ductility @eq:smde it
            is @eq:closed, with the logarithm if $q = 0$. This is the damage increment of
            [@hales1994, Eq. 28] integrated along @eq:relax.""",
        ),
        n.brief(
            "bounding-cycle",
            f"""Let $f$ be non-decreasing with $f(0) = 0$. $N$ dwells with one modulus, one
            creep law and one damage rate, constant factors of at most $overline(Z)$, start
            stresses between zero and $overline(sigma)$ and lengths of at most
            $overline(T)$ accumulate at most $N$ times the damage of the one dwell with
            those three values, when the damage rate is non-decreasing and non-negative on
            $[0, overline(sigma)]$. This is {n.name("ordering")} applied to each dwell.""",
        ),
        n.brief(
            "hardening",
            f"""Let the creep rate $F(sigma, e)$ depend on the stress and on the creep strain $e$,
            which starts the dwell at $epsilon_0 >= 0$, so that the creep strain of the dwell
            satisfies $D^+ epsilon = F(sigma_0 - (E\\/Z) epsilon, epsilon_0 + epsilon)$ after the
            start and is positive from then on. Let $sigma_0 >= 0$, and let $F$ be non-decreasing
            in stress, zero at zero stress and non-increasing in creep strain. (i) A larger
            constant $Z$ then gives at least as much creep strain and at least as high a stress at
            every instant. (ii) The damage is non-decreasing in $Z$ if the ductility is a positive
            and continuous function of stress only that does not increase with it. (iii) With a
            ductility that depends on strain rate, the damage is non-decreasing in $Z$ on these
            conditions: $sigma_0 > 0$; the law is separable, $F = a(sigma) \\/ c(e)$, with $a(0) =
            0$; $a$ is differentiable and non-decreasing, positive for $sigma > 0$ and at most a
            constant times $sigma$ up to $sigma_0$; $c$ is continuous and non-decreasing from
            $epsilon_0$ on, and differentiable and positive after it; $a' \\/ a$ and $c' \\/ c$ are
            non-increasing; and the damage rate is continuous and non-decreasing in creep rate and
            in stress, and at most a constant times $1 + dot(epsilon)$, which makes the damage
            finite. The power laws $A sigma^n \\/ e^m$ with $A > 0$, $n > 1$ and $m >= 0$, primary
            creep restarted ($epsilon_0 = 0$) included, satisfy these conditions with the ductility
            @eq:smde between positive constant shelves, $n_1 <= 1$ and $m_1 >= 0$. The proofs are
            {n.name("comparison")} applied to the strains and, for the separable law, to the
            reciprocals of the creep rates, which stay finite at the start. The rule of (iii) does
            not hold for some hardening laws for which $a' \\/ a$ and $c' \\/ c$ are not
            non-increasing.""",
        ),
        n.brief(
            "records",
            """(i) Let the stress of a dwell with a constant $Z$ be $sigma_0 (1 - B' ln(1 + beta
            t))$ with $B' > 0$ and $beta > 0$, positive to the end. With the ductility @eq:smde the
            damage is the reference damage times a function of $B'$ and $x$ that contains no other
            quantity than $n_1$ and $m_1$. (ii) The relaxation ratio of a Norton dwell with $n > 1$
            is $e^(-y)$ with $y = ln(1 + (n - 1)(E A\\/Z) sigma_0^(n-1) t) \\/ (n - 1)$, and lies
            between $1 - y$ and $1 - y + y^2\\/2$. (iii) For Norton creep with $n > 1$, a rupture
            time $R \\/ sigma$ is given both by $n_1 = 1$, $m_1 = 1$, $C = R$ and by $n_1 = (n -
            1)\\/n$, $m_1 = 0$, $C = R A^(1\\/n)$, and both have $q = 2 - n$.""",
        ),
        text(
            f"*A counterexample to {n.name('hardening')} (iii) without its conditions on $a$ and",
            "$c$.* Take $E = sigma_0 = T = 1$ and $epsilon_0 = 0$. Let the creep rate be 1 for",
            "$sigma > 0.8$ and $1\\/2$ for $0 < sigma <= 0.8$, let creep stop once the creep",
            "strain reaches $1\\/2$, and let the ductility be $max(1, 2 dot(epsilon))$, so that",
            "the damage rate is $1\\/2$ whenever the material creeps. With $Z = 1$ it creeps for",
            "a time 0.8 and the damage is 0.4; with $Z = 2$ for 0.6, damage 0.3; without",
            "relaxation for 0.5, damage 0.25. A larger follow-up factor gives less damage,",
            "because in the dwell with the higher stress the strain at which creep stops is",
            "reached earlier. This law is also separable: $a$ has a step, and $c$ is 1 below the",
            "strain $1\\/2$ and infinite from this strain on. The rule that a larger follow-up",
            "factor is conservative is therefore not a theorem for a general hardening law with",
            "a rate-dependent ductility.",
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
            "(i) Let $theta = k_1 \\/ k_2$, so that $0 < theta <= 1$, and $v(t) = sigma_2",
            "(theta t)$ on $[0, T]$. Then $v$ is continuous, $v(0) = sigma_0$, and $D^+ v(t) =",
            "theta D^+ sigma_2 (theta t) = -(E\\/Z) k_1 phi(v(t))$ on $[0, T)$. Therefore $v$",
            f"is a dwell for the law $k_1 phi$, and $v = sigma_1$ by {n.name('basics')}(i).",
            "Substituting $u = theta t$,",
            end=False,
        ),
        tb.equation(
            "k_1 integral_0^T g(sigma_1 (t)) dif t "
            "= k_2 integral_0^(theta T) g(sigma_2 (u)) dif u "
            "<= k_2 integral_0^T g(sigma_2 (u)) dif u"
        ),
        closing(
            "because $g(sigma_2) >= 0$: the stress stays in",
            f'$[sigma_"eq", sigma_0]$ by {n.name("basics")}(ii).',
        ),
        text(
            "(ii) With the ductility $e(sigma)$ the damage for the law $k f$ is",
            "$k integral_0^T g(sigma) dif t$ with $g = f\\/e$. Without a primary load take",
            '$phi = f$ and $sigma_"eq" = 0$: on $[0, sigma_0]$, $f >= f(0) = 0$ and $e > 0$, so',
            "$g >= 0$. With a primary load the stress",
            'is a dwell for the law $k phi$ with $phi = f - f(sigma_"ss")$ and',
            '$sigma_"eq" = sigma_"ss"$, while the damage uses the full rate $k f$. On',
            '$[sigma_"ss", sigma_0]$, $f >= f(sigma_"ss") >= 0$, so again $g >= 0$. In both cases',
            f"the stress is continuous and non-increasing in time ({n.name('basics')}(ii)).",
            "Therefore $f(sigma_2)$ is monotone in time, $1\\/e(sigma_2)$ is continuous, and the",
            "integral of their product exists. Apply (i). $square$",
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
            "every $A > 0$.",
        ),
        text(
            "(v) follows from the scaling of time in (i), which also holds with strain hardening.",
            'The steps are given in A.10 under "@eq:sens with shelves and with the full creep',
            'model". $square$',
        ),
    ]


def _worst_case(n: Numbered) -> list:
    return [
        _heading(n, 4, "worst-case"),
        proof(
            "Let $k = (n - 1)(E\\/Z) sigma_0^(n-1)$, so that $S(u) = sigma_0 (1 + k",
            "u)^(-1\\/(n-1))$ in @eq:clock, with $p = n (1 - n_1) + m_1$, and let $b = p \\/ (n",
            "- 1)$, $y = 1 + k A T$ and $J(y) = integral_1^y s^(-b) dif s$. By @eq:norton, $x =",
            "y^(-1\\/(n-1))$: as $A$ runs over $(0, oo)$, $y$ increases over $(1, oo)$ and $x$",
            "decreases over $(0, 1)$. Substituting $s = 1 + k u$ in @eq:clock, $d_c = K A^(-n_1)",
            "J(y)$ with $K = sigma_0^p \\/ (k C) > 0$, and since $partial y \\/ partial A = k",
            "T$,",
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
            "$1 + k A^* T = y^*$ and strictly decreasing beyond, and $A$ gives the greatest damage",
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
            "(v) At every instant the damage rate is $f \\/ epsilon_f <= f \\/ epsilon_L$.",
            "So the damage is at most the creep strain over $epsilon_L$, and the creep strain",
            f"is $Z (sigma_0 - sigma_T) \\/ E <= Z sigma_0 \\/ E$ by {n.name('basics')}(iii)",
            "and (ii).",
        ),
    ]


def _conservative_law(n: Numbered) -> list:
    return [
        _heading(n, 6, "conservative-law"),
        proof(
            f"(i) By {n.name('worst-case')}(ii) the damage increases strictly with $A$ up to",
            "$A^*$ and decreases strictly beyond it, and $sigma_T$ decreases strictly as $A$",
            "increases",
            "(@eq:norton). On a band $[A_1, A_2]$ the largest damage is therefore at $A_2$",
            "exactly when $A_2 <= A^*$, that is when the highest creep rate leaves",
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
            f"From here the proof of {n.name('master-curve')} applies unchanged, with",
            "$e^(a\\/r) = e^a e^(a (1\\/r - 1))$: the factor $e^a$ joins the reference damage,",
            "because the ductility @eq:held at the reference rate and the start stress is",
            '$C dot(epsilon)_"ref"^(n_1) sigma_0^(-m_1) e^(-a)$. This is @eq:heldcurve.',
            "$square$",
        ),
        text(
            "(ii) Let $K = Z sigma_0^q \\/ (E C) > 0$, so that $d_c = K A^(-n_1) J(x)$, where",
            "$x = (1 + (n - 1)(E\\/Z) sigma_0^(n-1) A T)^(-1\\/(n-1))$ decreases from 1 towards 0",
            "as $A$ runs over $(0, oo)$. Write $x^(1-n) = 1 + c A$ with",
            "$c = (n - 1)(E\\/Z) sigma_0^(n-1) T$. Differentiating,",
            "$(1 - n) x^(-n) partial x \\/ partial A = c = (x^(1-n) - 1) \\/ A$, so",
            "$partial x \\/ partial A = -x (1 - x^(n-1)) \\/ ((n - 1) A)$. Also",
            "$J'(x) = -x^(q-1) e^(a\\/x)$, so",
        ),
        tb.equation(
            "(partial d_c)/(partial A) = (K A^(-n_1 - 1))/(n - 1) g(x), quad "
            "g(x) = x^q e^(a\\/x) (1 - x^(n-1)) - n_1 (n - 1) J(x)"
        ),
        text(
            "Now $g(1) = 0$. The derivative of $x^q e^(a\\/x) (1 - x^(n-1))$ is",
            "$x^(q-2) e^(a\\/x) [(q x - a)(1 - x^(n-1)) - (n - 1) x^n]$, and",
            "$-n_1 (n - 1) J'(x) = x^(q-2) e^(a\\/x) n_1 (n - 1) x$. In the sum, write",
            "$n_1 (n - 1) x = n_1 (n - 1) x (1 - x^(n-1)) + n_1 (n - 1) x^n$ and use",
            "$q + n_1 (n - 1) = 1 + m_1 - n_1$:",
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
            "is therefore positive for every $A > 0$. The Lean proof of (ii) does not use",
            "derivatives: the damage is written as an integral over a fixed interval of an",
            "integrand that is strictly increasing in $A$.",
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
        text(
            "(iv) By the proof of (ii) the damage is non-decreasing in $A$ exactly when",
            "$g >= 0$ on $(0, 1)$. Divided by $e^(a\\/x)$ this condition is",
        ),
        tb.equation(
            "x^q (1 - x^(n-1)) - n_1 (n - 1) integral_x^1 r^(q-1) e^(-a (1\\/x - 1\\/r)) dif r >= 0"
        ),
        closing(
            "for every $x$. At each $x$ the left-hand side is continuous and non-decreasing in",
            "$a$, because $1\\/x >= 1\\/r$. So the values $a >= 0$ that satisfy the condition for",
            "all $x$ form a closed set, which contains with each value every larger one. It",
            "contains $1 + m_1 - n_1$ by (ii). It does not contain 0, because without a held",
            f"mean stress the damage has a strict maximum ({n.name('worst-case')}). It is",
            "therefore $[a_c, oo)$ with $0 < a_c <= 1 + m_1 - n_1$. The condition involves only",
            "$n$, $n_1$, $m_1$ and $a$, so $a_c$ depends on the exponents only.",
        ),
    ]


def _follow_up(n: Numbered) -> list:
    return [
        _heading(n, 8, "direction", "proportional"),
        proof(
            "For $sigma > 0$,",
            "$D(sigma) = A sigma^n \\/ (C (A sigma^n)^(n_1) sigma^(-m_1)) =",
            "(A^(1-n_1) \\/ C) sigma^p$, which is non-decreasing exactly when $p >= 0$. At zero",
            "stress the creep rate is zero, and $D(0) = 0$. With",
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


def _primary_hardening(n: Numbered, counterexample: dict) -> list:
    computed = " and ".join(f"{damage:.1f}" for damage in counterexample["damage"])
    return [
        _heading(n, 9, "primary-hardening"),
        proof(
            "(i) Let $v = e^m sigma^(-n) \\/ A$ and $z = sigma^(-k) \\/ B$ be the reciprocals of",
            "the two rates, so that the creep rate is $r = 1 \\/ min(v, z)$. Along a dwell",
            "$dot(e) = r$ and $dot(sigma) = -(E\\/Z) r$, so",
            end=False,
        ),
        tb.equation(
            "D^+ v = r v (m/e + E/Z n/sigma), quad D^+ z = r z E/Z k/sigma",
        ),
        closing(
            "Mark the dwell with the smaller factor by 1 and the other by 2. By",
            f"{n.name('hardening')}, which applies because $F$ is non-decreasing in stress and",
            "non-increasing in creep strain, $e_1 <= e_2$ and $sigma_1 <= sigma_2$. Both stresses",
            "stay positive: from any instant after the start $e$ is not below its value at that",
            "instant, so the creep rate is at most a constant times $sigma$, because $n, k >= 1$,",
            "and the rate of decrease of the stress is at most proportional to the stress. Let",
            "$ell_i = m\\/e_i + (E\\/Z_i) n\\/sigma_i$; then $ell_2 <= ell_1$. Since",
            "$r_1 v_1 >= 1$, $D^+ v_1 >= ell_1$. Let $w = min(v_2, z_2) = 1\\/r_2$. Where",
            "$w = v_2$, $r_2 v_2 = 1$ and $v_2$ grows at the rate $ell_2 <= ell_1$. Where",
            "$w = z_2$, it grows at $(E\\/Z_2) k\\/sigma_2 <= ell_2 <= ell_1$, because",
            "$k <= n$. So $D^+ w <= D^+ v_1$ at every instant, and $w <= v_1$ at the start,",
            f"where both dwells have the same stress and strain. {n.name('comparison')} gives",
            "$w <= v_1$: $r_2$ is at least the primary rate of dwell 1. It is also at least",
            "$B sigma_2^k >= B sigma_1^k$, the secondary rate of dwell 1. Hence",
            "$r_2 >= r_1$. For $n_1 <= 1$ and $m_1 >= 0$ the damage rate",
            "$min(r\\/epsilon_L, max(r\\/epsilon_U, r^(1-n_1) sigma^(m_1)\\/C))$ is",
            "non-decreasing in $r$ and in $sigma$; integrate.",
        ),
        text(
            '(ii) By @eq:hardfloor, $dif sigma \\/ dif e = -(E\\/Z) (1 - F(sigma_"ss", e) \\/',
            "F(sigma, e))$. *At equal creep strain.* Where $sigma_1 > sigma_2$ at the same $e$,",
            "$F(sigma_1, e) >= F(sigma_2, e)$ and $E\\/Z_1 >= E\\/Z_2$, so the stress of dwell 1",
            f"decreases at least as fast. {n.name('comparison')}, with $e$ in place of time, gives",
            "$sigma_1 <= sigma_2$ at equal creep strain.",
        ),
        text(
            "*Strains.* Let $e_1 > e_2$ at some instant. Dwell 2 reaches the strain $e_1$",
            "later, and its stress does not increase until then. So $sigma_1 <= sigma_2$ at this",
            "instant, and $F(sigma_1, e_1) <= F(sigma_2, e_1) <= F(sigma_2, e_2)$: the creep",
            f"rate of dwell 1 is not the higher one. {n.name('comparison')} gives $e_1 <= e_2$.",
            "This holds up to the instant at which dwell 1 reaches the final strain of dwell 2.",
            "Dwell 2 is then at its final strain too, so that instant is the end of the dwell.",
        ),
        text(
            '*Stresses.* Let $sigma_1 > sigma_2$ at some instant and write $F_"ss" (e)$ for',
            '$F(sigma_"ss", e)$. Then $F(sigma_1, e_1) - F_"ss" (e_1) >= F(sigma_2, e_1) -',
            'F_"ss" (e_1) >= F(sigma_2, e_2) - F_"ss" (e_2)$, because $e_1 <= e_2$. With',
            "$E\\/Z_1 >= E\\/Z_2$, $D^+ sigma_1 <= D^+ sigma_2$, and $sigma_1 <= sigma_2$.",
            "*Damage.* Let $G(sigma)$ be the reciprocal of the ductility. The damage is the",
            "integral of $G(sigma)$ over the creep strain of the dwell. At equal creep strain",
            "the dwell with the larger $Z$ has a stress and a $G$ that are at least as high. It",
            "also reaches at least the same creep strain.",
        ),
        closing(
            '*The law of part (i).* Only the condition on $F(sigma, e) - F_"ss" (e)$ requires a',
            "proof. The ratio of the primary to the secondary rate, $A sigma^(n-k) \\/ (B e^m)$,",
            "does not decrease with stress. If the primary rate is the larger one at",
            '$sigma_"ss"$, it is therefore also the larger one at $sigma$. As $e$',
            "increases, the difference is therefore first",
            '$A (sigma^n - sigma_"ss"^n) \\/ e^m$, then $A sigma^n \\/ e^m - B sigma_"ss"^k$, then',
            '$B (sigma^k - sigma_"ss"^k)$. Each is non-increasing in $e$, and the difference is',
            "continuous.",
        ),
        closing(
            "*A separable law.* For $F = a(sigma) \\/ c(e)$ the rate and the difference are",
            '$a(sigma) \\/ c(e)$ and $(a(sigma) - a(sigma_"ss")) \\/ c(e)$. For',
            '$sigma >= sigma_"ss"$ neither numerator is negative and $c$ does not decrease, so',
            "neither increases with $e$.",
        ),
        text(
            '(iii) Take $E = 100$, $sigma_0 = 201$, $sigma_"ss" = 1$, $epsilon_0 = 0$,',
            "$T = 240$, the creep rate $sigma^2 \\/ e$ and a ductility equal to the creep rate",
            "limited to between 1 and 100. Put $eta = E\\/Z$ and define the time variable",
            "$tau$ by $dif tau = dif t \\/ e$. Then $dif sigma \\/ dif tau = -eta (sigma^2 -",
            "1)$ and $dif e \\/ dif tau = sigma^2$, so $e = tau + (sigma_0 - sigma) \\/ eta$,",
            "and $t = integral_0^tau e dif tau$. The damage rate is at least the smaller of the",
            "creep rate and 1, and at most the smaller of the creep rate and 1 plus a hundredth",
            "of it.",
        ),
        text(
            "*$Z = 1$, $eta = 100$.* Here $e <= tau + 2$, so $t <= tau^2\\/2 + 2 tau$, which is",
            "240 at $tau = 20$: the dwell ends at $tau >= 20$. From $tau = 1$ on, $e >= 1$ and",
            "$sigma >= 1$, so the damage rate is at least $1\\/e = dif tau \\/ dif t$. The damage",
            "is at least $20 - 1 = 19$.",
        ),
        closing(
            "*$Z = 10$, $eta = 10$.* Here $e = tau + 20 - (sigma - 1)\\/10$. Since",
            "$sigma - 1 <= (sigma^2 - 1)\\/2$, the integral of $sigma - 1$ over $tau$ is at most",
            "$(sigma_0 - 1)\\/(2 eta) = 10$. So $t >= tau^2\\/2 + 20 tau - 1$, which is 243 at",
            "$tau = 9.8$: the dwell ends at $tau <= 9.8$ with $e <= 29.8$. At $tau = 0.2$ the",
            "stress is within $2\\/15$ of 1, so $e >= 20$, and $t <= 0.02 + 4$. Up to that instant",
            "the damage is at most $4.02 + 0.01 e$, and after it at most the rest of the creep",
            "strain. In total it is at most $4.02 + 29.8 - 0.99 times 20 < 15$. Integrated",
            f"numerically, the two values are {computed}.",
        ),
    ]


def _derivations(n: Numbered, creep_law: list[dict]) -> list:
    """A.10: the short proofs of the supporting results, and the derivations of formulas that are
    stated without derivation in the text."""
    temperatures = [row["temperature"] for row in creep_law]
    primary = [row["primary_stress_exponent"] for row in creep_law]
    secondary = [row["secondary_stress_exponent"] for row in creep_law]
    assert all(1 <= k <= p for k, p in zip(secondary, primary, strict=True)), "the text says so"
    assert all(row["strain_exponent"] > 0 for row in creep_law), "the text says so"
    return [
        "### A.10 Derivations of the supporting results and of formulas {#app:derivations}",
        text(
            "The supporting results of A.1 and several formulas of the main text are stated",
            "without derivation. The derivations are given below. The one for the creep law",
            "@eq:rccmr is verified by computer algebra. The others are also Lean statements",
            "(Appendix C).",
        ),
        text(
            f"*{n.name('comparison')}.* Take $epsilon > 0$ and put",
            "$v_epsilon (t) = v(t) + epsilon (1 + t - a)$. Then $u(a) < v_epsilon (a)$. Suppose",
            "that $u > v_epsilon$ at some instants, and let $s$ be the greatest lower bound of",
            "them. The two functions are continuous, so $s > a$ and $u(s) = v_epsilon (s) > v(s)$.",
            "If $s < b$, then $D^+ u(s) <= D^+ v(s) < D^+ v_epsilon (s)$, so $u < v_epsilon$ for",
            "some time after $s$, which contradicts the choice of $s$. And $s = b$ would make $b$",
            "itself such an instant. So $u <= v_epsilon$ on $[a, b]$ for every $epsilon > 0$, and",
            "$u <= v$. The derivatives at $a$ itself are not used, because $s > a$.",
        ),
        text(
            f"*{n.name('basics')}.* (i) Let $sigma_1$ and $sigma_2$ be two dwells from one",
            "start. Where $sigma_1 > sigma_2$, $f(sigma_1) >= f(sigma_2)$, so",
            f"$D^+ sigma_1 <= D^+ sigma_2$, and {n.name('comparison')} gives",
            "$sigma_1 <= sigma_2$. By symmetry they are equal. (ii) Where",
            '$sigma < sigma_"eq"$, $f(sigma) <= 0$ and $D^+ sigma >= 0$, so comparison with',
            'the constant $sigma_"eq"$ gives $sigma >= sigma_"eq"$. Then $f(sigma) >= 0$ and',
            "$D^+ sigma <= 0$ at every instant, so the stress is non-increasing and stays at",
            "or below $sigma_0$. (iii) Integrate @eq:relax:",
            "$sigma_0 - sigma(t) = (E\\/Z) integral_0^t f(sigma) dif s = (E\\/Z) epsilon_c (t)$.",
            "(iv) For Norton creep @eq:relax separates:",
            "$sigma^(-n) dif sigma = -(E A\\/Z) dif t$ integrates to",
            "$sigma^(1-n) - sigma_0^(1-n) = (n - 1)(E A\\/Z) t$, which is @eq:norton, and by",
            '(i) it is the only dwell. (v) Replace $f$ outside $[sigma_"eq", sigma_0]$ by its',
            "value at the nearer end. The new law is bounded, and it is Lipschitz, because a",
            "locally Lipschitz function on a closed bounded interval is. So the theorem of",
            "Picard and Lindelöf gives a solution on the whole of $[0, T]$. The new law is",
            'also non-decreasing and zero at $sigma_"eq"$, so by (ii) the solution stays in',
            '$[sigma_"eq", sigma_0]$. There the two laws are the same, so it is a dwell for',
            'the law $f$. A dwell with a primary load is a dwell for $f - f(sigma_"ss")$, with',
            '$sigma_"eq" = sigma_"ss"$.',
        ),
        text(
            f"*{n.name('ordering')}.* Where $sigma_1 > sigma_2$: $f_1 (sigma_1) >= 0$ by",
            f"{n.name('basics')} (ii), $f_2 (sigma_2) <= f_1 (sigma_2) <= f_1 (sigma_1)$,",
            "and $E\\/Z_2 <= E\\/Z_1$. So",
            "$D^+ sigma_1 = -(E\\/Z_1) f_1 (sigma_1) <= -(E\\/Z_2) f_1 (sigma_1) <=",
            f"-(E\\/Z_2) f_2 (sigma_2) = D^+ sigma_2$, and {n.name('comparison')} applies.",
        ),
        text(
            f"*{n.name('follow-up')}.* {n.name('ordering')} with one creep law gives",
            "$sigma_1 <= sigma_2$. Both stresses lie in $[0, sigma_0]$ by",
            f"{n.name('basics')} (ii), where $h$ is non-decreasing, so",
            "$h(sigma_1) <= h(sigma_2)$ at every instant; integrate. A factor that varies",
            f"between two values is compared with each of them by {n.name('ordering')}.",
            "Finally $sigma <= sigma_0$ gives $h(sigma) <= h(sigma_0)$.",
        ),
        text(
            f'*{n.name("primary")}.* The function $g = f - f(sigma_"ss")$ is non-decreasing',
            'and zero at $sigma_"ss"$, and @eq:floor is @eq:relax for $g$. The bounds are',
            f'{n.name("basics")} (ii) with $sigma_"eq" = sigma_"ss"$. The stress decreases to',
            'a limit $L >= sigma_"ss"$. If $L > sigma_"ss"$ and $f$ is strictly increasing,',
            "$D^+ sigma <= -(E\\/Z_s) g(L) < 0$ for all time and the stress would decrease",
            'without bound, so $L = sigma_"ss"$. The creep strain is',
            '$f(sigma_"ss") t + integral_0^t g(sigma) dif s$, and the integral is',
            f"$(Z_s\\/E)(sigma_0 - sigma(t))$ by {n.name('basics')} (iii) for $g$.",
            f"Monotonicity in $Z_s$ and in the start stress is {n.name('ordering')} for $g$;",
            'in the primary stress it is the same with $f - f(sigma_"ss")$ for the two',
            'values of $sigma_"ss"$. For the last part, $f(sigma_"ss") >= 0$ gives $g <= f$,',
            f"so by {n.name('ordering')} the stress relaxed by $f$ alone is at most the",
            'actual stress. The actual stress is also at least $sigma_"ss"$. The stress of',
            "this approximation is therefore at most the actual stress at every instant, and a",
            "non-decreasing integrand preserves the order.",
        ),
        text(
            f"*{n.name('stress-integral')} and @eq:closed.* Let $G(s)$ be the integral of",
            "$1 \\/ epsilon_f (f(u), u)$ from $s$ to $sigma_0$. By the chain rule and @eq:relax,",
            "$D^+ G(sigma(t)) = -D^+ sigma \\/ epsilon_f = (E\\/Z) f(sigma) \\/ epsilon_f$, also",
            "where $f(sigma) = 0$. With $G(sigma_0) = 0$ this gives $integral_0^T f(sigma) \\/",
            "epsilon_f dif t = (Z\\/E) G(sigma_T)$, which is @eq:e1. For Norton creep with",
            "@eq:smde, $epsilon_f (A s^n, s) = C A^(n_1) s^(n n_1 - m_1)$, so the integrand of",
            "@eq:e1 is $s^(q-1) \\/ (C A^(n_1))$, and $integral_(sigma_T)^(sigma_0) s^(q-1) dif s",
            "= (sigma_0^q - sigma_T^q) \\/ q$, or $ln(sigma_0 \\/ sigma_T)$ for $q = 0$. The",
            "damage rate is $A s^n \\/ epsilon_f = (A^(1 - n_1) \\/ C) s^p$.",
        ),
        text(
            f"*{n.name('bounding-cycle')}.* All dwells share $E$, $f$ and $D$.",
            f"By {n.name('ordering')} the stress of dwell $i$",
            "is at most that of the bounding dwell at every instant of its length $T_i$.",
            "The damage rate $h$ is non-decreasing and non-negative, so",
            "$integral_0^(T_i) h(sigma_i) dif t <= integral_0^(T_i) h(overline(sigma)(t)) dif t",
            "<= integral_0^(overline(T)) h(overline(sigma)(t)) dif t$. Sum over the $N$",
            "dwells.",
        ),
        text(
            f"*{n.name('hardening')}.* Let $Z_1 <= Z_2$, with strains $epsilon_i$ and stresses",
            "$sigma_i = sigma_0 - (E\\/Z_i) epsilon_i$. The stress stays non-negative: where it",
            "would be negative the creep rate is at most $F(0, e) = 0$. For a separable law with",
            "$a(sigma) <= L sigma$ and $sigma_0 > 0$ it stays positive. It is continuous, and so",
            "it is positive for some time after the start. From then on $c(e)$ is not below its",
            "value at that time, which is positive, so the rate of decrease of the stress is at",
            "most proportional to the stress. *Strains.* Where $epsilon_1 > epsilon_2$, $sigma_1",
            "< sigma_0 - (E\\/Z_1) epsilon_2 <= sigma_2$, so $F(sigma_1, e_1) <= F(sigma_2, e_1)",
            f"<= F(sigma_2, e_2)$ and {n.name('comparison')} gives $epsilon_1 <= epsilon_2$.",
            "*Stresses.* Where $sigma_1 > sigma_2$, $F(sigma_1, e_1) >= F(sigma_2, e_1) >=",
            "F(sigma_2, e_2)$, because $e_1 <= e_2$, and $E\\/Z_1 >= E\\/Z_2$, so $D^+ sigma_1",
            "<= D^+ sigma_2$ and $sigma_1 <= sigma_2$. *A ductility that depends on stress",
            "only.* With $G = 1 \\/ epsilon_f$, which does not decrease with stress, the damage",
            "is $integral_0^(epsilon(T)) G(sigma_0 - (E\\/Z) x) dif x$. A larger $Z$ reduces",
            "neither the integrand at any $x$ nor the upper limit. *A separable law.* Put $w =",
            "c(e) \\/ a(sigma)$, the reciprocal of the creep rate. With $dot(e) = a\\/c$ and",
            "$dot(sigma) = -(E\\/Z) a\\/c$, $D^+ w = c'\\/c + (E\\/Z) a'\\/a$. The second dwell",
            "has the larger or equal strain and stress and the smaller or equal $E\\/Z$, and",
            "$c'\\/c$ and $a'\\/a$ are non-increasing with $a'\\/a >= 0$, so $D^+ w_2 <= D^+",
            f"w_1$. The two start equal, so {n.name('comparison')} gives $w_2 <= w_1$: the creep",
            "rate of the second dwell is at least as high, as is its stress, and a damage rate",
            "that is non-decreasing in both preserves the order. For power laws $a'\\/a =",
            "n\\/sigma$ and $c'\\/c = m\\/e$, both non-increasing.",
        ),
        text(
            f"*{n.name('records')}.* (i) and (iii) are derived below, for the creep-fatigue",
            "records and for the regime of Hales. (ii) By @eq:norton",
            "$x^(1-n) = e^((n - 1) y)$, so $x = e^(-y)$ with $y >= 0$. The function",
            "$e^(-y) - 1 + y$ is zero at $y = 0$ and has the derivative $1 - e^(-y) >= 0$, so it",
            "is not negative. It is the derivative of $1 - y + y^2\\/2 - e^(-y)$, which is zero",
            "at $y = 0$ too, so that is not negative either.",
        ),
        text(
            "*The counterexample of A.1.* With $Z = 1$ the stress is $1 - epsilon$: the",
            "rate is 1 until $epsilon = 0.2$ (time 0.2), then $1\\/2$ until",
            "$epsilon = 0.5$ (a further 0.6). With $Z = 2$ the stress is",
            "$1 - epsilon\\/2$: the rate is 1 until $epsilon = 0.4$ (time 0.4), then $1\\/2$",
            "until $epsilon = 0.5$ (a further 0.2). Without relaxation the rate is 1 until",
            "$epsilon = 0.5$ (time 0.5). The damage is half the creep time in each case.",
        ),
        text(
            "*The ductility @eq:held.* Write the stress as $sigma hat(s) + sigma_m I$, where",
            "$hat(s)$ is a fixed deviatoric direction of unit equivalent stress with largest",
            "principal value $k$ ($2\\/3$ in uniaxial tension), and",
            "$sigma_m = c sigma + sigma_h$. Then $sigma_1 \\/ sigma = k + c + sigma_h \\/ sigma$",
            "and $sigma_m \\/ sigma = c + sigma_h \\/ sigma$. The exponent of the factor is",
            "$alpha (1 - k - c) + beta (1\\/2 - 3 c\\/2) -",
            "(alpha + 3 beta\\/2) sigma_h \\/ sigma$.",
            "The first two terms are constants and join $C$. The last is",
            "$-lambda sigma_h \\/ sigma = -a sigma_0 \\/ sigma$. The derivation assumes that",
            "the deviatoric stress keeps its direction as it relaxes.",
        ),
        text(
            "*Diffusion-controlled regime of Hales as a pair $(n_1, m_1)$ (@sec:law).* A rupture",
            "time $t_r = R \\/ sigma$ is a damage rate $1 \\/ t_r = sigma \\/ R$. Compared with",
            "$D = (A^(1 - n_1) \\/ C) sigma^p$ this is $n_1 = 1$ and $p = m_1 = 1$. As a",
            "ductility the same regime is $epsilon_f = dot(epsilon) t_r$ with $sigma =",
            "(dot(epsilon)\\/A)^(1\\/n)$, so $epsilon_f = R A^(1\\/n) dot(epsilon)^((n-1)\\/n)$:",
            "$n_1 = (n - 1)\\/n$ and $m_1 = 0$. Both give $q = 1 + m_1 - n n_1 = 2 - n$.",
        ),
        text(
            "*@eq:sens with shelves and with the full creep model (Appendix B).* Multiplying a",
            "creep law by a factor $k$ only rescales time, also with strain hardening and a",
            "primary load: a history at factor 1, read at time $k t$, is a history at factor $k$",
            "and time $t$. With $u = k t$ and $r(u)$ the creep rate at factor 1, $d_c =",
            "integral_0^(k T) r(u) \\/ epsilon_f (k r(u), sigma(u)) dif u$. In",
            "$k thin partial d_c \\/ partial k$ the upper limit gives $T D(sigma_T)$, and the",
            "integrand gives minus",
            "the integral of the damage rate times $partial ln epsilon_f \\/ partial ln",
            "dot(epsilon)$. That derivative is $n_1$ between the shelves and zero on a shelf,",
            "which gives $n_1$ times the damage accumulated between the shelves. The integral",
            "may be differentiated under the integral sign because the ductility is bounded",
            "below by $epsilon_L$, provided that it is at a corner of the curve only for a set",
            "of instants of measure zero. For Norton creep @eq:smde is $C A^(n_1) sigma^(n n_1 -",
            "m_1)$. With $n n_1 != m_1$ it changes strictly as the stress decreases, so it",
            "equals $epsilon_L$ at one instant at most, and $epsilon_U$ at one instant at most.",
            "For a law with hardening this is a condition of the theorem.",
        ),
        text(
            "*The law @eq:rccmr as the law of @sec:z.* On the primary branch",
            "$dot(epsilon) = a_2 epsilon \\/ t$, and the curve gives",
            "$t = (epsilon \\/ (a_1 sigma^(a_3)))^(1\\/a_2)$. So",
            "$dot(epsilon) = A sigma^n \\/ epsilon^m$ with $A = a_2 a_1^(1\\/a_2)$,",
            "$n = a_3 \\/ a_2$ and $m = (1 - a_2) \\/ a_2$. The secondary rate is $B sigma^k$ with",
            "$B = a_4$ and $k = a_5$. At constant stress the primary rate over the secondary",
            "rate is $(t \\/ t_p)^(a_2 - 1)$, which is above 1 before $t_p$ and below 1 after",
            "it, so the larger of the two rates gives the curve @eq:rccmr. In the table of",
            f"[@coules2020], for {min(temperatures)} to {max(temperatures)} °C, $a_2$ is",
            f"between 0 and 1, so $m > 0$. There $n$ is {min(primary):.1f} to",
            f"{max(primary):.1f} and $k$ is {min(secondary):.1f} to {max(secondary):.1f},",
            "with $1 <= k <= n$ at each temperature.",
        ),
        text(
            "*The creep-fatigue records (@sec:tests).* The source fits each relaxation",
            "record by $sigma_0 - sigma(t) = sigma_0 B' ln(1 + beta t)$",
            "[@spindler2006, Table 1]. Put $u = ln(1 + beta t)$. Then",
            "$sigma = sigma_0 (1 - B' u)$, the creep rate is",
            "$-(Z\\/E) dot(sigma) = (Z sigma_0\\/E) B' beta e^(-u)$, and",
            "$dif t = e^u dif u \\/ beta$. With @eq:smde,",
            "$d_c = (Z sigma_0\\/E)^(1 - n_1) sigma_0^(m_1) B'^(1 - n_1) beta^(-n_1) \\/ C",
            "integral_0^U e^(n_1 u) (1 - B' u)^(m_1) dif u$ with",
            "$U = ln(1 + beta T) = (1 - x) \\/ B'$. By @eq:ref,",
            '$d_"ref" = (Z sigma_0\\/E)^(1 - n_1) T^(n_1) sigma_0^(m_1) \\/ C$. Since',
            "$beta T = e^U - 1$, the ratio is",
            "$B'^(1 - n_1) (e^U - 1)^(-n_1) integral_0^U e^(n_1 u) (1 - B' u)^(m_1) dif u$,",
            "a function of $B'$, $x$, $n_1$ and $m_1$ only: the start stress, the follow-up",
            "factor, the modulus and $C$ cancel. For the implied exponent, @eq:norton",
            "gives $x = (1 + c t)^(-1\\/(n-1)) = exp[-ln(1 + c t) \\/ (n - 1)]$ with",
            "$c = (n - 1) (E A \\/ Z) sigma_0^(n - 1)$, which is $1 -",
            "ln(1 + c t) \\/ (n - 1)$ to first order. Matching it to the fitted form gives $B' = 1",
            "\\/ (n - 1)$, that is $n = 1 + 1\\/B'$.",
        ),
    ]
