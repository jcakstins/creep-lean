"""Section 3: the new results, each stated with all its hypotheses and proved in ordinary
mathematics.

The effect of scatter in creep rate, the master curve of dwell damage, its single maximum,
the bound on dwell damage that needs no creep coefficient, and where the last two stop: a
mean stress that does not relax. The results they rest on are stated in brief in
sections/setting.py and in full in Appendix A.
"""

from __future__ import annotations

import tabard as tb

from context import Context
from wording import closing, proof, sig, text


def section(paper: Context) -> list:
    n = paper.numbered
    curve = paper.results["master_curve"]
    worst, peak = curve["worst_relaxation_ratio"], curve["peak"]
    low, high = curve["plateau"]
    return [
        "## New results: the damage of a dwell when creep rates scatter {#sec:new}",
        text(
            "The results of this section were not found in the literature reviewed. Each is",
            "stated with every hypothesis and proved in ordinary mathematics, so that it can",
            "be checked without Lean; the statement block names the Lean statements that it",
            "rests on, and Appendix B lists them. The proofs use the supporting results of",
            "@sec:rules. The mark $square$ ends a proof.",
            f"{n.name('master-curve')} and {n.name('worst-case')} are the main results: a",
            "closed form for the damage of a dwell, its single maximum over all creep rates,",
            f"and the bound that follows. {n.name('constraint')} marks where they stop: with",
            "a mean stress that does not relax, both are lost.",
        ),
        "### Scatter in creep rate",
        text(
            "Let the creep law be $k f(sigma)$, with a factor $k$ that stands for the",
            "position in the scatter band of creep rates.",
        ),
        tb.equation(
            "d_c = 1/(C A^(n_1)) integral_0^(A T) S(u)^p dif u, quad "
            "S(u) = (sigma_0^(1-n) + (n - 1) E/Z u)^(-1/(n-1))",
            label="eq:clock",
        ),
        tb.equation(
            "A (partial d_c)/(partial A) = T D(sigma_T) - n_1 d_c",
            label="eq:sens",
        ),
        n.statement(
            "clock",
            """Let $E > 0$ and let $Z > 0$ be constant.""",
            """(i) Let $phi$ be non-decreasing with $phi(sigma_"eq") = 0$ and
            $sigma_"eq" <= sigma_0$, let $0 < k_1 <= k_2$, and let $sigma_i$ be the dwell from
            $sigma_0$ for the creep law $k_i phi$. Then $sigma_1 (t) = sigma_2 (k_1 t \\/ k_2)$,
            and $k_1 integral_0^T g(sigma_1) dif t <= k_2 integral_0^T g(sigma_2) dif t$ for
            every $g$ that is non-decreasing and non-negative on $[sigma_"eq", sigma_0]$.""",
            """(ii) Hence, if the ductility is a positive function of stress only that does not
            rise with stress, multiplying the creep law by a factor of one or more cannot
            reduce the damage of a dwell. This holds without a primary load ($f(0) = 0$,
            $sigma_0 >= 0$) and with one ($f(sigma_"ss") >= 0$, $sigma_"ss" <= sigma_0$).""",
            """(iii) For Norton creep with $n > 1$, $sigma_0 > 0$ and the ductility @eq:smde
            without shelves, the stress is $sigma(t) = S(A t)$, the damage is @eq:clock, and
            its derivative with respect to the creep coefficient is @eq:sens, where
            $D(sigma_T)$ is the damage rate at the end of the dwell.""",
            "(iv) If $n_1 <= 0$ in (iii), the damage is non-decreasing in $A$.",
        ),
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
        text(
            "@eq:sens has one term for each effect. A faster creep law reaches further along",
            "the same stress history in the time available, which adds the damage rate at the",
            "end of the dwell times its length. It also raises the ductility at every",
            "instant, which removes the fraction $n_1$ of the damage. On a shelf of the",
            "ductility, or for a ductility that depends on stress only, the second term is",
            "absent and the fastest creep law in the band is the worst case. When the",
            "ductility rises with strain rate the two terms compete, and the next two results",
            "say exactly how.",
        ),
        "### The master curve of dwell damage",
        tb.equation(
            'dot(epsilon)_"ref" = (Z sigma_0)/(E T), quad '
            'd_"ref" = (Z sigma_0 \\/ E)/(epsilon_f (dot(epsilon)_"ref", sigma_0))',
            label="eq:ref",
        ),
        tb.equation(
            'd_c = d_"ref" Phi(x), quad '
            "Phi(x) = ((x^(1-n) - 1)/(n - 1))^(-n_1) integral_x^1 s^(q-1) dif s, quad "
            "x = sigma_T / sigma_0",
            label="eq:master",
        ),
        n.statement(
            "master-curve",
            """Let $f(sigma) = A sigma^n$ with $A > 0$ and $n > 1$, let $E$, $Z$, $sigma_0$,
            $T$ and $C$ be positive with $Z$ constant, and let the ductility be @eq:smde
            without shelves. With the reference strain rate and the reference damage of
            @eq:ref, the damage of the dwell is @eq:master, where $q = 1 + m_1 - n n_1$.""",
        ),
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
        text(
            "The reference damage is the strain that the follow-up can supply,",
            "$Z sigma_0 \\/ E$, divided by the ductility at the average strain rate that",
            "would supply it over the dwell. The creep coefficient, the follow-up factor, the",
            "start stress and the dwell length enter the damage only through the reference",
            "damage and the relaxation ratio. For a ductility that does not depend on strain",
            "rate or stress, $Phi(x) = 1 - x$ and @eq:master is the lower-shelf estimate of R5.",
            "Given the stress at the end of a dwell, from a relaxation calculation or a",
            "finite-element analysis, @eq:master gives the damage without a time integration.",
        ),
        tb.equation(
            "x^q (1 - x^(n-1)) = n_1 (n - 1) integral_x^1 s^(q-1) dif s",
            label="eq:root",
        ),
        tb.equation('d_c <= kappa d_"ref", quad kappa = Phi(x^*)', label="eq:kappa"),
        n.statement(
            "worst-case",
            "Let $n > 1$, $0 < n_1 < 1$ and $m_1 >= 0$.",
            """(i) @eq:root has exactly one solution $x^*$ in $(0, 1)$. It depends only on
            the exponents $n$, $n_1$ and $m_1$.""",
            """(ii) For all positive $E$, $Z$, $sigma_0$, $T$ and $C$, the damage of the dwell
            of @eq:master, as a function of the creep coefficient $A$, increases strictly up
            to one value $A^*$ and decreases strictly beyond it. A creep coefficient gives the
            most damage exactly when it relaxes the stress to $x^* sigma_0$ by the end of the
            dwell.""",
            """(iii) Hence @eq:kappa holds for every creep coefficient, with equality exactly
            when $sigma_T = x^* sigma_0$.""",
            """(iv) More generally, if $0 < n_1 < 1 + m_1$, then for each $A$ there is a dwell
            length $T_0$ such that the derivative of the damage with respect to $A$ is
            negative for every $T >= T_0$.""",
        ),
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
        text(
            "The creep rate that gives the most damage is therefore not the fastest one in",
            "general: it is the one that relaxes the stress to the fraction $x^*$ of its start",
            "value. The fastest creep law of a scatter band is the worst case only if it",
            "leaves the end-of-dwell stress above $x^* sigma_0$, and the slowest only if it",
            "takes the stress below. For the Type 316H values $n = 8.2$, $n_1 = 0.28$ and",
            f"$m_1 = 0$ used in @sec:numerics, $x^* = {sig(worst)}$ and $kappa = {sig(peak)}$.",
            "The maximum is flat: $Phi$ is within 10 % of $kappa$ for $x$ between",
            f"{sig(low)} and {sig(high)}.",
        ),
        "### A bound that needs no creep coefficient",
        tb.equation(
            'd_c <= min((Z sigma_0)/(E epsilon_L), kappa d_"ref" + (Z sigma_0)/(E epsilon_U))',
            label="eq:bound",
        ),
        tb.equation(
            'rho = (epsilon_f (dot(epsilon)_"ref", sigma_0))/epsilon_L > '
            "kappa/(1 - epsilon_L \\/ epsilon_U)",
            label="eq:useful",
        ),
        n.statement(
            "shelves",
            """Let $f(sigma) = A sigma^n$ with $A > 0$ and $n > 1$, let $E$, $Z$, $sigma_0$
            and $C$ be positive with $Z$ constant, and let $d_c$ be the damage of the dwell
            for the ductility @eq:smde without shelves.""",
            """(i) For the R5 form of the ductility, with any $epsilon_L$, $C_2$ and $m_2$,
            the damage of the dwell is at most $d_c$.""",
            """(ii) For the ductility with constant shelves $epsilon_L > 0$ and
            $epsilon_U > 0$, the damage of the dwell is at most
            $d_c + Z (sigma_0 - sigma_T) \\/ (E epsilon_U)$, and at most
            $Z (sigma_0 - sigma_T) \\/ (E epsilon_L)$.""",
            """(iii) Hence, if $0 < n_1 < 1$, $m_1 >= 0$ and $T > 0$, the damage of the dwell
            with constant shelves satisfies @eq:bound for every creep coefficient.""",
            """(iv) If $epsilon_U > epsilon_L$, the second term of @eq:bound is the smaller
            one exactly when @eq:useful holds, where $epsilon_f$ is @eq:smde without
            shelves.""",
        ),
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
        text(
            "@eq:bound is the working form. Its first term is the lower-shelf estimate of R5",
            "with the whole start stress taken as relaxed. Its second term is new. Neither",
            "needs a creep coefficient or a relaxation calculation: the inputs are the",
            "follow-up strain $Z sigma_0 \\/ E$, the dwell length, the creep exponent (through",
            "$kappa$) and a ductility curve. Because a larger ductility can only lower the",
            "damage, that curve may be any lower envelope of the ductility data that has the",
            "form of @eq:smde with shelves. The second term improves on the first only when",
            "@eq:useful holds, that is for a ductility at the reference strain rate that is",
            "far enough above the lower shelf, which means short dwells and large follow-up",
            f"strains. The bound is proved for Norton creep. {n.name('worst-case')} does not",
            "cover primary creep, strain hardening or a primary load; @sec:numerics tests",
            "those cases numerically.",
        ),
        *_constraint(paper),
    ]


def _constraint(paper: Context) -> list:
    n = paper.numbered
    return [
        "### A mean stress that does not relax {#sec:constraint}",
        text(
            "So far the multiaxial ductility factor was a constant, which it is when every",
            "component of the stress relaxes in proportion (@sec:model). Creep changes shape",
            "and not volume, so it relaxes the equivalent stress and can leave a mean stress",
            "that the surrounding material holds in place. Let the stress at the point be a",
            "deviator of fixed direction, whose equivalent stress $sigma$ relaxes as before,",
            "plus a mean stress with one part proportional to $sigma$ and one part",
            "$sigma_h >= 0$ that is held. Multiaxial ductility models of the exponential kind",
            "multiply the uniaxial ductility by",
            "$exp[alpha (1 - sigma_1 \\/ sigma) + beta (1\\/2 - 3 sigma_m \\/ (2 sigma))]$,",
            "with $sigma_1$ the maximum principal stress and $sigma_m$ the mean stress",
            "[@spindler2004]. Along such a dwell $sigma_1 \\/ sigma$ and $sigma_m \\/ sigma$ are",
            "each a constant plus $sigma_h \\/ sigma$, so the factor is a constant times",
            "$exp(-lambda sigma_h \\/ sigma)$ with $lambda = alpha + 3 beta \\/ 2$. With the",
            "uniaxial ductility @eq:smde evaluated at the equivalent stress and strain rate,",
            "and the constant taken into $C$, the ductility of the dwell is",
        ),
        tb.equation(
            "epsilon_f = C dot(epsilon)_c^(n_1) sigma^(-m_1) exp(-a sigma_0 / sigma), quad "
            "a = (lambda sigma_h)/sigma_0",
            label="eq:held",
        ),
        tb.equation(
            'd_c = d_"ref" Phi_a (x), quad '
            "Phi_a (x) = ((x^(1-n) - 1)/(n - 1))^(-n_1) "
            "integral_x^1 s^(q-1) e^(a (1\\/s - 1)) dif s",
            label="eq:heldcurve",
        ),
        n.statement(
            "constraint",
            """Let $f(sigma) = A sigma^n$ with $A > 0$ and $n > 1$, let $E$, $Z$, $sigma_0$,
            $T$ and $C$ be positive with $Z$ constant, and let the ductility be @eq:held
            with $a >= 0$.""",
            """(i) The damage of the dwell is @eq:clock with the integrand multiplied by
            $exp(a sigma_0 \\/ S(u))$. It is also @eq:heldcurve, where $d_"ref"$ is
            @eq:ref evaluated with the ductility @eq:held. For $a = 0$ this is
            @eq:master.""",
            """(ii) If $n_1 < 1$ and $a >= 1 + m_1 - n_1$, the damage of the dwell is strictly
            increasing in the creep coefficient $A$ on $(0, oo)$.""",
            """(iii) If $n_1 <= 1$ and $a > 0$, the damage of the dwell is unbounded in $A$:
            for every number $M$ some creep coefficient gives a damage above $M$. In
            particular no bound of the form @eq:kappa holds.""",
        ),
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
        text(
            "A held mean stress changes which of the two effects in @eq:sens wins. As the",
            "equivalent stress relaxes, the ratio of mean to equivalent stress rises and the",
            "ductility falls, so the strain added at the end of the dwell, which is what a",
            "faster creep law adds, is the most damaging strain of the dwell. With enough",
            "constraint the fastest creep law of a scatter band is therefore the worst case",
            f"after all, and the turning point of {n.name('worst-case')} is gone. With any",
            "constraint the bound @eq:kappa is lost, because the damage of a dwell that",
            "relaxes the stress far enough exceeds any multiple of the reference damage.",
            "Between $a = 0$ and the value of part (ii) the picture is numerical",
            "(@sec:held): the curve $Phi_a$ keeps a local maximum, has a local minimum below",
            "it, and then rises without limit as $x$ falls; from a critical value of $a$,",
            "which is below $1 + m_1 - n_1$, it has no turning point.",
        ),
        text(
            "Three cautions belong with this result. First, $sigma_h$ is an input. At a free",
            "surface, in a uniaxial or equal-biaxial stress that relaxes as a whole, and",
            "wherever the stress components relax in proportion, $sigma_h = 0$ and the",
            "earlier results stand unchanged. How much mean stress a component holds in",
            "place during a dwell, for example in the interior of a thick weld under residual",
            "stress, is a question for a structural analysis, which this model does not",
            "replace. Second, the exponential factor was fitted to biaxial tests in which the",
            "mean stress is at most two thirds of the equivalent stress [@spindler2004].",
            "Part (iii) uses it at far larger ratios, so it says that the bound cannot be",
            "relied on, and it does not predict unlimited damage: where a lower shelf applies",
            "to the multiaxial ductility itself, the first term of @eq:bound still holds.",
            "Third, the ingredients are not new. Spindler notes that triaxial stress states",
            "arise below the surface at stress concentrations and close to welds, and plots",
            "the plant experience of reheat cracking in Type 316 weldments at high ratios of",
            "mean to equivalent stress [@spindler2004]. What was not found in the literature",
            "reviewed is the statement for one dwell: the curve @eq:heldcurve and the",
            "condition of part (ii). The reheat-cracking literature was not searched in any",
            "depth.",
        ),
    ]
