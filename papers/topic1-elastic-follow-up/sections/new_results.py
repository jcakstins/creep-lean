"""Section 5: results that go beyond the existing rules.

A proportional bound in the follow-up factor, the conversion between the two definitions of
the factor, the effect of scatter in creep rate, the master curve of dwell damage, its single
maximum, the bound on dwell damage that needs no creep coefficient, and where the last two
stop: a mean stress that does not relax.
"""

from __future__ import annotations

import tabard as tb

from context import Context
from wording import proof, sig, text


def section(paper: Context) -> list:
    n = paper.numbered
    curve = paper.results["master_curve"]
    worst, peak = curve["worst_relaxation_ratio"], curve["peak"]
    low, high = curve["plateau"]
    return [
        "## Results beyond the existing rules {#sec:new}",
        text(
            "The results of this section were not found in the literature reviewed.",
            f"{n.name('proportional')} and {n.name('conversion')} are short consequences of",
            f"@sec:rules. {n.name('master-curve')} and {n.name('worst-case')} are the main new",
            "results: a closed form for the damage of a dwell, its single maximum over all",
            f"creep rates, and the bound that follows. {n.name('constraint')} marks where",
            "they stop: with a mean stress that does not relax, both are lost.",
        ),
        "### How fast damage can grow with the follow-up factor",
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
            "By @eq:e1 the damage divided by $Z$ is $1\\/E$ times the integral of",
            "$1 \\/ epsilon_f$ from the end-of-dwell stress to $sigma_0$. The integrand is",
            "non-negative and the end-of-dwell stress rises with $Z$",
            f"({n.name('follow-up')}(i)). Full proof: {n.proof('proportional')}.",
            head="Core of the proof.",
        ),
        text(
            f"With {n.name('follow-up')}, the damage therefore satisfies",
            "$d_c (Z_1) <= d_c (Z_2) <= (Z_2 \\/ Z_1) d_c (Z_1)$ whenever the damage rate does",
            "not fall with stress. A follow-up factor that is too large by a factor $r$",
            "over-estimates the damage of a dwell by a factor of at most $r$, whatever the",
            "ductility law. The result needs a constant factor, no primary load and no",
            "hardening; @sec:fz shows by how much it can fail when primary creep restarts.",
        ),
        "### The two definitions of the follow-up factor",
        tb.equation(
            'Z_"tot" (t) = Z_s + (E f(sigma_"ss") t)/(sigma_0 - sigma(t)) >= '
            'Z_s + (E f(sigma_"ss") t)/(sigma_0 - sigma_"ss")',
            label="eq:conv",
        ),
        n.statement(
            "conversion",
            """Let $sigma$ be a dwell with a primary load, with $f$ continuous and
            non-decreasing, $f(sigma_"ss") >= 0$ and $sigma_"ss" < sigma_0$. For
            $t in (0, T]$ with $sigma(t) < sigma_0$ let
            $Z_"tot" (t) = E epsilon_c (t) \\/ (sigma_0 - sigma(t))$, the follow-up factor
            defined on the whole creep strain. Then @eq:conv holds.""",
        ),
        proof(
            f"Divide {n.name('primary')}(iii) by $(sigma_0 - sigma(t)) \\/ E$; the inequality",
            f'is $sigma(t) >= sigma_"ss"$. Full proof: {n.proof("conversion")}.',
            head="Core of the proof.",
        ),
        text(
            "R5 has both definitions: the factor on the accumulated creep strain, and the",
            "factor after the steady-state creep strain has been subtracted",
            "[@ainsworthkim2020]. For the model @eq:floor, @eq:conv converts one into the",
            "other. The factor on the whole creep strain is never below $Z_s$ and grows at",
            "least linearly with the length of the dwell, so a value of it belongs to one",
            "dwell length. Using such a value where $Z_s$ is meant over-estimates the damage",
            f"({n.name('primary')}(iv)); the opposite mistake under-estimates it.",
        ),
        "### Scatter in creep rate",
        text(
            "Creep rates scatter by an order of magnitude between casts. Let the creep law be",
            "$k f(sigma)$, with a factor $k$ that stands for the position in the scatter band.",
            "A larger $k$ relaxes the stress sooner and also puts more creep strain into the",
            "dwell, so which end of the band gives more damage is not obvious.",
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
            "(i) The function $t |-> sigma_2 (k_1 t \\/ k_2)$ is a dwell for the law",
            f"$k_1 phi$, so it is $sigma_1$ by uniqueness ({n.name('basics')}(i)): a faster",
            "creep law runs through the same stress history sooner. Changing the variable of",
            "integration gives the inequality. (ii) takes $g = f \\/ e$ for the ductility",
            "$e(sigma)$. (iii) substitutes $u = A t$ in the damage integral and differentiates.",
            f"(iv) Both terms of @eq:sens are then non-negative. Full proof: {n.proof('clock')}.",
            head="Core of the proof.",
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
            "In @eq:closed, write the stress as $sigma_0$ times a ratio, and use @eq:norton",
            "at $t = T$ to express the creep coefficient through the relaxation ratio:",
            '$A = dot(epsilon)_"ref" sigma_0^(-n) (x^(1-n) - 1) \\/ (n - 1)$. The powers of',
            "$sigma_0$ collect into the ductility at the reference rate because",
            f"$q + n n_1 = 1 + m_1$. Full proof: {n.proof('master-curve')}.",
            head="Core of the proof.",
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
            "Write $y = x^(1-n) = 1 + (n - 1)(E\\/Z) sigma_0^(n-1) A T$, which grows from 1",
            "as $A$ grows. By @eq:clock the damage is a positive constant times",
            "$A^(-n_1) J(y)$ with $J(y) = integral_1^y s^(-b) dif s$ and $b = p \\/ (n - 1)$,",
            "and its derivative with respect to $A$ has the sign of",
            "$g(y) = (y - 1) y^(-b) - n_1 J(y)$. Now $g(1) = 0$, and",
            "$g'(y) = y^(-b-1) [(1 - n_1) - c (y - 1)]$ with",
            "$c = (1 + m_1 - n_1) \\/ (n - 1) > 0$, so $g$ rises and then falls for good. It",
            "ends negative, so it has exactly one zero $y^*$. In terms of $x$ the equation",
            f"$g(y) = 0$ is @eq:root. Full proof: {n.proof('worst-case')}.",
            head="Core of the proof.",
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
            "A larger ductility gives a smaller damage rate along the same stress history,",
            "and the stress history does not depend on the ductility. The R5 form and the",
            "shelved form are both at least the unshelved form wherever they differ from a",
            "shelf, and $1 \\/ max(epsilon_L, min(epsilon_U, P)) <= 1\\/P + 1 \\/ epsilon_U$",
            "for the unshelved ductility $P$. (iii) adds @eq:kappa and",
            f"$sigma_T >= 0$. Full proof: {n.proof('shelves')}.",
            head="Core of the proof.",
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
            f"(i) is the proof of {n.name('master-curve')} with the factor $e^(a\\/s)$ under",
            "the integral. (ii) In terms of the relaxation ratio, the derivative of the damage",
            "with respect to $A$ has the sign of",
            "$g(x) = x^q e^(a\\/x) (1 - x^(n-1)) -",
            "n_1 (n - 1) integral_x^1 s^(q-1) e^(a\\/s) dif s$.",
            "Now $g(1) = 0$ and $g'(x) = x^(q-2) e^(a\\/x) h(x)$ with",
            "$h(x) = (1 - x^(n-1)) [(1 + m_1 - n_1) x - a] - (n - 1)(1 - n_1) x^n$. Under the",
            "condition, the bracket is not positive on $(0, 1)$ and the last term is",
            "negative, so $g$ falls to $g(1) = 0$ and is positive before it. (iii) As $A$",
            "grows the stress at the end of the dwell falls towards zero, where",
            "$exp(a sigma_0 \\/ sigma)$ outgrows every power of $sigma$.",
            f"Full proof: {n.proof('constraint')}.",
            head="Core of the proof.",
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
