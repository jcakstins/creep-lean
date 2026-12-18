"""Section 4: the rules that assessments already rely on, stated and proved as theorems.

Each result is given with all its hypotheses and the core of its proof. The full proofs are
in Appendix A (sections/appendix_proofs.py) and the Lean statements in Appendix B.
"""

from __future__ import annotations

import tabard as tb

from context import Context
from wording import proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## The existing rules as theorems {#sec:rules}",
        text(
            "This section proves the rules that assessments already rely on. Each result",
            "lists every hypothesis, gives the core of its proof and names the Lean",
            "statements that it rests on. The proofs in full, written to be checked without",
            "Lean, are in Appendix A. The mark $square$ ends a proof.",
        ),
        "### The comparison principle",
        n.statement(
            "comparison",
            """Let $u$ and $v$ be continuous on $[a, b]$ and have right derivatives at every
            $t in (a, b)$. If $u(a) <= v(a)$, and $D^+ u(t) <= D^+ v(t)$ at every
            $t in (a, b)$ at which $u(t) > v(t)$, then $u <= v$ on $[a, b]$.""",
        ),
        proof(
            "Fix $epsilon > 0$ and let $w(t) = v(t) + epsilon (1 + t - a)$, which starts",
            "strictly above $u$ and whose right derivative exceeds that of $v$ by $epsilon$.",
            "If $u$ ever reached $w$, then at the first such instant $c$ it would be above",
            "$v$, so $D^+ u(c) <= D^+ v(c) < D^+ w(c)$ and $u$ could not pass $w$. Hence",
            "$u <= w$, and letting $epsilon -> 0$ gives $u <= v$. Full proof:",
            f"{n.proof('comparison')}.",
            head="Core of the proof.",
        ),
        text(
            "No Lipschitz condition on the right-hand side of a differential equation is",
            "needed, and the derivative condition is used only where $u$ is above $v$. Every",
            "ordering result below is this lemma applied to two stress or strain histories.",
        ),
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
            f"(i) is {n.name('comparison')} with $v$ constant. (ii) applies (i) to",
            "$g - integral_a^t h$ and to its negative. (iii) applies (ii) to",
            "$H(sigma(t))$, where $H$ is an antiderivative of $G$. Full proof:",
            f"{n.proof('calculus')}.",
            head="Core of the proof.",
        ),
        "### Relaxation at one point",
        tb.equation("sigma(t) = (sigma_0^(1-n) + (n - 1) (E A)/Z t)^(-1/(n-1))", label="eq:norton"),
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
            f"(i) and (ii) are {n.name('comparison')}: where one solution is above the",
            "other it relaxes at least as fast, because $f$ is non-decreasing, and a stress",
            'below $sigma_"eq"$ would have a non-negative rate. (iii) integrates @eq:relax',
            f"with {n.name('calculus')}(ii). (iv) is checked by differentiation. Full proof:",
            f"{n.proof('basics')}.",
            head="Core of the proof.",
        ),
        text(
            "Part (iii) is the relation that R5 uses to obtain the creep strain of a dwell",
            "from its stress drop [@ainsworth2006], here with its exact conditions: a constant",
            "follow-up factor and a continuous creep law. Norton's law, continued to negative",
            "stress as an odd function, is non-decreasing, continuous and zero at zero stress",
            "(statements A5 and A6), so it satisfies the hypotheses of every result below.",
        ),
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
            "At an instant when $sigma_1 > sigma_2$,",
            "$f_2 (sigma_2) <= f_1 (sigma_2) <= f_1 (sigma_1)$, the last is non-negative",
            f'because $sigma_1 >= sigma_"eq"$ ({n.name("basics")}(ii)), and',
            "$E\\/Z_2 <= E\\/Z_1$. So $D^+ sigma_1 <= D^+ sigma_2$ there, and",
            f"{n.name('comparison')} applies. Full proof: {n.proof('ordering')}.",
            head="Core of the proof.",
        ),
        text(
            "The dwell with the smaller follow-up factor, the lower start stress and the",
            "faster creep law has the lower stress throughout. Nothing is asked of the second",
            "creep law except that it is no faster than the first along the second history.",
        ),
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
            f"(i) and (ii) are {n.name('ordering')} with $f_1 = f_2 = f$; the integrals follow",
            "because both stresses stay in $[0, sigma_0]$ and $h$ is non-decreasing there.",
            f"(iii) is the upper bound of {n.name('basics')}(ii). Full proof:",
            f"{n.proof('follow-up')}.",
            head="Core of the proof.",
        ),
        text(
            "This is the published guidance in exact form: a larger follow-up factor is",
            "conservative for creep strain, and for creep damage whenever the damage rate does",
            f"not fall with stress. {n.name('direction')} below says when that proviso holds.",
        ),
        "### Primary load {#sec:primary}",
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
            'The creep law $f - f(sigma_"ss")$ is non-decreasing and vanishes at',
            f'$sigma_"ss"$, so (i), (iv), (v) and (vi) are {n.name("basics")}(ii) and',
            f'{n.name("ordering")} with $sigma_"eq" = sigma_"ss"$; in (vi) the law without',
            "primary load is the faster one. (iii) integrates @eq:floor. For (ii), a stress",
            'that stayed a fixed amount above $sigma_"ss"$ would relax at a rate bounded',
            f"away from zero for ever. Full proof: {n.proof('primary')}.",
            head="Core of the proof.",
        ),
        text(
            "Part (iii) is the separation of forward creep from the creep strain of relaxation",
            "that the R5 and R6 newsletter describes [@r5r6news56]. Part (vi) concerns the",
            "older treatment, in which the stress is relaxed as if there were no primary load",
            "and then held at the primary stress: for the same factor it under-estimates the",
            "stress, the creep strain and the damage.",
        ),
        "### Creep damage",
        tb.equation(
            "d_c = Z/E integral_(sigma_T)^(sigma_0) (dif s)/(epsilon_f (f(s), s))", label="eq:e1"
        ),
        tb.equation(
            "d_c = Z/(E C A^(n_1)) (sigma_0^q - sigma_T^q)/q quad (q != 0), quad quad "
            "d_c = Z/(E C A^(n_1)) ln(sigma_0 / sigma_T) quad (q = 0)",
            label="eq:closed",
        ),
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
            f"(i) is the change of variable of {n.name('calculus')}(iii) with",
            "$G = 1 \\/ epsilon_f$ and $k = E\\/Z$. (ii) inserts",
            "$1 \\/ epsilon_f = s^(q-1) \\/ (C A^(n_1))$ and integrates. Full proof:",
            f"{n.proof('stress-integral')}.",
            head="Core of the proof.",
        ),
        text(
            "The dwell time enters @eq:e1 only through the stress at the end of the dwell.",
            "For a constant ductility $epsilon_L$ it reduces to",
            "$d_c = Z (sigma_0 - sigma_T) \\/ (E epsilon_L)$, the lower-shelf estimate of R5",
            "[@ainsworth2006, Eq. 39]. @eq:closed extends that estimate to a ductility that",
            "depends on strain rate and stress, and gives a hand check on the post-processing",
            "of a finite-element result.",
        ),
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
            "(i) is a direct computation. (ii) holds because dividing by the larger of two",
            "ductilities gives the smaller of two damage rates, and a constant ductility or",
            "one that falls with stress has a non-decreasing damage rate (statements E5a to",
            f"E5d). (iii) is {n.name('follow-up')}(i) and {n.name('primary')}(iv). For (iv),",
            "when $p < 0$ the damage rate falls strictly with stress while the stress rises",
            "strictly with $Z$ at every instant after the start. Full proof:",
            f"{n.proof('direction')}.",
            head="Core of the proof.",
        ),
        text(
            "The guidance therefore holds exactly when $n_1 <= 1 + m_1 \\/ n$. A ductility",
            "that rises less than in proportion to the strain rate ($n_1 <= 1$) always",
            "satisfies it, whatever its other constants and its shelves.",
        ),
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
            f"By {n.name('ordering')} each dwell lies below the envelope dwell for as long as",
            "it lasts, and lengthening it to $overline(T)$ can only add to the integral",
            f"because $h >= 0$. Full proof: {n.proof('bounding-cycle')}.",
            head="Core of the proof.",
        ),
        text(
            "With $h$ the damage rate this is the bounding cycle used for operation that is",
            "not steady: dwells of different lengths between outages, at one temperature, are",
            "bounded by the dwell with the largest start stress, follow-up factor and length.",
        ),
        "### Strain hardening",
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
        proof(
            f"(i) and (ii) are {n.name('comparison')}, used first for the strains and then",
            "for the stresses. (iii) changes the variable of integration from time to creep",
            "strain. For (iv), the reciprocal of the creep rate, $w = c(e) \\/ a(sigma)$, has",
            "the right derivative $c' \\/ c + (E\\/Z) a' \\/ a$, which by (ii) and the two",
            "monotonicity conditions is smaller for the second dwell at every instant; the two",
            f"reciprocals start equal. Full proof: {n.proof('hardening')}.",
            head="Core of the proof.",
        ),
        text(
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
    ]
