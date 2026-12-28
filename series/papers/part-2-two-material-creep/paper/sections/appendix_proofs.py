"""Appendix A: the six further statements of the model, which are known or immediate; the proof by
comparison of the monotonic redistribution in two bars; and the derivations."""

from __future__ import annotations

from paperkit import (
    Context,
    proof,
    text,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix A. Further statements and proofs {#app:proofs}",
        text(
            "Six further statements of the model are proved in Lean. Each is in the literature",
            "or follows from it in a few lines. They are stated here because the text uses them",
            "and so that every Lean statement of the development is accounted for (Appendix B).",
            f"The symbol $tau$ is the time constant in {n.name('norton')} and the tensile ratio",
            f"of @sec:tests in {n.name('layer')}. The derivation of every formula that is stated",
            "in the paper without its steps is given at the end of this appendix.",
        ),
        n.line(
            "partner",
            """Let two structures of two bars (@eq:model) differ only in the creep law of bar 1,
            $f_1$ in the first and $hat(f)_1$ in the second. (i) Let bar 1 of the first be in
            tension, $sigma_1 >= 0$, during the dwell, and let bar 1 of the second creep at least
            as fast in tension: $hat(f)_1 (s) >= f_1 (s)$ for every $s >= 0$. Then the stress of
            bar 2 is at least as high in the second structure at every instant. (ii) Bar 1 is in
            tension throughout if it is in tension at the start and in the steady state. (iii) Let
            bar 1 of the first structure be in compression, $sigma_1 <= 0$, during the dwell, and
            let bar 1 of the second creep at least as fast in compression, where the signed rate is
            then the lower one: $hat(f)_1 (s) <= f_1 (s)$ for every $s <= 0$. Then the stress of
            bar 2 is at most as high in the second structure at every instant.""",
        ),
        n.line(
            "norton",
            """Let every bar creep by Norton's law with its own coefficient $A_i$ and a common
            exponent $n$ (@sec:model) under a tensile load, $P > 0$, and let $kappa_i =
            A_i^(-1\\/n)$ denote the *creep strength* of bar $i$. (i) The steady state is $sigma_i^*
            = P kappa_i \\/ sum_j phi_j kappa_j$ with $dot(epsilon)^* = (P \\/ sum_j phi_j
            kappa_j)^n$, and it is the only one; for two bars $sigma_2^* = rho thin sigma_1^*$ with
            $rho = kappa_2 \\/ kappa_1$. This is the known solution [@hyde1996, eqs (8) and (9);
            @boylespence1983, Section 3.2]. If the area fractions add up to 1, $sigma_i^* <= P
            kappa_i \\/ kappa_"min"$ with $kappa_"min"$ the smallest creep strength in the section,
            for any area fractions of the bars. (ii) After elastic loading of two bars, bar 2
            starts at or above its steady-state stress if and only if $rho <= E_2 \\/ E_1$; with
            equality the stresses are those of the steady state at every instant of the dwell. (iii)
            In a dwell of unlimited duration, from any initial state other than the steady state,
            the stresses of two bars approach the steady state as $e^(-t\\/tau)$, in the sense that
            $-ln abs(sigma_2 (t) - sigma_2^*) \\/ t -> 1\\/tau$, with $dot(epsilon)^* tau = (phi_1
            \\/ E_2 + phi_2 \\/ E_1) thin sigma_1^* sigma_2^* \\/ (n P)$. With $phi_1 = 1 - phi_2$
            and $phi_2 -> 0$, $tau$ tends to the time in which steady creep accumulates $1\\/n$ of
            the elastic strain $sigma_2^* \\/ E_2$ of the layer. Part (iii) was not found in the
            sources consulted.""",
        ),
        n.line(
            "displacement",
            """Let $P = 0$, let both bars creep by Norton's law with a common exponent $n > 1$, and
            let bar 2 be in tension at the start. Bar 1 is then in compression, where the law is
            taken as odd (@sec:model). The stress of bar 2 is the closed-form relaxation of a single
            point [@cakstins2026],
            $sigma_2 (t) = [sigma_2 (0)^(1 - n) + (n - 1) (E_2 A_"eff" \\/ Z) t]^(-1\\/(n - 1))$,
            with the follow-up factor $Z$ and the creep coefficient
            $A_"eff" = A_2 + A_1 (phi_2 \\/ phi_1)^n$. Let the creep damage of a dwell be the
            integral over time of the creep rate $dot(c)$ divided by the ductility
            $epsilon_f = C dot(c)^(n_1) sigma^(-m_1)$, $C > 0$, at the stress $sigma$ of the
            same instant. The damage of bar 2, with the rate $dot(c)_2 = A_2 sigma_2^n$, is
            $(A_2 \\/ A_"eff")^(1 - n_1)$ times that of the single point, with the rate
            $A_"eff" sigma_2^n$. If $n (1 - n_1) + m_1 > 0$, the damage of bar 2 decreases as $A_1$
            increases: a mismatch stress in a layer relaxes as if the layer had a higher creep
            rate.""",
        ),
        n.line(
            "uniform-equivalent",
            f"""Under the conditions of {n.name("norton")}, let the slices of a layer, of total
            area fraction $Phi$, be replaced by one bar of area fraction $Phi$ with the area mean of
            the creep strength, $overline(kappa) = sum_i phi_i kappa_i \\/ Phi$ over the slices. In
            the steady state the creep rate, the stress of every other bar and the load carried by
            the layer are then unchanged, and the stress of slice $i$ is
            $kappa_i \\/ overline(kappa)$ times that of the uniform layer. The creep strengths of
            uniform layers with the mean creep coefficient and with the mean reduction of the creep
            rate lie on either side: $(overline(A))^(-1\\/n) <= overline(kappa) <=
            (overline(1\\/A))^(1\\/n)$, the second for $n >= 1$.""",
        ),
        n.line(
            "layer",
            f"""(i) Let two bars creep under the conditions of {n.name("norton")}, with
            $phi_1 + phi_2 = 1$. Under the same mean stress the creep rate of the material of bar 1
            alone is $R = (phi_1 + phi_2 rho)^n$ times that of the two bars in the steady state,
            which is equivalent to $rho - 1 = (R^(1\\/n) - 1) \\/ phi_2$. The layer lowers the
            steady creep rate, $R > 1$, if and only if $rho > 1$. (ii) Let the load be tensile, $P >
            0$, and let the stress of bar 2 be $tau$ times that of bar 1 at the start, with
            $phi_1 + phi_2 tau > 0$, and $rho > 0$ times that of bar 1 in the steady state. The
            stresses are those of @eq:thin, and the allowance with its sign,
            $a_2 = Z (sigma_2 (0) - sigma_2^*) \\/ E_2$, is
            $Z P phi_1 (tau - rho) \\/ (E_2 (phi_1 + phi_2 tau)(phi_1 + phi_2 rho))$. It has the
            sign of $tau - rho$. With $phi_1 = 1 - phi_2$ it tends to $P (tau - rho) \\/ E_2$ as
            the area fraction of bar 2 tends to zero.""",
        ),
        n.line(
            "energy",
            """(i) Let the bars of @eq:bars have a steady state. The elastic energy of the
            difference, $sum_i phi_i (sigma_i - sigma_i^*)^2 \\/ (2 E_i)$, does not increase with
            time. This is Result 1 of [@boylespence1983] for this structure. (ii) Hence
            $abs(sigma_i (t) - sigma_i^*) <= sqrt(2 E_i U_0 \\/ phi_i)$ with
            $U_0 = sum_j phi_j E_j q_j^2 \\/ 2$. For bar 2 of two bars this bound is
            $sqrt(Z) E_2 abs(q_2)$, and part (i) itself gives $E_2 abs(q_2)$. (iii) After
            elastic loading $U(sigma^*) - U(sigma(0)) = U_0$, which is $P S$ with
            $S = sum_i phi_i E_i q_i^2 \\/ (2 P)$ for a load $P != 0$. (iv) Let two bars
            creep by Norton's law with the exponent $n$, after elastic loading under a tensile
            load, $P > 0$, and let bar 2 be the layer. If it sheds stress, then
            $-q_"min" < (n + 2) S$ if and only if it sheds, from the start to the steady state,
            more than $2 \\/ (n + 2)$ of its initial stress. (v) If the layer gains stress under
            the conditions of (iv), $(n + 2) S$ is
            $(n + 2) phi_2 Z (sigma_2^* - sigma_2 (0)) \\/ (2 P)$ times $-q_"min"$.
            With $phi_1 = 1 - phi_2$ this factor tends to zero with the area fraction $phi_2$ of
            the layer.""",
        ),
        text(
            f"{n.name('uniform-equivalent')} is immediate from the steady state, which the layer",
            "enters only through $sum_i phi_i kappa_i$. The average stress of a graded bar is",
            "given in this form in the author's thesis [@cakstins2020]. One uniform substitute",
            "that reproduces the steady deformation rate is the principle of the reference",
            "stress and the reference temperature [@boylespence1983, Section 6.4], and Hyde,",
            "Yehia and Sun note the corresponding substitution for two bars [@hyde1996]. The",
            "uniform layer is described as a simplification in [@hughes2019]. It does not",
            "provide the distribution of stress within the layer, which follows the local creep",
            "strength.",
        ),
        text(
            f"**Proof of {n.name('one-way')} by comparison.** The result is known, but the",
            "theorems of @sec:results rest on it, and the present proof does not use the energy",
            "argument: the stress is compared with a constant, as in the Lean proof.",
        ),
        proof(
            "The function $h$ of @eq:reduction is non-decreasing, because an increase in the",
            "stress of bar 2 lowers the stress of bar 1, and $h(sigma_2^*) = 0$. At an instant",
            "with $sigma_2 < sigma_2^*$, $h(sigma_2) <= 0$, so that $D^+ sigma_2 >= 0$, and",
            f"{n.name('comparison')} with the constant $sigma_2^*$ gives",
            "$sigma_2 >= sigma_2^*$ throughout. Then $h(sigma_2) >= 0$ and the stress never",
            "increases. The statements for bar 1 follow from equilibrium. If the dwell is of",
            "unlimited duration, the stress decreases to a limit $L >= sigma_2^*$; if $L >",
            "sigma_2^*$ and $f_2$ is strictly increasing, then $h(sigma_2) >= h(L) > 0$ at all",
            "times and the stress would decrease without bound. Exchange of the labels of the bars",
            "in @eq:model gives the same model with $-m$ in place of $m$.",
            head=f"Proof of {n.name('one-way')}.",
        ),
        proof(
            "By @eq:reduction and $h(sigma_2^*) = 0$, $u = sigma_2 - sigma_2^*$ satisfies",
            "$dot(u) = -(E_2 \\/ Z) h(sigma_2^* + u)$, and $h(sigma_2^* + u) \\/ u ->",
            "h'(sigma_2^*)$ as $u -> 0$. Let bar 2 start above its steady state. By",
            f"{n.name('one-way')} $u$ decreases to zero. For every $eta > 0$ there is therefore an",
            "instant from which on $(h' - eta) u <= h <= (h' + eta) u$, and",
            f"{n.name('comparison')} places $u$ between two exponentials with the rates",
            "$(E_2 \\/ Z)(h' plus.minus eta)$. The same comparison from the start gives",
            "$u > 0$ at every instant. Hence $-ln(u) \\/ t -> (E_2 \\/ Z) h'(sigma_2^*) =",
            "1 \\/ tau$. The expression for $tau$ is derived below. If bar 2 starts below its",
            "steady state, bar 1 starts above its own, the two differences are proportional,",
            "and $tau$ is symmetric in the bars.",
            head=f"The time constant of {n.name('norton')}.",
        ),
        proof(
            "With $P = 0$, $sigma_1 = -(phi_2 \\/ phi_1) sigma_2$, and because Norton's law is",
            'odd, $h(s) = A_2 s^n + A_1 ((phi_2 \\/ phi_1) s)^n = A_"eff" s^n$ for $s >= 0$. Hence',
            "@eq:reduction is the relaxation equation of a single point. The closed form of the",
            'statement solves it for $n > 1$: its derivative is $-(E_2 A_"eff" \\/ Z) sigma_2^n$.',
            f"By {n.name('comparison')}, applied in both directions, there is no other solution.",
            'The damage rate of bar 2 is that of a point with the coefficient $A_"eff"$ times',
            '$(A_2 \\/ A_"eff")^(1 - n_1)$ at every stress. For the last part, the damage rate of',
            "bar 2 is $(A_2 sigma_2^n)^(1 - n_1) sigma_2^(m_1) \\/ C$, which is proportional to",
            "$sigma_2^(n (1 - n_1) + m_1)$ with a factor that does not contain $A_1$. If",
            '$A_1$ increases, $A_"eff"$ increases and $sigma_2$ is lower at every instant after',
            "the start, so that the damage is lower.",
            head=f"The closed form and the damage of {n.name('displacement')}.",
        ),
        text(
            "**Derivations.** The following formulas are stated in the text without their",
            "steps. Each is part of a numbered result, and therefore also a Lean statement",
            "(Appendix B).",
        ),
        text(
            f"*@eq:reduction ({n.name('reduction')}).* Equilibrium in @eq:model",
            "gives $sigma_1 = (P - phi_2 sigma_2) \\/ phi_1$. Substitution into the strain",
            "equation gives $sigma_2 (1 \\/ E_2 + phi_2 \\/ (phi_1 E_1)) = P \\/ (phi_1 E_1) - m -",
            "(c_2 - c_1)$. The bracket is $Z \\/ E_2$. At $t = 0$ the creep strains are zero,",
            "so that $sigma_2 (t) = sigma_2 (0) - (E_2 \\/ Z)(c_2 (t) - c_1 (t))$.",
            "The right derivative of this relation, with $D^+ c_i = f_i (sigma_i)$, is",
            "$D^+ sigma_2 = -(E_2 \\/ Z) [f_2 (sigma_2) - f_1 ((P - phi_2 sigma_2) \\/ phi_1)]$.",
        ),
        text(
            f"*{n.name('partner')}.* Let $h$ and $hat(h)$ be the functions of @eq:reduction for",
            "the laws $f_1$ and $hat(f)_1$ of bar 1, with $f_1 (s) <= hat(f)_1 (s)$ for $s >=",
            "0$, and $sigma_2$, $hat(sigma)_2$ the two stresses of bar 2. At an instant with",
            "$sigma_2 > hat(sigma)_2$ equilibrium gives $hat(sigma)_1 > sigma_1 >= 0$, so that",
            "$hat(h)(hat(sigma)_2) <= h(hat(sigma)_2)$, and $h$ is non-decreasing. Hence $D^+",
            "sigma_2 = -(E_2 \\/ Z) h(sigma_2) <= -(E_2 \\/ Z) h(hat(sigma)_2) <= -(E_2 \\/ Z)",
            "hat(h)(hat(sigma)_2) = D^+ hat(sigma)_2$. The initial stresses are equal, and",
            f"{n.name('comparison')} gives $sigma_2 <= hat(sigma)_2$. Part (ii) is",
            f"{n.name('one-way')}: the stress of bar 1 remains between its initial value and its",
            "steady-state value. Part (iii) is part (i) for the mirror image of the structure,",
            f"as in the proof of {n.name('upper-bound')}.",
        ),
        text(
            f"*{n.name('norton')}, part (i).* In a steady state all bars creep at a common rate",
            "$r$, so that their stresses have the same sign, which is that of the load. Then",
            "$sigma_i = (r \\/ A_i)^(1\\/n) = kappa_i r^(1\\/n)$. The bars carry $P$, so that",
            "$r^(1\\/n) sum_j phi_j kappa_j = P$, which is satisfied by one rate only. If the area",
            "fractions add up to 1, $sum_j phi_j kappa_j$ is a mean of the creep strengths and is",
            'therefore not below $kappa_"min"$.',
        ),
        text(
            f"*{n.name('norton')}, part (ii).* After elastic loading",
            "$sigma_2 (0) = E_2 P \\/ (phi_1 E_1 + phi_2 E_2)$, and by part (i)",
            "$sigma_2^* = rho P \\/ (phi_1 + phi_2 rho)$. Hence $sigma_2 (0) >= sigma_2^*$ when",
            "$E_2 (phi_1 + phi_2 rho) >= rho (phi_1 E_1 + phi_2 E_2)$, that is, when",
            "$phi_1 E_2 >= rho phi_1 E_1$, or $rho <= E_2 \\/ E_1$. With equality",
            f"$sigma_2 (0) = sigma_2^*$, and by {n.name('one-way')} $sigma_2$ remains in",
            "$[sigma_2^*, sigma_2 (0)]$, which is a single value; equilibrium then determines",
            "$sigma_1$.",
        ),
        text(
            f"*{n.name('norton')}, part (iii): the derivative $h'(sigma_2^*)$.* For Norton",
            "creep $h(s) = A_2 s^n - A_1 ((P - phi_2 s) \\/ phi_1)^n$, so that",
            "$h'(s) = n A_2 s^(n-1) + n (phi_2 \\/ phi_1) A_1 sigma_1^(n-1)$. At the steady",
            "state $A_2 (sigma_2^*)^n = A_1 (sigma_1^*)^n = dot(epsilon)^*$, which gives",
            "$h'(sigma_2^*) = n dot(epsilon)^* (1 \\/ sigma_2^* + phi_2 \\/ (phi_1 sigma_1^*)) =",
            "n dot(epsilon)^* P \\/ (phi_1 sigma_1^* sigma_2^*)$, by equilibrium. Then",
            "$tau = Z \\/ (E_2 h')$ with $Z phi_1 \\/ E_2 = phi_1 \\/ E_2 + phi_2 \\/ E_1$. For",
            "$phi_2 -> 0$ and $phi_1 -> 1$, $sigma_1^* -> P$ and",
            "$dot(epsilon)^* tau -> sigma_2^* \\/ (n E_2)$.",
        ),
        text(
            f"*{n.name('layer')}, the factor $R$.* By {n.name('norton')} (i) the steady rate",
            "of two bars is $(P \\/ (phi_1 kappa_1 + phi_2 kappa_2))^n$, and that of the bulk",
            "alone is $(P \\/ kappa_1)^n$. Their ratio is $(phi_1 + phi_2 rho)^(-n)$, so that the",
            "rate of the bulk alone is higher by the factor $R = (phi_1 + phi_2 rho)^n$. With",
            "$phi_1 = 1 - phi_2$, $R^(1\\/n) = 1 + phi_2 (rho - 1)$, which is above 1 if and only",
            "if $rho > 1$.",
        ),
        text(
            f"*{n.name('uniform-equivalent')}: the two inequalities.* Means are taken over the",
            "slices with the weights $phi_i \\/ Phi$. Since $kappa = A^(-1\\/n)$ and",
            "$x^(-1\\/n)$ is convex, Jensen's inequality gives",
            "$overline(kappa) >= (overline(A))^(-1\\/n)$. For $n >= 1$, $x^n$ is convex, so that",
            "$(overline(kappa))^n <= overline(kappa^n) = overline(1\\/A)$.",
        ),
        text(
            '*The spread $q_"max" - q_"min" = a^*$ for two bars (@sec:results).* Both sets of',
            "stresses carry $P$, so that",
            "$phi_1 (sigma_1 (0) - sigma_1^*) = -phi_2 (sigma_2 (0) - sigma_2^*)$ and",
            "$q_1 = -(phi_2 \\/ (phi_1 E_1)) (sigma_2 (0) - sigma_2^*)$. Then",
            "$q_2 - q_1 = (sigma_2 (0) - sigma_2^*)(1 \\/ E_2 + phi_2 \\/ (phi_1 E_1)) =",
            "Z (sigma_2 (0) - sigma_2^*) \\/ E_2 = a^*$. If bar 2 starts above its",
            'steady-state stress, $q_2 = q_"max" >= 0 >= q_1 = q_"min"$.',
        ),
        text(
            f"*{n.name('energy')}, part (i).* The load determines the total strain, $epsilon =",
            "(P + sum_i phi_i E_i (c_i + m_i)) \\/ sum_i phi_i E_i$, which therefore has a right",
            "derivative, and $D^+ sigma_i = E_i (D^+ epsilon - f_i (sigma_i))$. The derivative",
            "of the energy of the difference is $sum_i phi_i (sigma_i - sigma_i^*)(D^+ epsilon -",
            "f_i (sigma_i))$. Both sets of stresses carry $P$, so that $sum_i phi_i (sigma_i -",
            "sigma_i^*) = 0$, and $D^+ epsilon$ may be replaced by $dot(epsilon)^* = f_i",
            "(sigma_i^*)$. Every term is then $-phi_i (sigma_i - sigma_i^*)(f_i (sigma_i) - f_i",
            "(sigma_i^*)) <= 0$.",
        ),
        text(
            f"*{n.name('energy')}, part (iii).* The elastic energy is",
            "$U(sigma) = sum_i phi_i sigma_i^2 \\/ (2 E_i)$. After elastic loading to the",
            "strain $epsilon_0$, $sigma_i (0) = E_i epsilon_0$ and",
            "$sigma_i^* = sigma_i (0) - E_i q_i$. Hence",
            "$U(sigma^*) - U(sigma(0)) = -epsilon_0 sum_i phi_i E_i q_i +",
            "sum_i phi_i E_i q_i^2 \\/ 2$. The first sum is",
            "$sum_i phi_i (sigma_i (0) - sigma_i^*) = P - P = 0$, which leaves",
            "$sum_i phi_i E_i q_i^2 \\/ 2 = P S$.",
        ),
        text(
            f"*{n.name('energy')}, part (ii) (@sec:prior and @tbl:prior).* Part (i) gives $sum_j",
            "phi_j (sigma_j (t) - sigma_j^*)^2 \\/ (2 E_j) <= U_0$ with $U_0 = sum_j phi_j E_j",
            "q_j^2 \\/ 2$. The term of slice $i$ alone gives $|sigma_i (t) - sigma_i^*| <=",
            "sqrt(2 E_i U_0 \\/ phi_i)$. For a given $U_0$ this increases as $phi_i^(-1\\/2)$.",
            "This is the case of one slice when a layer is divided into ever thinner slices of",
            "the same material and initial state: every $q_j$ is unchanged, and so is $U_0$, a",
            "sum over the whole section. It is not the case of a layer of one bar that is made",
            "thinner. For two bars, from any initial state, both sets of stresses carry $P$, so",
            "that $phi_1 (sigma_1 - sigma_1^*) = -phi_2 (sigma_2 - sigma_2^*)$ and the energy of",
            "the difference is $phi_2 Z (sigma_2 - sigma_2^*)^2 \\/ (2 E_2)$. At the start this",
            "is $U_0 = phi_2 E_2 Z q_2^2 \\/ 2$, which tends to zero with the area fraction",
            "while $q_2$ remains bounded. The term of the layer alone then gives the bound",
            "$sqrt(Z) E_2 abs(q_2)$. With both terms part (i) gives $E_2 abs(q_2)$, the bound of",
            f"{n.name('one-way')}. For the same layer {n.name('many-bars')} gives",
            '$E_2 (q_"max" - q_"min") = Z E_2 abs(q_2)$.',
        ),
        text(
            f"*{n.name('energy')}, parts (iv) and (v).* For two bars after elastic loading,",
            "$sum_i phi_i E_i q_i = 0$ gives $q_1 = -(phi_2 E_2 \\/ (phi_1 E_1)) q_2$, and by",
            "part (iii) $P S = U_0 = phi_2 E_2 Z q_2^2 \\/ 2$.",
            'If the layer sheds stress, $q_2 > 0$ and $-q_"min" = phi_2 E_2 q_2 \\/ (phi_1 E_1)$.',
            'Then $-q_"min" < (n + 2) S$ when $q_2 > 2 P \\/ ((n + 2)(phi_1 E_1 + phi_2 E_2))$,',
            "that is, when $sigma_2 (0) - sigma_2^* > 2 sigma_2 (0) \\/ (n + 2)$. If the layer",
            'gains stress, $q_2 < 0$, $-q_"min" = |q_2|$ and',
            "$(n + 2) S \\/ |q_2| = (n + 2) phi_2 Z (sigma_2^* - sigma_2 (0)) \\/ (2 P)$. This",
            "tends to zero with $phi_2$ because the two stresses remain bounded: for Norton creep",
            "and $phi_1 = 1 - phi_2$, $sigma_2^* = rho P \\/ (phi_1 + phi_2 rho) -> rho P$ and",
            "$sigma_2 (0) = E_2 P \\/ (phi_1 E_1 + phi_2 E_2) -> E_2 P \\/ E_1$. For other creep",
            "laws the steady-state stress of a thin layer is not necessarily bounded.",
        ),
        text(
            f"*{n.name('layer')}, the allowance of @eq:thin.* With the tensile ratio $tau$,",
            "$sigma_2 (0) = tau P \\/ (phi_1 + phi_2 tau)$, and",
            "$sigma_2^* = rho P \\/ (phi_1 + phi_2 rho)$. Hence",
            "$a_2 = Z P phi_1 (tau - rho) \\/ (E_2 (phi_1 + phi_2 tau)(phi_1 + phi_2 rho))$.",
            "For a thin layer $phi_2 -> 0$, $phi_1 -> 1$ and $Z -> 1$, which leaves",
            "$P (tau - rho) \\/ E_2$.",
        ),
        text(
            f"*The time ratio of Appendix C ({n.name('strain-bound')}).* A layer that sheds",
            "stress has $c_2 (t) <= dot(epsilon)^* t + a^*$. It therefore reaches a creep strain",
            "$epsilon$ no earlier than $(epsilon - a^*) \\/ dot(epsilon)^*$. Division by the",
            "steady-state time $epsilon \\/ dot(epsilon)^*$ gives $1 - a^* \\/ epsilon$. A layer",
            "that gains stress has $c_2 (t) >= dot(epsilon)^* t - a^*$, with $a^*$ the",
            "allowance of the bar that sheds stress, which is $Z (sigma_2^* - sigma_2 (0)) \\/",
            "E_2$. It reaches $epsilon$ no later than $(epsilon + a^*) \\/ dot(epsilon)^*$, which",
            "gives $1 + a^* \\/ epsilon$.",
        ),
    ]
