"""Appendix A: the six other statements of the model, which are known or immediate; the
proof by comparison that the stresses of two bars move one way; and the derivations of the
printed proofs."""

from __future__ import annotations

from paperkit import (
    Context,
    proof,
    text,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix A. Other statements of the model, and proofs {#app:proofs}",
        text(
            "Six more statements of the model are proved in Lean. Each is in the literature",
            "or follows from it in a few lines; they are stated here because the text uses",
            "them and so that every Lean statement of the development is accounted for",
            "(Appendix B). The end of this appendix gives the derivation of every formula",
            "that the paper states without its steps.",
        ),
        n.line(
            "partner",
            """Let two structures differ only in the creep law of bar 1. (i) Let bar 1 of the
            first be in tension during the dwell, and let the second partner creep at least
            as fast at every tensile stress. Then bar 2 carries at least as much stress in the
            second structure at every instant. (ii) Bar 1 is in tension throughout if it is in
            tension at the start and in the steady state. (iii) If bar 1 of the first
            structure is in compression during the dwell and the second partner creeps at
            least as fast at every compressive stress, bar 2 carries at most as much stress in
            the second structure.""",
        ),
        n.line(
            "norton",
            """Let every bar creep by Norton's law $A_i sigma^n$ with one exponent under a
            tensile load, and call $kappa_i = A_i^(-1\\/n)$ the *creep strength* of bar $i$.
            (i) The steady state is $sigma_i^* = P kappa_i \\/ sum_j phi_j kappa_j$ with
            $dot(epsilon)^* = (P \\/ sum_j phi_j kappa_j)^n$, and it is the only one; for two bars
            $sigma_2^* = rho thin sigma_1^*$ with $rho = kappa_2 \\/ kappa_1$. This is the known
            solution [@hyde1996, eqs (8) and (9); @boylespence1983, Section 3.2].
            (ii) After elastic loading of two bars, bar 2 starts at or above its
            steady-state stress if and only if $rho <= E_2 \\/ E_1$; with equality nothing
            redistributes.
            (iii) In a dwell without end, from any start other than the steady state, the
            stresses of two bars approach the steady state as $e^(-t\\/tau)$, in the
            sense that $-ln abs(sigma_2 (t) - sigma_2^*) \\/ t -> 1\\/tau$, with
            $dot(epsilon)^* tau = (phi_1 \\/ E_2 + phi_2 \\/ E_1) thin sigma_1^* sigma_2^* \\/
            (n P)$. As the share of bar 2 tends to zero, $tau$ tends to the time in which steady
            creep accumulates $1\\/n$ of the elastic strain $sigma_2^* \\/ E_2$ of the layer.
            Part (iii) was not found in the sources read.""",
        ),
        n.line(
            "displacement",
            """Let $P = 0$, let both bars creep by Norton's law with one exponent $n > 1$, and
            let bar 2 start in tension. Then the stress of bar 2 is the closed-form
            relaxation of a single point with follow-up factor $Z$ and the creep coefficient
            $A_"eff" = A_2 + A_1 (phi_2 \\/ phi_1)^n$, and with the ductility
            $epsilon_f = C dot(epsilon)^(n_1) sigma^(-m_1)$ its creep damage is
            $(A_2 \\/ A_"eff")^(1 - n_1)$ times that of the single point. If
            $n (1 - n_1) + m_1 > 0$ that damage falls as $A_1$ rises: a mismatch stress in a
            layer relaxes as if the layer crept faster.""",
        ),
        n.line(
            "uniform-equivalent",
            f"""Under the conditions of {n.name("norton")}, replace the slices of a layer, of
            total share $Phi$, by one bar of share $Phi$ with the area mean of the creep
            strength, $overline(kappa) = sum_i phi_i kappa_i \\/ Phi$ over the slices. Then the
            steady creep rate, the stress of every other bar and the load carried by the
            layer are unchanged, and the stress of slice $i$ is
            $kappa_i \\/ overline(kappa)$ times that of the uniform layer. Uniform layers with
            the mean creep coefficient, or with the mean reduction of the creep rate, lie
            either side: $(overline(A))^(-1\\/n) <= overline(kappa) <=
            (overline(1\\/A))^(1\\/n)$, the second for $n >= 1$.""",
        ),
        n.line(
            "layer",
            f"""(i) Under the conditions of {n.name("norton")} two bars creep more slowly than
            the material of bar 1 alone under the same mean stress, by the factor
            $R = (phi_1 + phi_2 rho)^n$. With $phi_1 + phi_2 = 1$ this is
            $rho - 1 = (R^(1\\/n) - 1) \\/ phi_2$. (ii) Let the stress of bar 2 be $tau$ times
            that of bar 1 at the start, with $phi_1 + phi_2 tau > 0$, and $rho$ times in the
            steady state. The stresses are those
            of @eq:thin, and $a^* = Z P phi_1 (tau - rho) \\/ (E_2 (phi_1 + phi_2 tau)(phi_1
            + phi_2 rho))$, which has the sign of $tau - rho$ and tends to
            $P (tau - rho) \\/ E_2$ as the share of bar 2 tends to zero.""",
        ),
        n.line(
            "energy",
            """(i) For the bars of @eq:bars the elastic energy of the difference,
            $sum_i phi_i (sigma_i - sigma_i^*)^2 \\/ (2 E_i)$, never rises. This is Result 1
            of [@boylespence1983] for this structure. (ii) Hence $abs(sigma_i (t) -
            sigma_i^*) <= sqrt(2 E_i U_0 \\/ phi_i)$ with $U_0 = sum_j phi_j E_j q_j^2 \\/ 2$.
            (iii) After elastic loading $U(sigma^*) - U(sigma(0)) = U_0 = P S$. (iv) Let
            two bars start after elastic loading and let bar 2, the layer, shed stress. Then
            $-q_"min" < (n + 2) S$ if and only if it sheds more than $2 \\/ (n + 2)$ of its
            start stress. (v) If the layer gains stress, $(n + 2) S$ is
            $(n + 2) phi_2 Z (sigma_2^* - sigma_2 (0)) \\/ (2 P)$ times $-q_"min"$. This
            factor tends to zero with the share $phi_2$ of the layer.""",
        ),
        text(
            f"{n.name('uniform-equivalent')} is immediate from the steady state, which the",
            "layer enters only through $sum_i phi_i kappa_i$. The author's thesis writes the",
            "average stress of a graded bar in this form [@cakstins2020], one uniform",
            "substitute that reproduces the steady deformation rate is the idea of the",
            "reference stress and the reference temperature",
            "[@boylespence1983, Section 6.4], and Hyde, Yehia and Sun note the corresponding",
            "substitution for two bars [@hyde1996]. That a uniform layer is a simplification",
            "is said in [@hughes2019]. What it cannot give is the stress within the layer,",
            "which follows the local strength.",
        ),
        text(
            f"**The proof of {n.name('one-way')} by comparison.** The result is known, but",
            "the theorems of @sec:results rest on it, and the route here is not the energy",
            "argument: the stress is compared with a constant, which is also how the Lean",
            "proof runs.",
        ),
        proof(
            "The function $h$ of @eq:reduction is non-decreasing, because raising the stress",
            "of bar 2 lowers the stress of bar 1, and $h(sigma_2^*) = 0$. At an instant with",
            "$sigma_2 < sigma_2^*$, $h(sigma_2) <= 0$, so $D^+ sigma_2 >= 0$, and",
            f"{n.name('comparison')} with the constant $sigma_2^*$ gives",
            "$sigma_2 >= sigma_2^*$ throughout. Then $h(sigma_2) >= 0$ and the stress never",
            "increases. The statements for bar 1 follow from equilibrium. If the dwell has no",
            "end, the stress decreases to a limit $L >= sigma_2^*$; if $L > sigma_2^*$ and",
            "$f_2$ is strictly increasing, then $h(sigma_2) >= h(L) > 0$ for all time and the",
            "stress would fall without bound. Exchanging the labels of the bars in @eq:model",
            "gives the same model with $-m$ in place of $m$.",
            head=f"Proof of {n.name('one-way')}.",
        ),
        proof(
            "By @eq:reduction and $h(sigma_2^*) = 0$, $u = sigma_2 - sigma_2^*$ obeys",
            "$dot(u) = -(E_2 \\/ Z) h(sigma_2^* + u)$, and $h(sigma_2^* + u) \\/ u ->",
            "h'(sigma_2^*)$ as $u -> 0$. Let bar 2 start above its steady state. By",
            f"{n.name('one-way')} $u$ falls to zero. So for every $eta > 0$ there is an",
            "instant from which on $(h' - eta) u <= h <= (h' + eta) u$, and",
            f"{n.name('comparison')} puts $u$ between two exponentials with the rates",
            "$(E_2 \\/ Z)(h' plus.minus eta)$. The same comparison from the start gives",
            "$u > 0$ at every instant. Hence $-ln(u) \\/ t -> (E_2 \\/ Z) h'(sigma_2^*) =",
            "1 \\/ tau$. The expression for $tau$ is derived below. If bar 2 starts below its",
            "steady state, bar 1 starts above its own, the two differences are proportional,",
            "and $tau$ is symmetric in the bars.",
            head=f"The time constant of {n.name('norton')}.",
        ),
        proof(
            "With $P = 0$, $sigma_1 = -(phi_2 \\/ phi_1) sigma_2$, and the odd extension of",
            'Norton\'s law gives $h(s) = A_"eff" s^n$; the damage rate of bar 2 is that of a',
            'point with coefficient $A_"eff"$ times $(A_2 \\/ A_"eff")^(1 - n_1)$ at every',
            "stress. For the last part, the damage rate of bar 2 is",
            "$(A_2 sigma_2^n)^(1 - n_1) sigma_2^(m_1) \\/ C$, which is proportional to",
            "$sigma_2^(n (1 - n_1) + m_1)$ with a factor that does not contain $A_1$. If",
            '$A_1$ rises, $A_"eff"$ rises and $sigma_2$ is lower at every instant after the',
            "start, so the damage is lower.",
            head=f"The damage of {n.name('displacement')} falls as the partner creeps faster.",
        ),
        text(
            "**Derivations.** The formulas below are stated in the text without their",
            "steps. Each is part of a numbered result, and so also a Lean statement",
            "(Appendix B).",
        ),
        text(
            f"*@eq:reduction ({n.name('reduction')}).* Equilibrium in @eq:model",
            "gives $sigma_1 = (P - phi_2 sigma_2) \\/ phi_1$. Put this into the strain",
            "equation: $sigma_2 (1 \\/ E_2 + phi_2 \\/ (phi_1 E_1)) = P \\/ (phi_1 E_1) - m -",
            "(c_2 - c_1)$. The bracket is $Z \\/ E_2$. At $t = 0$ the creep strains are zero,",
            "so the equation reads $sigma_2 (t) = sigma_2 (0) - (E_2 \\/ Z)(c_2 (t) - c_1 (t))$.",
            "Its right derivative, with $D^+ c_i = f_i (sigma_i)$, is",
            "$D^+ sigma_2 = -(E_2 \\/ Z) [f_2 (sigma_2) - f_1 ((P - phi_2 sigma_2) \\/ phi_1)]$.",
        ),
        text(
            f"*{n.name('partner')}.* Let $h$ and $hat(h)$ be the functions of",
            "@eq:reduction for the partner laws $f_1$ and $hat(f)_1$, with",
            "$f_1 (s) <= hat(f)_1 (s)$ for $s >= 0$, and $sigma_2$, $hat(sigma)_2$ the two",
            "stresses of bar 2. At an instant with $sigma_2 > hat(sigma)_2$ equilibrium gives",
            "$hat(sigma)_1 > sigma_1 >= 0$, so $hat(h)(hat(sigma)_2) <= h(hat(sigma)_2)$, and",
            "$h$ is non-decreasing. Hence",
            "$D^+ sigma_2 = -(E_2 \\/ Z) h(sigma_2) <= -(E_2 \\/ Z) h(hat(sigma)_2) <=",
            "-(E_2 \\/ Z) hat(h)(hat(sigma)_2) = D^+ hat(sigma)_2$. The starts are equal, so",
            f"{n.name('comparison')} gives $sigma_2 <= hat(sigma)_2$. Part (ii) is",
            f"{n.name('one-way')}: the stress of bar 1 stays between its start value and its",
            "steady-state value. Part (iii) is part (i) for the mirror image of the structure,",
            f"as in the proof of {n.name('upper-bound')}.",
        ),
        text(
            f"*{n.name('norton')}, part (ii).* After elastic loading",
            "$sigma_2 (0) = E_2 P \\/ (phi_1 E_1 + phi_2 E_2)$, and by part (i)",
            "$sigma_2^* = rho P \\/ (phi_1 + phi_2 rho)$. So $sigma_2 (0) >= sigma_2^*$ when",
            "$E_2 (phi_1 + phi_2 rho) >= rho (phi_1 E_1 + phi_2 E_2)$, that is when",
            "$phi_1 E_2 >= rho phi_1 E_1$, or $rho <= E_2 \\/ E_1$.",
        ),
        text(
            f"*{n.name('norton')}, part (iii): the derivative $h'(sigma_2^*)$.* For Norton",
            "creep $h(s) = A_2 s^n - A_1 ((P - phi_2 s) \\/ phi_1)^n$, so",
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
            "alone is $(P \\/ kappa_1)^n$. Their ratio is $(phi_1 + phi_2 rho)^(-n)$, so the",
            "layer lowers the rate by $R = (phi_1 + phi_2 rho)^n$. With $phi_1 = 1 - phi_2$,",
            "$R^(1\\/n) = 1 + phi_2 (rho - 1)$.",
        ),
        text(
            f"*{n.name('uniform-equivalent')}: the two inequalities.* Take means over the",
            "slices with the weights $phi_i \\/ Phi$. Since $kappa = A^(-1\\/n)$ and",
            "$x^(-1\\/n)$ is convex, Jensen's inequality gives",
            "$overline(kappa) >= (overline(A))^(-1\\/n)$. For $n >= 1$, $x^n$ is convex, so",
            "$(overline(kappa))^n <= overline(kappa^n) = overline(1\\/A)$.",
        ),
        text(
            '*The spread $q_"max" - q_"min" = a^*$ for two bars (@sec:results).* Both sets of',
            "stresses carry $P$, so",
            "$phi_1 (sigma_1 (0) - sigma_1^*) = -phi_2 (sigma_2 (0) - sigma_2^*)$ and",
            "$q_1 = -(phi_2 \\/ (phi_1 E_1)) (sigma_2 (0) - sigma_2^*)$. Then",
            "$q_2 - q_1 = (sigma_2 (0) - sigma_2^*)(1 \\/ E_2 + phi_2 \\/ (phi_1 E_1)) =",
            "Z (sigma_2 (0) - sigma_2^*) \\/ E_2 = a^*$. If bar 2 starts above its",
            'steady-state stress, $q_2 = q_"max" >= 0 >= q_1 = q_"min"$.',
        ),
        text(
            f"*{n.name('energy')}, part (i).* The load fixes the total strain,",
            "$epsilon = (P + sum_i phi_i E_i (c_i + m_i)) \\/ sum_i phi_i E_i$, so it has a",
            "right derivative, and $D^+ sigma_i = E_i (D^+ epsilon - f_i (sigma_i))$. The",
            "derivative of the energy of the difference is",
            "$sum_i phi_i (sigma_i - sigma_i^*)(D^+ epsilon - f_i (sigma_i))$. Both sets of",
            "stresses carry $P$, so $sum_i phi_i (sigma_i - sigma_i^*) = 0$, and",
            "$D^+ epsilon$ may be replaced by $dot(epsilon)^* = f_i (sigma_i^*)$. Every term is",
            "then $-phi_i (sigma_i - sigma_i^*)(f_i (sigma_i) - f_i (sigma_i^*)) <= 0$.",
        ),
        text(
            f"*{n.name('energy')}, part (iii).* The elastic energy is",
            "$U(sigma) = sum_i phi_i sigma_i^2 \\/ (2 E_i)$. After elastic loading to the",
            "strain $epsilon_0$, $sigma_i (0) = E_i epsilon_0$ and",
            "$sigma_i^* = sigma_i (0) - E_i q_i$. So",
            "$U(sigma^*) - U(sigma(0)) = -epsilon_0 sum_i phi_i E_i q_i +",
            "sum_i phi_i E_i q_i^2 \\/ 2$. The first sum is",
            "$sum_i phi_i (sigma_i (0) - sigma_i^*) = P - P = 0$, which leaves",
            "$sum_i phi_i E_i q_i^2 \\/ 2 = P S$.",
        ),
        text(
            f"*{n.name('energy')}, part (ii) (@tbl:prior).* Part (i) gives",
            "$sum_j phi_j (sigma_j (t) - sigma_j^*)^2 \\/ (2 E_j) <= U_0$ with",
            "$U_0 = sum_j phi_j E_j q_j^2 \\/ 2$. Keeping the one term of slice $i$ gives",
            "$|sigma_i (t) - sigma_i^*| <= sqrt(2 E_i U_0 \\/ phi_i)$, which grows as",
            "$phi_i^(-1\\/2)$.",
        ),
        text(
            f"*{n.name('energy')}, parts (iv) and (v).* For two bars after elastic loading,",
            "$sum_i phi_i E_i q_i = 0$ gives",
            "$q_1 = -(phi_2 E_2 \\/ (phi_1 E_1)) q_2$ and $S = phi_2 E_2 Z q_2^2 \\/ (2 P)$.",
            'If the layer sheds stress, $q_2 > 0$ and $-q_"min" = phi_2 E_2 q_2 \\/ (phi_1 E_1)$.',
            'Then $-q_"min" < (n + 2) S$ when $q_2 > 2 P \\/ ((n + 2)(phi_1 E_1 + phi_2 E_2))$,',
            "that is when $sigma_2 (0) - sigma_2^* > 2 sigma_2 (0) \\/ (n + 2)$. If the layer",
            'gains stress, $q_2 < 0$, $-q_"min" = |q_2|$ and',
            "$(n + 2) S \\/ |q_2| = (n + 2) phi_2 Z (sigma_2^* - sigma_2 (0)) \\/ (2 P)$, which",
            "tends to zero with the share $phi_2$ of the layer.",
        ),
        text(
            f"*{n.name('layer')}, the allowance of @eq:thin.* With the tensile ratio $tau$,",
            "$sigma_2 (0) = tau P \\/ (phi_1 + phi_2 tau)$, and",
            "$sigma_2^* = rho P \\/ (phi_1 + phi_2 rho)$. So",
            "$a^* = Z P phi_1 (tau - rho) \\/ (E_2 (phi_1 + phi_2 tau)(phi_1 + phi_2 rho))$.",
            "For a thin layer $phi_2 -> 0$, $phi_1 -> 1$ and $Z -> 1$, which leaves",
            "$P (tau - rho) \\/ E_2$.",
        ),
        text(
            f"*The time ratio of Appendix C ({n.name('strain-bound')}).* A layer that sheds",
            "stress has $c_2 (t) <= dot(epsilon)^* t + a^*$. It therefore reaches a creep strain",
            "$epsilon$ no earlier than $(epsilon - a^*) \\/ dot(epsilon)^*$. Dividing by the",
            "steady-state time $epsilon \\/ dot(epsilon)^*$ gives $1 - a^* \\/ epsilon$. A layer",
            "that gains stress has $c_2 (t) >= dot(epsilon)^* t - a^*$, with $a^*$ the",
            "allowance of the bar that sheds, which is $Z (sigma_2^* - sigma_2 (0)) \\/ E_2$. It",
            "reaches $epsilon$ no later than $(epsilon + a^*) \\/ dot(epsilon)^*$, which gives",
            "$1 + a^* \\/ epsilon$.",
        ),
    ]
