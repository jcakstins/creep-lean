"""Section 3: the three theorems, each with its proof, and the comparison with the energy
theorems of Boyle and Spence."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    proof,
    text,
)

import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Bounds on the redistribution transient {#sec:results}",
        text(
            "The theorems of this section are proved in Lean, and Appendix B lists the",
            "corresponding Lean statements. The proofs printed here are condensed accounts for",
            "the reader and were not themselves machine-checked.",
        ),
        "### Creep strain of two bars {#sec:transient}",
        text(
            "If bar 2 starts at or above its steady-state stress, the bounds on the creep strains",
            "of the two bars of @eq:model are",
        ),
        tb.equation(
            "dot(epsilon)^* t <= c_2 (t) <= dot(epsilon)^* t + a(t), quad "
            "dot(epsilon)^* t - a(t) <= c_1 (t) <= dot(epsilon)^* t, quad "
            "a(t) = Z / E_2 (sigma_2 (0) - sigma_2 (t))",
            label="eq:bound",
        ),
        n.statement(
            "strain-bound",
            """Let $sigma_2^*$ be a steady-state stress and $sigma_2 (0) >= sigma_2^*$. Then
            @eq:bound holds at every instant $t$ of
            the dwell. In particular, neither creep strain deviates from the
            steady-state line $dot(epsilon)^* t$ by more than
            $a^* = Z (sigma_2 (0) - sigma_2^*) \\/ E_2$. The time at which the bar
            that sheds stress reaches a creep strain $epsilon$ is between $1 - a^* \\/ epsilon$
            and 1 times the steady-state time $epsilon \\/ dot(epsilon)^*$, and that of the bar
            that gains stress is between 1 and $1 + a^* \\/ epsilon$ times the steady-state time
            ($epsilon, dot(epsilon)^* > 0$).""",
        ),
        proof(
            f"By {n.name('one-way')}, $sigma_2 >= sigma_2^*$ and $sigma_1 <= sigma_1^*$, so that",
            "the creep rate of bar 2 is at least $dot(epsilon)^*$ and that of bar 1 at most",
            "$dot(epsilon)^*$. This gives the outer inequalities. By @eq:reduction, $c_2 - c_1 =",
            "a(t)$, which converts each outer inequality into the inner one for the other bar. At",
            "the instant at which a bar reaches $epsilon$, $dot(epsilon)^* t$ is within $a^*$ of",
            "$epsilon$, on the side given by the outer inequality for that bar, and division by",
            "$epsilon$ gives the bounds on the time.",
        ),
        text(
            "The creep strain of the bar that sheds stress is not lower than that of the",
            "steady-state solution, the creep strain of the bar that gains stress is not higher,",
            "and the two deviations add up to exactly $a(t)$. The evaluation of $a^*$ requires",
            "neither the duration of the redistribution nor any information on the creep laws",
            "beyond the steady-state stress. $a^*$ is termed the *redistribution allowance*",
            "below: it is the stress that the bar has to shed, divided by its modulus and",
            "multiplied by its follow-up factor.",
        ),
        text(
            f"{n.name('strain-bound')} follows from the known results in a few steps, and its",
            "addition to them is small. The allowance has a published counterpart:",
            "for a single point with primary load, the creep strain is exactly the steady creep",
            "strain plus $Z$ times the elastic strain of the stress drop, which corresponds to eq.",
            "(10) of [@hughes2019], given there for the total strain. In the present case the same",
            "expression is a bound for one of two materials that both creep, and the creep strain",
            "of the other is bounded by the steady-state line.",
        ),
        "### Extension to any number of bars {#sec:many}",
        text(
            'For the bars of @eq:bars let $q_"max"$ and $q_"min"$ denote the largest and the',
            "smallest elastic over-strain at the start of the dwell. The initial and the",
            'steady-state stresses carry the same load, so that $q_"max" >= 0 >= q_"min"$. The',
            "bounds are",
        ),
        tb.equation(
            'q_i - q_"max" <= c_i (t) - dot(epsilon)^* t <= q_i - q_"min"',
            label="eq:many",
        ),
        tb.equation(
            '-q_"max" <= epsilon(t) - epsilon(0) - dot(epsilon)^* t <= -q_"min", quad '
            'abs(sigma_i (t) - sigma_i^*) <= E_i (q_"max" - q_"min")',
            label="eq:many-total",
        ),
        n.statement(
            "many-bars",
            """Let every creep law be non-decreasing in stress and let the bars have a steady
            state. Then @eq:many holds for every bar at every instant $t$ of the dwell, and so
            do the two bounds of @eq:many-total, on the total strain and on every stress.
            Division of a bar into slices with its material and its initial state changes neither
            $q_"max"$ nor $q_"min"$.""",
        ),
        proof(
            "Let $h_i (t) = q_i - c_i (t) + dot(epsilon)^* t$. Subtraction of the first relation",
            "of @eq:bars at time 0 from that at time $t$ gives $(sigma_i (t) - sigma_i^*) \\/ E_i",
            "= h_i (t) + epsilon(t) - epsilon(0) - dot(epsilon)^* t$, in which the last three",
            "terms are the same for every bar. The bar with the largest $h_i$ at an instant is",
            "therefore the bar with the largest over-strain at that instant, which is not negative",
            "because the stresses at that instant and the steady-state stresses carry the same",
            "load. The stress of that bar is at or above its steady-state value, its creep rate",
            "is at least $dot(epsilon)^*$, and its $h_i$ does not increase. A finite family of",
            "functions whose largest member does not increase does not exceed its largest initial",
            "value. The Lean proof establishes this by comparison with a slowly increasing",
            'function. Hence $h_i <= q_"max"$, and in the same way $h_i >= q_"min"$, which is',
            "@eq:many. For the total strain, the identity is applied to a bar that is at or above",
            "its steady-state stress at time $t$, and then to one that is at or below it. The",
            "stress bound follows from the identity and the two bounds together.",
        ),
        text(
            'For two bars $q_"max" - q_"min"$ is the allowance $a^*$ (derived in Appendix A): the',
            "allowance is the spread of the elastic over-strains at the start of the dwell. The",
            "proof does not reduce the model to one equation, and it cannot use a monotonic",
            "redistribution of the stresses, which does not hold in general for three or more",
            "bars (@sec:tests gives an example). It orders the bars by over-strain and considers",
            "the extreme one. No factor $1 \\/ phi_i$ appears in the constant: the area fractions",
            "enter it only through the initial and the steady-state stresses. A bar that is",
            "divided into slices with its material and its initial state retains every",
            "over-strain, so that the constant is independent of the thickness of the slices. If",
            "a bar itself is made thinner, the stresses change. For Norton creep with a single",
            "exponent under a tensile load, and with area fractions that add up to 1, the",
            'steady-state stress is at most $P kappa_i \\/ kappa_"min"$ for any area fractions',
            f"({n.name('norton')}, part (i)), and the initial stress after elastic loading is at",
            'most $P E_i \\/ E_"min"$ by the same argument, so that the constant remains bounded.',
            "Here $kappa_i = A_i^(-1\\/n)$ is the creep strength of bar $i$ with the Norton",
            'coefficient $A_i$, and $kappa_"min"$ and $E_"min"$ are the smallest creep strength',
            "and the smallest modulus of the bars.",
            "The bound on the total strain concerns the quantity that is recorded in a creep test.",
        ),
        "### Single-point relaxation equation as a bound for two bars {#sec:single}",
        text(
            "The relaxation equation with primary load describes one material point whose stress",
            "relaxes, with a follow-up factor, towards the stress that is sustained by the primary",
            "load. It is published for the reference stress of a structure under combined loading",
            "[@hughes2019, eq. (8)] and was analysed in [@cakstins2026]. For bar 2 alone, with the",
            "steady-state stress $sigma_2^*$ as the primary stress and the factor $Z$ of",
            f"{n.name('reduction')}, it reads",
        ),
        tb.equation(
            "D^+ sigma_R = - E_2 / Z (f_2 (sigma_R) - f_2 (sigma_2^*)), quad "
            "sigma_R (0) = sigma_2 (0)",
            label="eq:single",
        ),
        text(
            "with $sigma_R$ continuous in time. The creep strain of this point in a dwell of",
            "length $T$ is $c_R (T) = integral_0^T f_2 (sigma_R) dif t$. For a rate $g$ that does",
            "not decrease with stress, the bounds to be established, for a start at or above",
            "$sigma_2^*$, are",
        ),
        tb.equation(
            "g(sigma_2^*) thin T <= integral_0^T g(sigma_2) dif t <= integral_0^T g(sigma_R) dif t",
            label="eq:integrals",
        ),
        n.statement(
            "upper-bound",
            """For the two bars of @eq:model let $sigma_2^*$ be a steady-state stress, let
            $sigma_R$ solve @eq:single, and let $g$ be non-decreasing in stress between $sigma_2^*$
            and $sigma_2 (0)$, such as a damage rate that does not decrease with stress. If
            $sigma_2 (0) >= sigma_2^*$, then $sigma_2 (t) <= sigma_R (t)$ throughout the dwell for
            any creep law of bar 1, @eq:integrals holds, and for $g = f_2$ it is $dot(epsilon)^* T
            <= c_2 (T) <= c_R (T)$. If $sigma_2 (0) <= sigma_2^*$, then $sigma_R (t) <= sigma_2 (t)
            <= sigma_2^*$ throughout, @eq:integrals holds with both inequalities reversed, and $c_R
            (T) <= c_2 (T) <= dot(epsilon)^* T$.""",
        ),
        proof(
            "At an instant with $sigma_2 > sigma_R$, $f_2 (sigma_2) >= f_2 (sigma_R)$, and $f_1",
            f"(sigma_1) <= f_1 (sigma_1^*) = f_2 (sigma_2^*)$ by {n.name('one-way')}. Hence",
            "$h(sigma_2) >= f_2 (sigma_R) - f_2 (sigma_2^*)$, that is, $D^+ sigma_2 <= D^+",
            f"sigma_R$, and {n.name('comparison')} gives $sigma_2 <= sigma_R$. Therefore",
            "$sigma_R >= sigma_2 >= sigma_2^*$, the right-hand side of @eq:single is not",
            "positive, and $sigma_R$ does not exceed its initial value $sigma_2 (0)$. The",
            "integrals follow from $sigma_2^* <= sigma_2 <= sigma_R <= sigma_2 (0)$. The creep",
            "strain $c_2$ is continuous, starts at zero and has the right derivative $f_2",
            "(sigma_2)$, which is bounded and measurable, so that $c_2 (T) = integral_0^T f_2",
            "(sigma_2) dif t$. The second part is the first for the mirror image of the",
            "structure, in which the load, the mismatch strain, the stresses and the creep",
            "strains change sign and $f(s)$ becomes $-f(-s)$.",
        ),
        text(
            "The bounds are on signed values. For a bar that is in tension throughout the dwell",
            "and sheds stress, the single-point equation is therefore conservative for stress",
            "and creep strain, and for creep damage if the damage rate depends on stress alone",
            "and does not decrease with it, whereas the steady state is non-conservative. For a",
            "bar that is in tension throughout the dwell and gains stress the converse holds:",
            "the steady state is conservative, and the single-point equation is a lower bound. A",
            "bar is in tension throughout if its initial and its steady-state stress are tensile",
            f"({n.name('one-way')}).",
            "The two inputs of the equation differ from the customary ones: the primary stress",
            "is the steady-state stress of the bar in the two-material structure and not the",
            "stress from a homogeneous analysis, and the follow-up factor is that of the bar",
            f"adjacent to an elastic one ({n.name('reduction')}).",
        ),
        "### Comparison with classical energy theorems {#sec:prior}",
        text(
            "Boyle and Spence consider any body under constant loads $Q$ with a creep strain",
            "rate that is monotone in stress [@boylespence1983, Sections 8.1 to 8.3]. Their",
            "Result 1 states that the elastic energy $U(sigma - sigma^*)$ of the difference",
            "between the stresses and the steady state does not increase with time. Their Result",
            "2, for a power law after elastic loading, bounds the work of the additional",
            "deflection $Delta q$ that redistribution contributes to the elastic and",
            "steady-state deflections: $U(sigma^*) - U(sigma(0)) <= lim Q dot Delta q <= (n + 2)",
            "[U(sigma^*) - U(sigma(0))]$. They remark that the estimation of this deflection is",
            "\u201cdifficult in general\u201d, and give Result 2 for the power law for that",
            "reason. For the bars of @eq:bars, $Q dot Delta q$ is $P$ times the additional total",
            "strain $Delta epsilon(t) = epsilon(t) - epsilon(0) - dot(epsilon)^* t$, and after",
            "elastic loading $U(sigma^*) - U(sigma(0)) = P S$ with $S = sum_i phi_i E_i q_i^2",
            f"\\/ (2 P)$ ({n.name('energy')} in Appendix A). @tbl:prior compares the two sets of",
            "bounds for a tensile load.",
        ),
        tables.prior(n),
        text(
            "*Cases with tighter energy bounds.* For Norton creep with a single exponent after",
            "elastic loading under a tensile load, the total strain does not lag the steady-state",
            "line at any instant",
            f'(last row of @tbl:prior), whereas {n.name("many-bars")} admits a lag of $q_"max"$.',
            'The upper bound $(n + 2) S$ of Result 2 and the present bound $-q_"min"$ are not',
            "ordered. For a thin layer on a bulk, $(n + 2) S$ is the smaller when the layer",
            "gains stress and is sufficiently thin, $phi_2 Z (sigma_2^* - sigma_2 (0)) < 2 P \\/",
            "(n + 2)$, and",
            '$-q_"min"$ is the smaller when the layer has to shed more than $2 \\/ (n + 2)$ of its',
            f"initial stress before the steady state ({n.name('energy')}, for two bars). The",
            "energy also bounds each stress. For a layer of one bar on a bulk it gives $E_2",
            f"abs(q_2)$, as does the monotonic redistribution of {n.name('one-way')}, and",
            f"{n.name('many-bars')} gives $Z E_2 abs(q_2)$. The energy theorems hold for any",
            "body, and the present bounds only for bars in parallel.",
        ),
        text(
            "*Results without a counterpart.* The following were not found in the cited sections",
            "of [@boylespence1983]: a bound for each bar separately whose constant is unchanged",
            "when a bar is divided into ever thinner slices; a bound on creep strain or on",
            "deflection at a finite time for a creep law that is not a power law; and a result",
            f"corresponding to {n.name('upper-bound')}. Related papers that were not consulted are",
            "listed in @sec:limits.",
        ),
    ]
