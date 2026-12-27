"""Section 3: the three theorems, each with its proof, then the comparison with the energy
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
        "## The bounds {#sec:results}",
        text(
            "Each theorem of this section is machine-checked in Lean, and Appendix B names",
            "the Lean theorem behind it. The proofs printed here are short accounts for the",
            "reader and were not themselves machine-checked.",
        ),
        "### Two bars {#sec:transient}",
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
            the dwell. In particular neither creep strain is ever further from the
            steady-state line $dot(epsilon)^* t$ than
            $a^* = Z (sigma_2 (0) - sigma_2^*) \\/ E_2$. The bar that sheds stress reaches a
            creep strain $epsilon$ at no less than $1 - a^* \\/ epsilon$ and no more than 1
            of the steady-state time $epsilon \\/ dot(epsilon)^*$; the bar that gains stress
            at no less than 1 and no more than $1 + a^* \\/ epsilon$ of it
            ($epsilon, dot(epsilon)^* > 0$).""",
        ),
        proof(
            f"By {n.name('one-way')}, $sigma_2 >= sigma_2^*$ and $sigma_1 <= sigma_1^*$, so bar",
            "2 creeps at least as fast as $dot(epsilon)^*$ and bar 1 at most as fast: the",
            "outer inequalities. By @eq:reduction, $c_2 - c_1 = a(t)$, which turns each outer",
            "inequality into the inner one for the other bar. At the instant at which a bar",
            "reaches $epsilon$, $dot(epsilon)^* t$ is within $a^*$ of $epsilon$, on the side",
            "that the outer inequality for that bar gives; divide by $epsilon$.",
        ),
        text(
            "The bar that sheds stress creeps more than the steady state says, the bar that",
            "gains stress creeps less, and the two departures add up to exactly $a(t)$. The",
            "bound needs neither the time the redistribution takes nor the creep laws beyond",
            "the steady-state stress. $a^*$ is called the *redistribution allowance* below:",
            "the stress the bar must shed, over its modulus, times its follow-up factor.",
        ),
        text(
            "The step from the known results is short, and for two bars this is all that",
            f"{n.name('strain-bound')} adds to them. The allowance has a published",
            "counterpart: for a single point with primary load, the creep strain is exactly",
            "the steady creep strain plus $Z$ times the elastic strain of the stress drop,",
            "which is eq. (10) of [@hughes2019] written for the total strain. Here the same",
            "expression is a bound for one of two materials that both creep, and the other",
            "is bounded by the steady-state line.",
        ),
        "### Any number of bars {#sec:many}",
        text(
            'For the bars of @eq:bars let $q_"max"$ and $q_"min"$ be the largest and the',
            "smallest elastic over-strain at the start. Both sets of stresses carry the same",
            'load, so $q_"max" >= 0 >= q_"min"$.',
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
            Cutting a bar into slices of its own material and start changes neither $q_"max"$
            nor $q_"min"$.""",
        ),
        proof(
            "Put $h_i (t) = q_i - c_i (t) + dot(epsilon)^* t$. Subtracting the first of",
            "@eq:bars at time 0 from itself at time $t$ gives",
            "$(sigma_i (t) - sigma_i^*) \\/ E_i = h_i (t) + epsilon(t) - epsilon(0) -",
            "dot(epsilon)^* t$, in which the last three terms are the same for every bar. So",
            "the bar with the largest $h_i$ at an instant is the bar with the largest",
            "over-strain at that instant, which is not negative because both sets of stresses",
            "carry the same load. That bar is at or above its steady-state stress, creeps at",
            "least as fast as $dot(epsilon)^*$, and its $h_i$ does not rise. A finite family of",
            "functions whose largest member never rises stays below its largest start value;",
            'the Lean proof shows this with a slowly rising fence. Hence $h_i <= q_"max"$,',
            'and in the same way $h_i >= q_"min"$, which is @eq:many. For the total strain,',
            "apply the identity to a bar that is at or above its steady-state stress at time",
            "$t$, and then to one that is at or below it. The stress bound follows from the",
            "identity and the two bounds together.",
        ),
        text(
            'For two bars $q_"max" - q_"min"$ is the allowance $a^*$ (derived in',
            "Appendix A): *the allowance is the spread of the elastic over-strains at the",
            "start.* The proof does not reduce the model to one equation, and it cannot use",
            "one-way movement of the stresses, which fails for three or more bars",
            "(@sec:tests has an example). It orders the bars by over-strain and follows the",
            "extreme one. No factor $1 \\/ phi_i$ appears in the constant: the shares enter it",
            "only through the stresses at the start and in the steady state. A bar cut into",
            "slices of its own material and start keeps every over-strain, so the constant stays",
            "the same however thin the slices are. If a bar is itself made thinner, the",
            "stresses change. For Norton creep, with shares that add up to 1, the steady-state",
            'stress is at most $P kappa_i \\/ kappa_"min"$ whatever the shares',
            f"({n.name('norton')}, part (i)), and the start stress after elastic loading is at",
            'most $P E_i \\/ E_"min"$ in the same way, so the constant stays bounded. The bound on',
            "the total strain is the one a creep test sees.",
        ),
        "### The single-point equation as a bound {#sec:single}",
        text(
            "The relaxation equation with primary load describes one material point whose",
            "stress relaxes, with a follow-up factor, towards the stress that the primary",
            "load sustains. It is given publicly for the reference stress of a structure",
            "under combined loading [@hughes2019, eq. (8)] and was the subject of Part I",
            "[@cakstins2026]. Take it for bar 2 alone, with the steady-state stress",
            f"$sigma_2^*$ as the primary stress and the factor $Z$ of {n.name('reduction')}:",
        ),
        tb.equation(
            "D^+ sigma_R = - E_2 / Z (f_2 (sigma_R) - f_2 (sigma_2^*)), quad "
            "sigma_R (0) = sigma_2 (0)",
            label="eq:single",
        ),
        text(
            "with $sigma_R$ continuous in time. The creep strain of this point is",
            "$c_R (T) = integral_0^T f_2 (sigma_R) dif t$. For any rate $g$ that does not fall",
            "with stress the claim is",
        ),
        tb.equation(
            "g(sigma_2^*) thin T <= integral_0^T g(sigma_2) dif t <= integral_0^T g(sigma_R) dif t",
            label="eq:integrals",
        ),
        n.statement(
            "upper-bound",
            """Let $sigma_2^*$ be a steady-state stress, let $sigma_R$ solve @eq:single, and let
            $g$ be non-decreasing in stress between $sigma_2^*$ and $sigma_2 (0)$, such as a damage
            rate that does not fall with stress. If $sigma_2 (0) >= sigma_2^*$, then $sigma_2 (t)
            <= sigma_R (t)$ throughout the dwell, whatever the creep law of bar 1, @eq:integrals
            holds, and for $g = f_2$ it is $dot(epsilon)^* T <= c_2 (T) <= c_R (T)$. If $sigma_2
            (0) <= sigma_2^*$, then $sigma_R (t) <= sigma_2 (t) <= sigma_2^*$ throughout,
            @eq:integrals holds with both signs reversed, and $c_R (T) <= c_2 (T) <= dot(epsilon)^*
            T$.""",
        ),
        proof(
            "At an instant with $sigma_2 > sigma_R$, $f_2 (sigma_2) >= f_2 (sigma_R)$, and $f_1",
            f"(sigma_1) <= f_1 (sigma_1^*) = f_2 (sigma_2^*)$ by {n.name('one-way')}. So",
            "$h(sigma_2) >= f_2 (sigma_R) - f_2 (sigma_2^*)$, that is, $D^+ sigma_2 <= D^+",
            f"sigma_R$, and {n.name('comparison')} gives $sigma_2 <= sigma_R$. So $sigma_R >=",
            "sigma_2 >= sigma_2^*$, the right-hand side of @eq:single is not positive, and",
            "$sigma_R$ never rises above its start $sigma_2 (0)$. The integrals follow from",
            "$sigma_2^* <= sigma_2 <= sigma_R <= sigma_2 (0)$. The creep strain $c_2$ is",
            "continuous, starts at zero and has the right derivative $f_2 (sigma_2)$, which is",
            "bounded and measurable, so $c_2 (T) = integral_0^T f_2 (sigma_2) dif t$. The second",
            "part is the first for the mirror image of the structure, in which the load, the",
            "mismatch strain, the stresses and the creep strains change sign and $f(s)$ becomes",
            "$-f(-s)$.",
        ),
        text(
            "For the bar that sheds stress the single-point equation is therefore",
            "conservative for stress and creep strain, and for damage if the damage rate does",
            "not fall with stress, and the steady state is non-conservative. For the bar that",
            "gains stress it is the other way round: the steady state is conservative and the",
            "single-point equation is a lower bound. Its two inputs are not the usual ones:",
            "the primary stress is the steady-state stress of the bar in the two-material",
            "structure, not the stress from a homogeneous analysis, and the follow-up factor",
            "is the elastic one of the two bars.",
        ),
        "### Against the energy theorems of Boyle and Spence {#sec:prior}",
        text(
            "Boyle and Spence treat any body under constant loads $Q$, with a creep strain",
            "rate that is monotone in stress [@boylespence1983, Sections 8.1 to 8.3]. Their",
            "Result 1 says that the elastic energy $U(sigma - sigma^*)$ of the difference",
            "between the stresses and the steady state never rises. Their Result 2, for a",
            "power law after elastic loading, bounds the work of the extra deflection",
            "$Delta q$ that redistribution adds to the elastic and steady-state deflections:",
            "$U(sigma^*) - U(sigma(0)) <= lim Q dot Delta q <= (n + 2) [U(sigma^*) -",
            "U(sigma(0))]$. They remark that to estimate this deflection is \u201cdifficult in",
            "general\u201d, and give Result 2 for the power law for that reason. For the bars of",
            "@eq:bars, $Q dot Delta q$ is $P$ times the extra total strain",
            "$Delta epsilon(t) = epsilon(t) - epsilon(0) - dot(epsilon)^* t$, and after elastic",
            "loading $U(sigma^*) - U(sigma(0)) = P S$ with",
            f"$S = sum_i phi_i E_i q_i^2 \\/ (2 P)$ ({n.name('energy')} in Appendix A).",
            "@tbl:prior sets the two sets of bounds side by side, for a tensile load.",
        ),
        tables.prior(n),
        text(
            "*Where theirs is tighter.* For Norton creep after elastic loading, their lower",
            "bound says that the measured strain never lags the steady-state line;",
            f'{n.name("many-bars")} allows a lag of $q_"max"$. Their upper bound $(n + 2) S$',
            'and the bound $-q_"min"$ here are not ordered. For a thin layer on a bulk,',
            "$(n + 2) S$ is the smaller when the layer gains stress and is thin enough,",
            "$phi_2 Z (sigma_2^* - sigma_2 (0)) < 2 P \\/ (n + 2)$, and",
            '$-q_"min"$ is the smaller when the layer must shed more than',
            f"$2 \\/ (n + 2)$ of its start stress before the steady state ({n.name('energy')},",
            "for two bars). The energy also bounds each stress. For a layer of one bar on a bulk",
            "it gives $E_2 abs(q_2)$, as the one-way movement does, and",
            f"{n.name('many-bars')} gives $Z E_2 abs(q_2)$.",
            "Their theorems hold for any body, and the bounds here only for bars in parallel.",
        ),
        text(
            "*What was not found there:* a bound for each bar separately whose constant stays the",
            "same when a bar is cut into ever thinner slices; a bound on creep strain or on",
            "deflection at a finite time for a creep law that is not a power law; and anything",
            f"like {n.name('upper-bound')}. Related papers that were not read are listed in",
            "@sec:limits.",
        ),
    ]
