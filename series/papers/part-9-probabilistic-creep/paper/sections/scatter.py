"""Section 3: how a component passes on the scatter of the casts."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Scatter of creep damage in a component {#sec:scatter}",
        "### Damage ratio of two casts",
        n.statement(
            "between",
            f"""Two components under the conditions of {n.name("cast")} differ only in their casts,
            which have the ratios $k, y$ and $k', y'$, all positive. In the reference material the
            damage $D(t)$ at the position does not decrease and the mean damage rate $D(t) \\/ t$
            does not increase for $t > 0$. Then at every time $T > 0$""",
            """$display(min(k/k', y/y') thin D_(k, y) (T) <= D_(k', y') (T) <= max(k/k', y/y') thin
            D_(k, y) (T) .)$""",
            """The damage $D_(k', y') (T)$ is $k \\/ k'$ times $D_(k, y) (T)$ if $D$ is
            proportional to time, and $y \\/ y'$ times $D_(k, y) (T)$ if $D$ is constant for $t >
            0$.""",
        ),
        proof(
            text(
                "Let $t = y T \\/ k$, $t' = y' T \\/ k'$ and $b = t' \\/ t$. Since $D$ does not",
                "decrease and $D(t) \\/ t$ does not increase, $min(1, b) D(t) <= D(t') <= max(1,",
                f"b) D(t)$. By {n.name('cast')} the ratio of the damages is $(y \\/ y') D(t')",
                "\\/ D(t)$, and $(y \\/ y') thin b = k \\/ k'$.",
            )
        ),
        text(
            "The two limits correspond to the two classical types of loading. Under a primary",
            "load that maintains the stress and the damage rate, damage scatters as the inverse of",
            "the rupture life.",
            "Under a strain-controlled load whose stress relaxes completely, every cast",
            "accumulates the same creep strain, and if the ductility of a cast does not depend",
            "on the stress, its damage scatters as the inverse of that ductility. Under the",
            "conditions of the theorem every other component lies between the two. If one of the",
            "casts is the reference material itself, the damage of a cast is at most $f$ times",
            "that of the reference material, where",
        ),
        tb.equation("f = max(1/k, 1/y)", label="eq:factor"),
        text(
            "is the *scatter factor* of the cast. It follows from a single creep test.",
        ),
        "### Weights of life and ductility",
        n.statement(
            "weights",
            """Let $D$ be differentiable at the time $t = y T \\/ k$ with $D(t) > 0$, for positive
            $T$, $k$ and $y$, and let $kappa = t D'(t) \\/ D(t)$. Then""",
            """$display(dif ln D_(k, y) (T) = - kappa dif ln k - (1 - kappa) dif ln y .)$""",
            """If $D$ does not decrease and $D(t) \\/ t$ does not increase for $t > 0$, then $0 <=
            kappa <= 1$.""",
        ),
        proof(
            text(
                f"By {n.name('cast')}, $ln D_(k, y) (T) = ln D(e^(ln y - ln k) T) - ln y$. The",
                "derivative of the first term with respect to $ln y - ln k$ is $kappa$.",
            )
        ),
        text(
            "The weight of life $kappa$ is obtained from the reference solution at the time $y T",
            "\\/ k$. It depends on the component, its load and the time, and on the cast only",
            "through this time. It states which property of",
            "the cast matters: the life with the weight $kappa$ and the ductility with the",
            "weight $1 - kappa$. If the cast is described by its creep rate ratio $v \\/ v_0 = y",
            "\\/ k$ and its ductility ratio instead, the same relation is",
        ),
        tb.equation("dif ln D_(k, y) (T) = kappa dif ln v / v_0 - dif ln y .", label="eq:rate"),
        text(
            "Where the damage rate has fallen below its mean value up to the time considered,",
            "$kappa < 1$ and the damage is more sensitive to the ductility than to the creep rate.",
            "This is the case under stress relaxation if the damage rate depends on the stress",
            "alone and increases with it. The influence of the random inputs on the damage of",
            "an AGR tubeplate, which Zentuti et al. [@zentuti2020] determined by a numerical",
            "sensitivity analysis, has the same order.",
        ),
        "### Variance of the logarithm of the damage",
        text(
            "The scatter of a positive quantity is measured by the variance or by the standard",
            'deviation of its natural logarithm. $"Var"$ denotes the variance, $"Cov"$ the',
            "covariance, and $Delta$ the difference of a quantity between two casts.",
        ),
        n.statement(
            "variance",
            """The ratios $k > 0$ and $y > 0$ of a cast are random, with any joint distribution for
            which $ln k$ and $ln y$ have finite variances. In the reference material the damage
            $D(t)$ is positive and does not decrease, and $D(t) \\/ t$ does not increase, for $t >
            0$. Then at every time $T > 0$""",
            """$display("Var" ln D_(k, y) (T) <= "Var" ln k + "Var" ln y .)$""",
        ),
        proof(
            text(
                f"For two casts drawn independently, {n.name('between')} gives $abs(Delta ln D_(k,",
                "y)) <= max(abs(Delta ln k), abs(Delta ln y))$, so that $(Delta ln D_(k, y))^2 <=",
                "(Delta ln k)^2 + (Delta ln y)^2$. The mean of the squared difference of two",
                "independent draws is twice the variance.",
            )
        ),
        text(
            "The bound requires no knowledge of the component except that the mean damage rate",
            "does not increase, and none of the correlation between life and ductility. If the",
            "damage follows a power of time the variance is known exactly.",
        ),
        n.statement(
            "power",
            """In the reference material the damage is $D(t) = c thin t^kappa$ for $t > 0$, with $c
            > 0$ and any real $kappa$. The ratios $k > 0$ and $y > 0$ are random, with any joint
            distribution for which $ln k$ and $ln y$ have finite variances. Then at every time $T >
            0$""",
            """$display("Var" ln D_(k, y) (T) = kappa^2 "Var" ln k + (1 - kappa)^2 "Var" ln y + 2
            kappa (1 - kappa) "Cov"(ln k, ln y) .)$""",
        ),
        proof(
            text(
                f"By {n.name('cast')}, $ln D_(k, y) (T) = ln (c thin T^kappa) - kappa ln k - (1 -",
                "kappa) ln y$, and the variance of a linear combination is as stated.",
            )
        ),
        text(
            "For a general curve $D(t)$ this formula, with $kappa$ taken at the time considered,",
            "is an approximation for casts whose ratios are close to one, because the tangent in",
            "logarithmic coordinates is a power of time. Its accuracy for real casts is examined",
            "in @sec:application. Unless $ln k - ln y$ is constant, the right-hand side has its",
            "lowest value at",
        ),
        tb.equation(
            """kappa_* = ("Var" ln y - "Cov"(ln k, ln y)) / ("Var" ln k + "Var" ln y - 2 "Cov"(ln k,
            ln y)) .""",
            label="eq:least",
        ),
        text(
            "If $ln k$ and $ln y$ are negatively correlated, $0 < kappa_* < 1$. Damage that grows",
            "as the power $kappa_*$ of time then scatters less than both the life and the",
            "ductility, because casts with a long life tend to have a low ductility.",
        ),
        "### Reference stress and redistribution time {#sec:time}",
        text(
            "The weight of life of a component varies with time while the stress redistributes. A",
            "time scale of this process is required to compare components, loads and materials.",
            "The *reference stress* of a component under the load $F$ is defined by [@webster1994]",
        ),
        tb.equation('sigma_"ref" = F / F_"L" thin sigma_"y" ,', label="eq:reference"),
        text(
            'where $F_"L"$ is the limit load, that is, the load at which a component of the same',
            "shape collapses if it is made of a rigid, perfectly plastic material with the yield",
            'stress $sigma_"y"$. The limit load is proportional to $sigma_"y"$. The reference',
            "stress is therefore independent of the yield stress and proportional to the load. The",
            "*redistribution time* of a component made of the reference material is",
        ),
        tb.equation(
            't_"red" = sigma_"ref" / (E thin v_0 (sigma_"ref")) ,', label="eq:redistribution"
        ),
        text(
            "with the elastic modulus $E$ and the minimum creep rate $v_0$ of the reference",
            'material as a strain per unit time. In a creep test at the stress $sigma_"ref"$, the',
            "creep strain accumulated in this time at the minimum creep rate is equal to the",
            'elastic strain $sigma_"ref" \\/ E$ [@webster1994]. Time scales of this kind for the',
            "redistribution of stress were examined in [@calladine1969; @bill1969]. A cast creeps",
            "$y \\/ k$ times as fast as the reference material, so that its own redistribution",
            'time is $k t_"red" \\/ y$. If the creep and damage rates are powers of the stress and',
            "the component is under loads alone, without thermal strains, prescribed displacements",
            "or creep strain at time 0, the time enters the scatter of the damage only through the",
            'ratio $T \\/ t_"red"$.',
        ),
        n.statement(
            "level",
            f"""A component is under the conditions of {n.name("cast")}, and its strains and
            displacements are small. The creep rate and the damage rate of its reference material
            depend on the stress and the position alone, and multiplication of the stress by any
            factor $q > 0$ multiplies the creep rate by $q^n$ and the damage rate by $q^m$, with
            real $n$ and $m$. A second component of the same shape carries $lambda_F$ times the
            loads. Its reference material has $lambda_E$ times the elastic modulus and the same
            Poisson's ratio and, at the same stress and position, creeps at $lambda_v$ times the
            rate and is damaged at $lambda_D$ times the rate. Its thermal strains, its prescribed
            displacements and its creep strains at time 0 are $lambda_F \\/ lambda_E$ times those of
            the first component. The four factors are positive. The redistribution times of
            @eq:redistribution at one position are $t_"red"$ in the first and $tilde(t)_"red"$ in
            the second component, for the reference stresses $sigma_"ref" > 0$ and $lambda_F thin
            sigma_"ref"$. Let $T > 0$ and $tilde(T) \\/ tilde(t)_"red" = T \\/ t_"red"$. Then the
            stresses in the second component at the time $tilde(T)$ are $lambda_F$ times those in
            the first at the time $T$. The damages $D_(k, y)$ and $tilde(D)_(k, y)$ of a cast at the
            same position of the first and the second component satisfy""",
            """$display(tilde(D)_(k, y) (tilde(T)) = Lambda thin D_(k, y) (T))$""",
            """with a number $Lambda > 0$ that is the same for all $k, y > 0$. The weight of life,
            where it is defined, is the same in the second component at the time $tilde(T)$ as in
            the first at the time $T$. If the damage $D(t)$ in the first component is positive for
            $t > 0$ and the ratios $k > 0$ and $y > 0$ are random, with any joint distribution,
            $ln D_(k, y) (T)$ and $ln tilde(D)_(k, y) (tilde(T))$ have the same variance.""",
        ),
        proof(
            text(
                "Let $sigma(t)$, $c(t)$ and $u(t)$ be the stress, creep strain and displacement",
                "of the first component and $g = lambda_F^(n - 1) thin lambda_E thin lambda_v$.",
                "The fields $lambda_F thin sigma(g t)$, $(lambda_F \\/ lambda_E) thin c(g t)$",
                "and $(lambda_F \\/ lambda_E) thin u(g t)$ are in equilibrium with the loads of",
                "the second component, because the strains are small. They satisfy its elastic",
                "law, have its thermal strains and prescribed displacements, and begin with its",
                "creep strains at time 0. Their creep rate is $(lambda_F \\/ lambda_E) thin g",
                "thin dot(c) (g t) = lambda_v thin lambda_F^n thin dot(c) (g t)$, which is the",
                "creep rate of its reference material at the stress $lambda_F thin sigma(g t)$.",
                "As the solution is unique, these fields are the history of the second",
                "component. The damage rate is $lambda_D thin lambda_F^m$ times that of the",
                "first component at the time $g t$, so that the damage of the second reference",
                "material is $tilde(D)(t) = Lambda D(g t)$ with $Lambda = lambda_D thin",
                "lambda_F^m \\/ g$. By",
                '@eq:redistribution $t_"red" \\/ tilde(t)_"red" = g$, hence $g thin tilde(T) = T$.',
                f"{n.name('cast')} gives the relation for every cast. A constant factor changes",
                "neither the weight of life nor the variance of the logarithm.",
            )
        ),
        text(
            "The scaling of the solution is that of dimensional analysis and is not new. Its",
            "consequence for a component under loads alone, without thermal strains, prescribed",
            "displacements or creep strain at time 0, is that the weight of life at a position,",
            "and the scatter for given casts, are each one curve against",
            '$t \\/ t_"red"$ for all load levels, elastic moduli and creep rates.',
            "The shape, the load distribution, Poisson's ratio and the creep and damage laws,",
            "except for constant factors, are the same. The same holds for a bar at constant",
            "strain with its strain in place of the load. Thermal strains and prescribed",
            "displacements that cause stress in addition to a load do not usually change with",
            "the load, and the curves then in general depend on the load level. The magnitude of",
            "the damage, and with it the failure probability, contains the factor $Lambda$ and",
            "depends on the load level. Any other stress that is proportional to the load would",
            "serve equally in @eq:redistribution. For a component that carries no load, the",
            "initial stress at the position considered is used as the reference stress.",
        ),
    ]
