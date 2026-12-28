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
    ]
