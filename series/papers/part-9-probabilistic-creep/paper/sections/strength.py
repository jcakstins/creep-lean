"""Section 4: one strength for each cast."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, sig, text

from facts import facts
from part9 import steel


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    return [
        "## Single-strength model {#sec:strength}",
        "### Definition",
        text(
            "The preceding results hold for any joint distribution of $k$ and $y$. This section",
            "considers a model for its origin. Within the range of the tests, creep rate and",
            "rupture life are described by powers of the stress. The hypothesis is that the",
            "casts differ in a single property, the *strength* $S$: the creep rate and the life",
            "of a cast at the stress $sigma$ are those of the reference material at the stress",
            "$sigma \\/ S$. Normalisation of the stress by a strength of the cast is established",
            "practice for the correlation of creep data, for example with the tensile strength",
            "of the cast [@sikka1977; @wilshire2008]. The strength used here is not measured",
            "separately but follows from the creep test itself.",
        ),
        n.statement(
            "strength",
            """The cast $i$ has the creep rate $a_i sigma^n$ and the life $b_i sigma^(-m)$ at every
            stress $sigma > 0$, with $a_i > 0$, $b_i > 0$, $n > 0$ and any real $m$. The following
            statements are equivalent. (i) There are a reference material with the creep rate $A
            sigma^n$ and the life $B sigma^(-m)$, $A, B > 0$, and a strength $S_i > 0$ of each cast,
            such that the creep rate and the life of the cast at every stress $sigma > 0$ are those
            of the reference material at $sigma \\/ S_i$. (ii) The points of all casts at all
            stresses lie on a single curve of life against creep rate. (iii) The product $b_i thin
            a_i^(m\\/n)$ is the same for all casts.""",
        ),
        proof(
            text(
                "If (i) holds, elimination of $sigma \\/ S_i$ gives $L = B (v \\/ A)^(-m\\/n)$ for",
                "every cast, which is (ii). If (ii) holds, each cast has the creep rate 1 at some",
                "stress, where its life is $b_i thin a_i^(m\\/n)$, and a single curve has a single",
                "value there. If (iii) holds, $A = 1$, $S_i = a_i^(-1\\/n)$ and $B = b_i thin",
                "a_i^(m\\/n)$ satisfy (i).",
            )
        ),
        text(
            "The curve in (ii) is the Monkman–Grant relation [@monkman1956], $L prop",
            "v^(-m\\/n)$. For casts with the same exponents $n$ and $m$, a Monkman–Grant relation",
            "that is common to all casts is therefore equivalent to a single strength for each",
            "cast, and the deviation of the casts from that relation measures the error of the",
            "model.",
        ),
        "### Scatter of creep tests",
        n.statement(
            "testscatter",
            """The strength $S > 0$ of a cast is random and $ln S$ has a finite variance. For real
            $n$ and $m$, the creep rate ratio is $S^(-n)$ and the life ratio is $k = S^m$. Then the
            ductility ratio is $y = S^(m - n)$, and the standard deviations of the logarithms of
            creep rate ratio, life ratio and ductility ratio are $abs(n)$, $abs(m)$ and $abs(m -
            n)$ times that of $ln S$.""",
        ),
        proof(
            text(
                "The ductility ratio is the product of the creep rate ratio and the life ratio, $y",
                "= S^(-n) S^m$. The logarithms of the three ratios are $-n ln S$, $m ln S$ and $(m",
                "- n) ln S$. The standard deviation of a multiple $c$ of a random variable is",
                "$abs(c)$ times that of the variable.",
            )
        ),
        text(
            f"For Type 304 steel at 593 °C the mean laws have $n = {steel.RATE_EXPONENT:.3f}$ and",
            f"$m = {steel.LIFE_EXPONENT:.3f}$ [@mcafee1980]. A cast with a strength 10 % above the",
            f"mean has {sig(1.1**steel.LIFE_EXPONENT, 2)} times the mean life and",
            f"{sig(1.1 ** (steel.LIFE_EXPONENT - steel.RATE_EXPONENT), 2)} times the mean",
            "ductility. The model accounts for two known features of the data: the large scatter",
            "in life for moderate differences in strength, and the tendency of casts with a long",
            "life to have a low ductility, since $m < n$.",
        ),
        "### Scatter of the damage in a component",
        n.statement(
            "worst",
            """A cast has the strength $S > 0$, with $k = S^m$ and $y = S^(m - n)$ for $n > 0$ and
            any real $m$. Let $D$ be differentiable at the time $t = S^(-n) T$ with $D(t) > 0$, for
            $T > 0$, and let $kappa$ be the weight of life at that time. Then""",
            """$display((dif ln D_(k, y) (T)) / (dif ln S) = n (1 - m/n - kappa) .)$""",
            """A cast with a slightly higher strength has less damage if $kappa > 1 - m \\/ n$ and
            more damage if $kappa < 1 - m \\/ n$.""",
        ),
        proof(
            text(
                f"By {n.name('weights')} the derivative is $-kappa m - (1 - kappa)(m - n)$.",
            )
        ),
        text(
            "If $0 < m < n$, as for the steel considered here, the cast with the lowest strength",
            "is hence not the most damaged cast in every component. Where the stress is",
            "maintained, a low strength is adverse because the life is short. Where the stress",
            "relaxes nearly completely, a high strength is adverse because the ductility is low.",
            "The proposition concerns small differences in strength. A considerably stronger",
            "cast is read at an earlier time, where the weight of life can be higher. At the",
            "weight",
        ),
        tb.equation("kappa_0 = 1 - m/n", label="eq:cancel"),
        text(
            f"the two effects cancel. For the mean laws above $kappa_0 = {f.least_weight:.2f}$.",
        ),
        n.statement(
            "scatter",
            """The strength $S > 0$ of a cast is random and $ln S$ has a finite variance, with $k =
            S^m$ and $y = S^(m - n)$ for real $n$ and $m$. Let $s_D$ and $s_S$ be the standard
            deviations of $ln D_(k, y) (T)$ and $ln S$, for $T > 0$. (i) If in the reference
            material the damage $D(t)$ is positive and does not decrease, and $D(t) \\/ t$ does not
            increase, for $t > 0$, then $s_D <= max(abs(m), abs(m - n)) thin s_S$. (ii) If in the
            reference material $D(t) = c thin t^kappa$ for $t > 0$, with $c > 0$, any real $kappa$
            and $n != 0$, then""",
            """$display(s_D = abs(n (1 - kappa) - m) thin s_S .)$""",
            """If $s_S > 0$, this is zero if and only if $kappa = 1 - m \\/ n$.""",
        ),
        proof(
            text(
                f"(i) By {n.name('between')} the logarithms of the damages of two casts differ",
                "by at most the larger of $abs(Delta ln k) = abs(m) abs(Delta ln S)$ and",
                "$abs(Delta ln y) = abs(m - n) abs(Delta ln S)$, and the variance is half the",
                f"mean squared difference. (ii) By {n.name('cast')} $ln D_(k, y) (T)$ is a",
                "constant plus $(n (1 - kappa) - m) ln S$.",
            )
        ),
        text(
            "If the mean damage rate does not increase, the scatter of the damage in a component",
            "is therefore at most that of the life or of the ductility in the creep test,",
            "whichever is larger. It vanishes, although the casts differ, if the damage grows as",
            "the power $kappa_0$ of time. The following case comes close to this condition. The",
            "bar has the elastic modulus $E$ and creeps at the rate $A sigma^n$ at the stress",
            "$sigma$.",
        ),
        n.statement(
            "heldbar",
            """A bar of the reference material is loaded to the stress $sigma_0 > 0$ and then held
            at constant strain, so that $dot(sigma) = -E A sigma^n$. The life at constant stress is
            $L_0 = B sigma^(-m)$. Let $E, A, B > 0$ and $0 < m < n - 1$. The stress is""",
            """$display(sigma(t) = sigma_0 [1 + (n - 1) E A sigma_0^(n - 1) t]^(-1\\/(n - 1))
            .)$""",
            """The damage $D(t) = integral_0^t dif s \\/ L_0 (sigma(s))$ does not decrease and
            $D(t) \\/ t$ does not increase for $t > 0$. The weight of life tends to $1 - m \\/ (n -
            1)$ as $t -> infinity$. For a cast with the strength $S > 0$, $k = S^m$ and $y = S^(m -
            n)$, the sensitivity $n (1 - m \\/ n - kappa)$ of the damage at the time $T$ to
            strength tends to $m \\/ (n - 1)$ as $T -> infinity$.""",
        ),
        proof(
            text(
                "The derivative of the stated stress is $-E A sigma^n$. With $x = 1 + (n - 1) E",
                "A sigma_0^(n - 1) t$ and $p = 1 - m \\/ (n - 1) > 0$, integration of the damage",
                "rate gives $D prop x^p - 1$ and $kappa = p (1 - 1 \\/ x) \\/ (1 - x^(-p))$,",
                f"which tends to $p$. The stress does not increase, so that {n.name('slowing')}",
                f"applies. The last statement follows from {n.name('worst')}.",
            )
        ),
        text(
            "In the creep test the logarithm of the damage changes by $-m$ times that of the",
            "strength, and in the bar held at constant strain ultimately by $m \\/ (n - 1)$ times.",
            "The sensitivity to strength is thus lower by the factor $n - 1$, which is",
            f"{sig(steel.RATE_EXPONENT - 1, 2)} for the mean laws of Type 304 steel. A cast that",
            "creeps faster accumulates more creep strain early in the hold, but its stress",
            "relaxes sooner, and the two effects nearly compensate each other. This is an",
            "analytical explanation for a lower scatter of creep damage under strain-controlled",
            "loading than in creep tests.",
        ),
        "### Failure probability",
        n.statement(
            "failure",
            f"""Under the conditions of {n.name("cast")}, let the damage $D(t)$ in the reference
            material not decrease and $D(t) \\/ t$ not increase for $t > 0$, and let $0 < d < 1$ be
            the damage at the time $T > 0$. Let $0 < m
            < n$, and let a cast have the strength $S > 0$, with $k = S^m$ and $y = S^(m - n)$. If
            its damage at the time $T$ is 1 or more, then""",
            """$display(S <= d^(1\\/m) quad "or" quad S >= d^(-1\\/(n - m)) .)$""",
            """For every distribution of the strength, the probability of a damage of 1 or more is
            at most the probability that the strength satisfies one of these two inequalities.""",
        ),
        proof(
            text(
                f"By {n.name('between')}, with the reference material as the first cast, $1 <=",
                "D_(k, y) (T) <= max(S^(-m), S^(n - m)) thin d$. One of the two terms is",
                "therefore at least $1 \\/ d$.",
            )
        ),
        text(
            "The first limit corresponds to rupture of a weak cast and the second to exhaustion of",
            "the ductility of a strong cast. The bound requires the damage of the reference",
            "material at one time and the distribution of a single variable.",
        ),
    ]
