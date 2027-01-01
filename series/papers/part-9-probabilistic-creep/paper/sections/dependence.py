"""Section 6: creep rate and ductility with an unknown dependence."""

from __future__ import annotations

import math

from paperkit import Context, proof, text

from facts import facts, lower

# the mean rank correlation of the average creep rate and the last recorded strain: Table 1 of
# Zentuti et al. 2018
REPORTED = 0.545
STILL = 0.08


def _limits(p: float) -> tuple[float, float]:
    """The rank correlations between which the bound p is attained."""
    return 2 * p**3 - 1, 1 - 6 * p * (1 - p)


def section(paper: Context) -> list:
    n, casts = paper.numbered, facts(paper).results["casts"]
    measured = casts["rank correlation of speed and ductility"]
    largest = math.floor(100 * (1 - math.sqrt(1 - 2 * (1 - measured) / 3)) / 2) / 100
    assert measured <= _limits(largest)[1]
    assert all(low <= REPORTED <= high for low, high in map(_limits, (0.01, STILL)))
    return [
        "## Unknown dependence of creep rate and ductility {#sec:dependence}",
        "### Sharp bound on the failure probability",
        text(
            "Creep rate and ductility are often known as two separate distributions, from",
            "different test programmes. A Monte Carlo analysis then requires an assumption on",
            "their dependence. In this section the ductility $delta$ of a cast is a single",
            "number, independent of the state. The cast creeps at $a$ times the rate of the",
            "reference material in the same state, and *failure* means that the equivalent creep",
            "strain at the position considered reaches $delta$. The assumptions of steady",
            "operation, of no yielding and of a unique solution (@sec:model) apply. $P(dot.c)$",
            "denotes the probability of an event.",
        ),
        n.statement(
            "anylink",
            """The loads, the temperature and the thermal strains of a component are steady, and
            $x(t)$ is the equivalent creep strain accumulated at a position in the reference
            material up to the time $t$, for all $t >= 0$. Then the creep strain of a cast with the
            creep factor $a > 0$ at the time $T >= 0$ is $x(a T)$, which does not decrease with
            $a$. Let $a$ and $delta$ be random with given distributions, and let""",
            """$display(p^* = min(1, thin inf_xi thick [P(x(a T) > xi) + P(delta <= xi)]) ,)$""",
            """with the infimum over all creep strains $xi$. For every dependence between $a$ and
            $delta$ the failure probability $P(delta <= x(a T))$ is at most $p^*$, and there is a
            dependence for which it equals $p^*$. If $a_0 > 0$ and $delta_0$ satisfy $x(a_0 T) <
            delta_0$, the failure probability is for every dependence at most $P(a > a_0) + P(delta
            < delta_0)$.""",
        ),
        proof(
            text(
                f"The first part is {n.name('cast')} for the creep strain. If $delta <= x(a T)$,",
                "then for every $xi$ either $x(a T) > xi$ or $delta <= xi$, which gives the",
                "upper limit. For the last statement $xi = x(a_0 T)$ is chosen. For attainment,",
                "casts are ordered by creep strain and by ductility, and the ranks are shifted",
                "against each other by $p^*$: the share $p^*$ of the casts with the highest",
                "creep strains receives the lowest ductilities. No strain level separates a pair",
                "of this group, because the share of casts on the wrong side of every level is",
                "at least $p^*$.",
            )
        ),
        text(
            "The bound for a sum of two random variables with unknown dependence was given by",
            "Makarov [@makarov1982] and Rüschendorf [@rueschendorf1982], and its attainment by a",
            "shift of the ranks is also known [@frank1987]. The contribution here is that one",
            "solution for the reference material provides it for a creeping component, for all",
            "distributions of the creep factor. The bound and its attainment require only that",
            "$x(t)$ does not decrease. For a ductility that depends on the state they hold with",
            "the damage $D(t)$ of the reference material in place of $x(t)$, the creep rate",
            "ratio $y \\/ k$ in place of $a$ and the ductility ratio $y$ in place of $delta$.",
            "The last statement has a practical form. If a deterministic assessment with a creep",
            "rate exceeded by 2 % of the casts and a ductility below which lie 2 % of the casts",
            "predicts no failure, the failure probability is at most 4 %, irrespective of any",
            "correlation.",
        ),
        "### Effect of a correlation",
        text(
            "Casts that creep fast tend to have a high ductility. The rank correlation of the",
            f"two is {casts['rank correlation of speed and ductility']:.2f} for the",
            f"{casts['number']} casts considered here, and a mean value of {REPORTED:.2f} was",
            "reported for Type 316H steel [@zentuti2018]. It is plausible that this positive",
            "correlation reduces the failure probability, and its omission is described as",
            "conservative in [@chavoshi2021design]. Whether this holds depends on",
            "what is known about the dependence.",
        ),
        n.statement(
            "correlation",
            f"""Under the conditions of {n.name("anylink")}, let the distributions of $a$ and
            $delta$ be continuous, so that no single value has a positive probability. For every
            number $r$ with""",
            """$display(2 (p^*)^3 - 1 <= r <= 1 - 6 p^* (1 - p^*))$""",
            """there is a dependence between $a$ and $delta$ with Spearman's rank correlation $r$
            for which the failure probability equals $p^*$.""",
        ),
        proof(
            text(
                "The shift of the ranks by $p^*$ has the correlation $1 - 6 p^* (1 - p^*)$. The",
                "order of the pairs that do not fail is immaterial for the failure probability.",
                "Reversal of the ductility ranks among the lowest share $c$ of the casts reduces",
                "the correlation by $2 c^3$, for any $c$ up to $1 - p^*$.",
            )
        ),
        text(
            "A measured rank correlation $r$ therefore does not exclude the least favourable",
            "failure probability $p^*$ if it lies in this interval, which is wide at small",
            f"probabilities. Its upper limit is {lower(_limits(0.01)[1], 3)} for $p^* = 0.01$ and",
            f"{lower(_limits(STILL)[1], 3)} for $p^* = {STILL}$. The mean value reported for Type",
            "316H steel lies in both intervals, and the value of the casts considered here lies in",
            f"the interval up to $p^* = {largest:.2f}$. In this range the correlation describes",
            "mainly the casts that do not fail, and a failure probability below $p^*$ requires",
            "that the form of the dependence is known or assumed, as in the following case. For",
            "a coefficient outside the interval the proposition makes no statement.",
        ),
        n.statement(
            "normal",
            """The creep strain and the ductility of a cast are jointly lognormal, with the medians
            $x_0 > 0$ and $y_0 > 0$, the standard deviations $alpha > 0$ and $beta > 0$ of their
            logarithms and the correlation $rho$ of the logarithms, $-1 < rho < 1$. The probability
            that the creep strain reaches the ductility is""",
            """$display(Phi((ln(x_0\\/y_0)) / sqrt(alpha^2 + beta^2 - 2 rho alpha beta)) ,)$""",
            """where $Phi$ is the standard normal distribution function. A higher correlation
            reduces this probability if the median damage $x_0 \\/ y_0$ is below one and increases
            it if the median damage is above one. If the median damage is one, the probability is $1
            \\/ 2$ for every $rho$.""",
        ),
        proof(
            text(
                "Let $x$ be the creep strain and $y$ the ductility of a cast. The difference $ln x",
                "- ln y$ is normal with the mean $ln(x_0\\/y_0)$ and the variance $alpha^2 +",
                "beta^2 - 2 rho alpha beta = (alpha - beta)^2 + 2 alpha beta (1 - rho)$, which is",
                "positive for $rho < 1$. The creep strain reaches the ductility if the difference",
                "is not negative, and the probability of this is $Phi$ of the mean divided by the",
                "standard deviation. Since $alpha beta > 0$, the variance decreases with $rho$.",
                "The argument of $Phi$ therefore departs further from zero if $x_0 != y_0$,",
                "downwards for $x_0 < y_0$ and upwards for $x_0 > y_0$. It is zero for $x_0 =",
                "y_0$, and $Phi(0) = 1 \\/ 2$.",
            )
        ),
        text(
            "The formula corresponds to the classical reliability index for two jointly",
            "lognormal variables. Under",
            "this assumption the omission of a positive correlation is conservative for the",
            "failure probability of a component whose median damage is below one. This agrees",
            "with the example of Zentuti et al. [@zentuti2018], in which the correlation reduced",
            "a failure probability below one half and did not affect the median damage.",
        ),
    ]
