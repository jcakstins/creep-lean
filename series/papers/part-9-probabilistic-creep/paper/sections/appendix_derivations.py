"""Appendix B: derivations and numerical methods."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. Derivations and numerical methods {#app:derivations}",
        text(
            "The derivations below were also verified by computer algebra, in the folder",
            "`numerics/symbolic` of the paper. The file `links.md` identifies the verification of",
            "each equation.",
        ),
        "### Weight of life and the ratios of a cast",
        text(
            f"This derivation refers to {n.name('weights')}. With $a = ln k$ and $b = ln y$ the",
            "damage of a cast is $ln D_(k, y) = ln D(e^(b - a) T) - b$. With $t = e^(b - a) T$ the",
            "derivatives are",
        ),
        tb.equation(
            "(partial ln D_(k, y)) / (partial a) = -(t D'(t)) / D(t) = -kappa , quad "
            "(partial ln D_(k, y)) / (partial b) = (t D'(t)) / D(t) - 1 = -(1 - kappa) ."
        ),
        text(
            "The slope of the mean damage rate is $dif / (dif t) (D \\/ t) = (D' - D \\/ t) \\/",
            "t$, so that $kappa <= 1$ wherever the mean damage rate does not increase.",
        ),
        "### Least scatter",
        text(
            "With the variances $V_k$ and $V_y$ of $ln k$ and $ln y$ and their covariance $C$,",
            f"the variance of {n.name('power')} is quadratic in $kappa$. Completion of the",
            "square gives",
        ),
        tb.equation(
            "kappa^2 V_k + (1 - kappa)^2 V_y + 2 kappa (1 - kappa) C = V_* + (V_k + V_y - 2 C) "
            "(kappa - kappa_*)^2 , quad kappa_* = (V_y - C) / (V_k + V_y - 2 C) ,"
        ),
        text(
            "where $V_*$ is the value at $kappa_*$ and the factor $V_k + V_y - 2 C$ is the",
            "variance of $ln k - ln y$, which is positive unless $ln k - ln y$ is constant.",
        ),
        "### Rank correlation of the least favourable dependence",
        text(
            f"This derivation refers to {n.name('correlation')}. The rank $U$ of the creep factor",
            "and the rank $V$ of the ductility are uniformly distributed on $[0, 1]$, with mean",
            "$1\\/2$ and variance $1\\/12$, so that the correlation is $12 thin E(U V) - 3$. For",
            "the shift $V = U + p^*$ if $U < 1 - p^*$ and $V = U + p^* - 1$ otherwise,",
        ),
        tb.equation("12 integral_0^1 u thin V(u) dif u - 3 = 1 - 6 p^* (1 - p^*) ."),
        text(
            "Reversal of the order of the ductilities among the ranks $U < c$, with $0 <= c <= 1",
            "- p^*$, replaces $integral_0^c u (u + p^*) dif u$ by $integral_0^c u (c - u + p^*)",
            "dif u$, which is lower by $c^3 \\/ 6$. The correlation therefore decreases by $2",
            "c^3$. For $c = 1 - p^*$ it is $1 - 6 p^* (1 - p^*) - 2 (1 - p^*)^3 = 2 (p^*)^3 -",
            "1$, and every value between the two is attained.",
        ),
        "### Numerical methods",
        text(
            "*Time integration.* The creep strain is integrated by a fourth-order Runge–Kutta",
            "method, with 30 time intervals for each factor of ten in time and with steps that do",
            "not exceed the relaxation time of the most highly stressed point. The tube is",
            "analysed in plane strain with an incompressible material and 20 rings of equal",
            "thickness. The damage follows from the stress history by integration of $1 \\/ L_0",
            "(sigma)$, with a power of time for the damage rate within each interval.",
        ),
        text(
            "*Evaluation for a cast.* The damage curve of the reference material is stored up to",
            "100 000 hours or more and interpolated in logarithmic coordinates. The damage of a",
            f"cast at 1000 hours is read from it by {n.name('cast')}, which covers casts that",
            "creep up to 100 times as fast as the reference material, and that at 0.1, 1 and 10",
            "redistribution times for the casts of the tests.",
        ),
        text(
            "*Intervals for the holds.* The mean logarithm of the number of cycles to failure of",
            "each cast and condition has a normal distribution. Its standard deviation is the",
            "scatter of repeated fatigue tests divided by the square root of the number of tests.",
            "The distribution of the ratio of two damages follows by numerical integration. If",
            "the damage of the other cast vanishes with a probability of more than 2.5 %, the",
            "interval has no upper end.",
        ),
    ]
