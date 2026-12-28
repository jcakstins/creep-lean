"""Section 9: what the results mean for an assessment."""

from __future__ import annotations

from paperkit import Context, sig, text

import tables
from facts import HELD, TUBE, facts, thousands


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    unit = f.component(TUBE)["redistribution time"]
    slow = f.results["other loads"][TUBE][0]
    return [
        "## Implications for assessment {#sec:assessment}",
        text(
            "@tbl:use relates the information available on the casts to the results. The following",
            "conclusions are of practical relevance under the stated assumptions.",
        ),
        tables.use(n, f),
        text(
            "*Scatter of data and scatter of damage.* For the casts considered the scatter of",
            "the rupture lives overestimates that of the damage where stress relaxes. The use of",
            "a lower-bound rupture curve in a region of secondary or peak stress represents an",
            "event with a probability that differs from that of the curve. The weight of life",
            "quantifies this. For the casts considered the standard deviation of the logarithm of",
            "the damage in the bar at constant strain is lower than that in the creep test by a",
            f"factor of {sig(f.reduction(HELD), 2)} at the redistribution time and",
            f"{sig(f.reduction(HELD, 10), 2)} at ten times this time. Where a primary load is",
            "present the reduction is temporary. It decreases as the stress approaches the steady",
            "state, so that the scatter must be determined for the time assessed, expressed as a",
            "multiple of the redistribution time of @eq:redistribution. This time depends strongly",
            f"on the load. For the tube it is {thousands(float(sig(unit, 2)))} hours at 75 MPa and",
            f"{thousands(float(sig(slow['redistribution time'], 2)))} hours at",
            f"{75 * slow['level']:g} MPa, where the mean laws are extrapolated.",
        ),
        text(
            "*Least favourable cast.* In the single-strength model the weakest cast is the least",
            f"favourable one at a constant stress. By {n.name('worst')} the damage increases",
            "with a small increase in strength where the weight of life is below $1 - m \\/ n$,",
            "with the exponents $m$ of the rupture life and $n$ of the creep rate. This is",
            f"{f.least_weight:.2f} for the mean laws of Type 304 steel. If $m < n$, the",
            "combination of a lower-bound creep strength with a lower-bound ductility describes",
            "a cast that does not exist in the single-strength model.",
        ),
        text(
            "*Creep rate and rupture life.* The two must not be treated as independent. For the",
            f"{f.one['casts']} casts of Type 304 steel the correlation of their logarithms at",
            f"equal stress is ${f.one['correlation']:.2f}$. It was neglected in",
            "[@nicolas2021margin] for lack of paired data. The single-strength model provides it",
            "in the form of one random variable for each cast.",
        ),
        text(
            "*Correlations.* A rank correlation coefficient between creep rate and ductility does",
            "not in itself justify a reduced failure probability if it lies in the interval of",
            f"{n.name('correlation')}, which is wide at low failure probabilities. The",
            "paired values of each cast do. They should be reported by test programmes and be",
            "used directly, in place of separate distributions with a correlation.",
        ),
        text(
            "*Number of casts.* The bounds of @sec:casts connect the number of tested casts with",
            "the probability that can be demonstrated. Approximately 20 casts support a",
            "probability of 5 %, and probabilities of the order of $10^(-4)$ require assumptions",
            "on the distribution. A probabilistic assessment gains transparency if the part",
            "supported by tests and the part supported by an assumed distribution are reported",
            "separately.",
        ),
        text(
            "*Computational effort.* For steady loads one solution with the reference material",
            "replaces the solutions for all casts. The Monte Carlo analysis is then an",
            f"evaluation of a known function ({n.name('cast')}).",
        ),
    ]
