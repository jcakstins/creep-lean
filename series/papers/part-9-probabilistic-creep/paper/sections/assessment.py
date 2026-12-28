"""Section 9: what the results mean for an assessment."""

from __future__ import annotations

from paperkit import Context, sig, text

import tables
from facts import HELD, facts


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    return [
        "## Implications for assessment {#sec:assessment}",
        text(
            "@tbl:use relates the information available on the casts to the results. The following",
            "conclusions are of practical relevance under the stated assumptions.",
        ),
        tables.use(n, f),
        text(
            "*Scatter of data and scatter of damage.* The scatter of rupture lives overestimates",
            "that of the damage where stress relaxes. The use of a lower-bound rupture curve in",
            "a region of secondary or peak stress represents an event with a probability that",
            "differs from that of the curve. The weight of life quantifies this: for the casts",
            "considered the standard deviation of the damage in the bar at constant strain is",
            f"{sig(f.reduction(HELD), 2)} times lower than that in the creep test.",
        ),
        text(
            "*Least favourable cast.* The weakest cast is the least favourable one for primary",
            f"loads. By {n.name('worst')} the strongest casts have the higher damage where the",
            f"weight of life is below $1 - m \\/ n$, which is {f.least_weight:.2f} for the mean",
            "laws of Type 304 steel. The combination of a lower-bound creep strength with a",
            "lower-bound ductility describes a cast that does not exist in the single-strength",
            "model.",
        ),
        text(
            "*Creep rate and rupture life.* The two must not be treated as independent. For the",
            f"{f.one['casts']} casts of Type 304 steel the correlation of their logarithms at",
            f"equal stress is ${f.one['correlation']:.2f}$. It was neglected in",
            "[@nicolas2021margin] for lack of paired data. The single-strength model provides it",
            "in the form of one random variable for each cast.",
        ),
        text(
            "*Correlations.* A correlation coefficient between creep rate and ductility does not",
            f"in itself justify a reduced failure probability ({n.name('correlation')}). The",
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
