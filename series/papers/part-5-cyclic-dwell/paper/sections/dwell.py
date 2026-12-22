"""Section 3: one dwell of a layered section with elastic follow-up."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    proof,
    sig,
    text,
)

import tables
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    strain, follow = f.follow_up(1.0, 6.0), f.follow_up(3.0, 6.0)
    low = f.follow_up(3.0, 3.0)
    runs = f.results["follow_up"]["rows"]
    largest = max(run["largest_excess_over_start_strain"] for run in runs)
    return [
        "## One dwell with elastic follow-up {#sec:dwell}",
        tb.equation(
            "epsilon^c_i (t) = (Z - 1) (S_0 - S(t)) / overline(E) + "
            "(sigma_i (0) - sigma_i (t)) / E_i",
            label="eq:identity",
        ),
        n.statement(
            "identity",
            """In a dwell with follow-up factor $Z$ the creep strain of slice $i$ is
            @eq:identity, for any creep laws. The mean creep strain, weighted by area and
            modulus, is $Z (S_0 - S) \\/ overline(E)$.""",
        ),
        proof(
            "The strain of slice $i$ is $epsilon$. In the dwell it changes only through the",
            "elastic strain $sigma_i \\/ E_i$ and the creep strain of the slice, so the creep",
            "strain is the change of $epsilon$ plus the elastic stress drop. The change of",
            "$epsilon$ is @eq:follow. Multiply by $phi_i E_i$ and sum for the mean.",
        ),
        tb.equation(
            "epsilon^c_i - overline(epsilon)^c = (sigma_i (0) - sigma_i (t)) / E_i - "
            "(S_0 - S(t)) / overline(E) <= (sigma_i (0)) / E_i",
            label="eq:excess",
        ),
        n.statement(
            "excess",
            """While every slice stays in tension, the creep strain of slice $i$ exceeds the
            mean creep strain $overline(epsilon)^c$ of the section by @eq:excess, in which
            $Z$ does not appear. For $Z >= 1$ the creep strain of the slice is itself at
            most $(Z - 1) S_0 \\/ overline(E) + sigma_i (0) \\/ E_i$.""",
        ),
        proof(
            f"Subtract the mean of {n.name('identity')} from @eq:identity. The mean stress",
            "does not rise, because no slice creeps backwards in tension, and the stress of",
            "the slice is not below zero.",
        ),
        text(
            "**What they say.** The first term of @eq:identity is the same for every slice",
            "and is set by the mean stress, which a thin layer hardly changes. A layer",
            "that is loaded to twice the stress of the bulk does not accumulate twice the",
            "follow-up strain. It accumulates the follow-up strain of the section and, on",
            "top, at most its own elastic strain. Its excess over the bulk is therefore",
            "largest, as a fraction, under strain control, and shrinks as $Z$ grows. This is",
            "the exact form, for this model, of the standard estimate that redistribution",
            "adds about one elastic strain [@webster1994, Section 3.4.2].",
        ),
        tb.equation(
            "dot(sigma)_i = E_i [(1 - 1 / Z) overline(f) - f_i (sigma_i)], quad "
            "overline(f) = 1 / overline(E) sum_j phi_j E_j f_j (sigma_j)",
            label="eq:rate",
        ),
        n.statement(
            "slice-rate",
            """The stress of slice $i$ obeys @eq:rate, where $overline(f)$ is the mean creep
            rate of the section. Write the rate as $-E_i f_i \\/ Z_i$. A slice that creeps
            at least as fast as the mean has $1 <= Z_i <= Z$. A slice that creeps more slowly
            has $Z_i >= Z$ while its stress falls, and its stress rises when
            $f_i < (1 - 1 \\/ Z) overline(f)$. With $Z = 1$ every slice relaxes on its own,
            with $Z_i = 1$.""",
        ),
        proof(
            "Differentiate the shared strain and @eq:follow, and use the mean of",
            f"{n.name('identity')} to remove the strain rate. By @eq:rate",
            "$Z_i = f_i \\/ (f_i - (1 - 1 \\/ Z) overline(f))$. The denominator is between",
            "$f_i \\/ Z$ and $f_i$ when $f_i >= overline(f)$, and at most $f_i \\/ Z$ when",
            "$f_i <= overline(f)$.",
        ),
        text(
            "A single follow-up factor therefore does not describe a layered section. The",
            "layer, which creeps more slowly than the mean once it has relaxed, sees a larger",
            "factor than the structure gives, and can gain stress in the dwell. An internal",
            "report advises against a default follow-up factor for a carburised component",
            "for a related reason [@chevalier2014b].",
        ),
        text(
            "**Computed.** A graded layer on a bulk was cycled with $Z = 1$ and $Z = 3$",
            "(@tbl:followup). At a strain range of six bulk yield strains every slice",
            "restarts at its yield stress. The surface slice then has",
            f"{sig(strain['creep_over_bulk'][-1], 2)} times the creep strain of the bulk per",
            f"cycle with $Z = 1$ and {sig(follow['creep_over_bulk'][-1], 2)} times with",
            "$Z = 3$. At a strain range of three and $Z = 3$ the hard slices start their",
            f"dwells at {sig(min(low['start'][2:]), 2)} to {sig(max(low['start'][2:]), 2)} of",
            "the bulk yield stress and gain stress during the dwell, as",
            f"{n.name('slice-rate')} allows. In every run the excess of a slice over the mean",
            "stayed below",
            f"{sig(largest, 2)}",
            "of its start-of-dwell elastic strain, within the bound of @eq:excess.",
        ),
        tables.follow_up(f),
    ]
