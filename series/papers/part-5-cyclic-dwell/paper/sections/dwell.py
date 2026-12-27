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
    low, still = f.follow_up(3.0, 3.0), f.follow_up(1.0, 3.0)
    runs = f.results["follow_up"]["rows"]
    flow = [plastic for plastic in follow["plastic_in_dwell"] if plastic > 1e-6]
    # the starts for Z = 3 are those of the strain-controlled cycle
    assert (
        max(
            abs(a - b)
            for run in (low, follow)
            for a, b in zip(run["start"], run["steady_start"], strict=True)
        )
        < 1e-6
    )
    assert len(flow) == 2 and max(low["plastic_in_dwell"]) < 2e-4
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
            modulus, is $Z (S_0 - S) \\/ overline(E)$. If slices also yield in the dwell, the
            same holds with the creep strain and the plastic strain of the dwell together in
            place of the creep strain.""",
        ),
        proof(
            "The strain of slice $i$ is $epsilon$. In the dwell it changes only through the",
            "elastic strain $sigma_i \\/ E_i$ and the creep strain of the slice, so the creep",
            "strain is the change of $epsilon$ plus the elastic stress drop. The change of",
            "$epsilon$ is @eq:follow. Multiply by $phi_i E_i$ and sum for the mean. Plastic",
            "strain enters the sum in the same place as creep strain.",
        ),
        tb.equation(
            "epsilon^c_i - overline(epsilon)^c = (sigma_i (0) - sigma_i (t)) / E_i - "
            "(S_0 - S(t)) / overline(E) <= (sigma_i (0)) / E_i",
            label="eq:excess",
        ),
        n.statement(
            "excess",
            """Let every slice stay in tension in the dwell, and let no slice creep backwards
            in tension. Then the creep strain of slice $i$ exceeds the mean creep strain
            $overline(epsilon)^c$ of the section, weighted by area and modulus, by @eq:excess, in
            which $Z$ does not appear. As a share of $overline(epsilon)^c$ the excess is at most
            $(sigma_i (0) \\/ E_i) \\/ (Z (S_0 - S(t)) \\/ overline(E))$ once the mean stress has
            dropped. The creep strain of the slice is itself at
            most $(Z - 1) S_0 \\/ overline(E) + sigma_i (0) \\/ E_i$. If slices also yield in
            the dwell, @eq:excess holds with the creep strain and the plastic strain
            together.""",
        ),
        proof(
            f"Subtract the mean of {n.name('identity')} from @eq:identity. The mean stress",
            "does not rise, because no slice creeps backwards in tension, and the stress of",
            "the slice is not below zero. The same holds if slices yield, because in tension the",
            "plastic strain can only grow. For the share, divide by the mean. The last bound",
            "is @eq:identity with $S(t) >= 0$, $sigma_i (t) >= 0$ and $Z >= 1$.",
        ),
        text(
            "**What they say.** The first term of @eq:identity is the same for every slice",
            "and is set by the mean stress, which a thin layer hardly changes. A layer",
            "that is loaded to twice the stress of the bulk does not accumulate twice the",
            "follow-up strain. It accumulates the follow-up strain of the section and, on",
            "top, at most its own elastic strain. As a share of the mean creep strain the",
            "bound on this excess falls as $1 \\/ Z$ for a given drop of the mean stress. This is",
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
            """Let no slice yield in the dwell. The stress of slice $i$ then obeys @eq:rate,
            where $overline(f)$ is the mean creep rate of the section. Let $overline(f)$ not
            be negative and the slice creep at a positive rate, and write its stress rate as
            $-E_i f_i \\/ Z_i$. A slice that creeps at least as fast as the mean has
            $1 <= Z_i <= Z$. A slice that creeps more slowly has $Z_i >= Z$ while its stress
            falls, and its stress rises when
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
            "A single follow-up factor therefore does not describe a layered section. A slice",
            "that starts its dwell low, as the surface does at a strain range of three",
            "(@tbl:followup),",
            "creeps more slowly than the mean at first. It then sees a larger factor than the",
            "structure gives, and can gain stress for a time. An internal",
            "report advises against a default follow-up factor for a carburised component",
            "for a related reason [@chevalier2014b].",
        ),
        text(
            "**Computed.** A graded layer on a bulk was cycled with $Z = 1$ and $Z = 3$ through",
            "the same strain range of the section on loading (@tbl:followup). The yield stress,",
            "the modulus and the creep strength of the layer rise towards the surface, to the",
            "values of @sec:compare. The dwell is as long as the one in which the bulk on its",
            "own, at fixed strain, relaxes from its yield stress to",
            f"{f.results['transient']['bulk_relaxed_to']:g} of it. With $Z = 3$ the strain of",
            "the section also grows in the dwell, and the unloading takes that back. At a strain",
            "range of six bulk yield strains every slice restarts at its yield stress. The",
            f"surface slice then has {sig(strain['creep_over_bulk'][-1], 2)} times the creep",
            "strain of the bulk per cycle with $Z = 1$ and",
            f"{sig(follow['creep_over_bulk'][-1], 2)} times with $Z = 3$. With $Z = 3$ the bulk",
            f"and the softest slice of the layer also yield in the dwell, by {sig(flow[0], 1)}",
            f"and {sig(flow[1], 1)} bulk yield strains, because the harder slices creep faster",
            "at first and strain them. At a strain range of three the slices start their dwells",
            "with $Z = 3$ at the stresses that they tend to with $Z = 1$ (@sec:cycle), and the",
            f"surface has {sig(low['creep_over_bulk'][-1], 2)} times the creep strain of the",
            f"bulk, against {sig(still['creep_over_bulk'][-1], 2)} times with $Z = 1$. Over that",
            f"dwell its creep strain is {sig(low['own_follow_up'][-1], 2)} times the elastic",
            "strain that it loses. That is its own follow-up factor for the whole dwell, about",
            "twice the one that the structure gives. The largest excess of a slice over the mean",
            f"in all the runs, in creep and plastic strain together, was {sig(largest, 2)} of",
            "its start-of-dwell elastic strain, within the bound of @eq:excess.",
        ),
        tables.follow_up(f),
    ]
