"""Section 3: a dwell of the layered section with elastic follow-up."""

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
        "## Dwell with elastic follow-up {#sec:dwell}",
        "### Creep strain of a slice",
        text(
            "The slices share the strain of the section, and the change of this strain in the",
            "dwell is given by @eq:follow. The creep strain of each slice follows:",
        ),
        tb.equation(
            "epsilon^c_i (t) = (Z - 1) (S_0 - S(t)) / overline(E) + "
            "(sigma_i (0) - sigma_i (t)) / E_i",
            label="eq:identity",
        ),
        n.statement(
            "identity",
            """In a dwell with follow-up factor $Z$ the creep strain of slice $i$ is
            @eq:identity, for any creep laws. The mean creep strain, weighted by area and
            modulus, is $Z (S_0 - S(t)) \\/ overline(E)$. If slices also yield in the dwell, the
            same holds with the creep strain and the plastic strain of the dwell together in
            place of the creep strain.""",
        ),
        proof(
            "The strain of slice $i$ is $epsilon$. In the dwell it changes only through the",
            "elastic strain $sigma_i \\/ E_i$ and the creep strain of the slice, so the creep",
            "strain is the change of $epsilon$ plus the decrease of the elastic strain. The change",
            "of $epsilon$ is @eq:follow. Multiplication by $phi_i E_i$ and summation give the",
            "mean. Plastic strain enters the sum in the same place as creep strain.",
        ),
        text(
            "The excess over the mean creep strain $overline(epsilon)^c$ of the section, weighted",
            f"by area and modulus, is, under the conditions of {n.name('excess')},",
        ),
        tb.equation(
            "epsilon^c_i - overline(epsilon)^c = (sigma_i (0) - sigma_i (t)) / E_i - "
            "(S_0 - S(t)) / overline(E) <= (sigma_i (0)) / E_i",
            label="eq:excess",
        ),
        n.statement(
            "excess",
            """Let every slice stay in tension in the dwell, and let the creep rate of no slice be
            negative in tension. Then the creep strain of slice $i$ exceeds the mean creep strain
            $overline(epsilon)^c$ of the section, weighted by area and modulus, by @eq:excess, in
            which $Z$ does not appear. Relative to $overline(epsilon)^c$ the excess is at most
            $(sigma_i (0) \\/ E_i) \\/ (Z (S_0 - S(t)) \\/ overline(E))$ once the mean stress has
            decreased. The creep strain of the slice is itself at
            most $(Z - 1) S_0 \\/ overline(E) + sigma_i (0) \\/ E_i$. If slices also yield in
            the dwell, @eq:excess holds with the creep strain and the plastic strain
            together.""",
        ),
        proof(
            f"The mean of {n.name('identity')} is subtracted from @eq:identity. The mean stress",
            "does not increase, because no creep rate is negative in tension, and the stress of",
            "the slice is not below zero. The same holds if slices yield, because in tension the",
            "plastic strain can only increase. Division by the mean gives the relative excess. The",
            "last bound is @eq:identity with $S(t) >= 0$, $sigma_i (t) >= 0$ and $Z >= 1$.",
        ),
        text(
            "The first term of @eq:identity is the same for every slice and is determined by the",
            "mean stress, on which a thin layer has a minor influence. A layer that is loaded to",
            "twice the stress of the bulk does not accumulate twice the follow-up strain. Under",
            f"the conditions of {n.name('excess')} it accumulates the follow-up strain of the",
            "section and, in addition, at most its own elastic strain at the start of the dwell.",
            "The bound on the excess over the mean creep strain, relative to that mean, varies",
            "as $1 \\/ Z$ for a given decrease of the mean stress. This is the exact form, for",
            "the present model, of the standard estimate that redistribution adds about one",
            "elastic strain [@webster1994, Section 3.4.2].",
        ),
        "### Stress rate of a slice",
        text(
            "The rate form of @eq:identity gives the relaxation of the individual slices, with",
            "the mean creep rate $overline(f)$ of the section:",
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
            be negative and the creep rate of the slice be positive, and write its stress rate as
            $-E_i f_i \\/ Z_i$. A slice whose creep rate is at least the mean has
            $1 <= Z_i <= Z$. A slice with a creep rate below the mean has $Z_i >= Z$ while its
            stress decreases, and its stress increases when
            $f_i < (1 - 1 \\/ Z) overline(f)$. With $Z = 1$ every slice relaxes independently,
            with $Z_i = 1$.""",
        ),
        proof(
            "The common strain and @eq:follow are differentiated, and the strain rate is",
            f"eliminated with the mean of {n.name('identity')}. By @eq:rate",
            "$Z_i = f_i \\/ (f_i - (1 - 1 \\/ Z) overline(f))$. The denominator is between",
            "$f_i \\/ Z$ and $f_i$ when $f_i >= overline(f)$, and at most $f_i \\/ Z$ when",
            "$f_i <= overline(f)$.",
        ),
        text(
            "A single follow-up factor therefore does not describe a layered section. A slice",
            "with a low start-of-dwell stress, such as the surface slice at a strain range of",
            "three bulk yield strains (@tbl:followup), initially creeps more slowly than the",
            "mean. Its follow-up factor is then higher than that of the structure, for $Z > 1$,",
            "while its stress decreases, and its stress can increase for a time. An internal",
            "report advises against a default follow-up factor for a carburised component for a",
            "related reason [@chevalier2014b].",
        ),
        "### Numerical results for a graded layer",
        text(
            "A section with a graded layer was cycled with $Z = 1$ and $Z = 3$ through the same",
            "strain range of the section on loading (@tbl:followup). The yield stress, the modulus",
            "and the creep strength of the layer increase towards the surface, to the values of",
            "@sec:compare. The duration of the dwell is that in which the homogeneous bulk at",
            "constant strain relaxes from its yield stress to",
            f"{f.results['transient']['bulk_relaxed_to']:g} of it. With $Z = 3$ the strain of the",
            "section also increases in the dwell, and the unloading reverses this increase.",
        ),
        text(
            "At a strain range of six bulk yield strains each slice starts its dwells at its yield",
            "stress. The creep strain of the surface slice per cycle is then",
            f"{sig(strain['creep_over_bulk'][-1], 2)} times that of the bulk with $Z = 1$ and",
            f"{sig(follow['creep_over_bulk'][-1], 2)} times with $Z = 3$. With $Z = 3$ the bulk",
            "and the slice of the layer with the lowest yield stress also yield in the dwell, by",
            f"{sig(flow[0], 1)} and {sig(flow[1], 1)} bulk yield strains, because the slices of",
            "higher yield stress initially creep faster and impose strain on them.",
        ),
        text(
            "At a strain range of three bulk yield strains the start-of-dwell stresses with",
            "$Z = 3$ are those approached with $Z = 1$ (@sec:cycle). The creep strain of the",
            f"surface slice is {sig(low['creep_over_bulk'][-1], 2)} times that of the bulk,",
            f"against {sig(still['creep_over_bulk'][-1], 2)} times with $Z = 1$. Over that dwell",
            f"its creep strain is {sig(low['own_follow_up'][-1], 2)} times the decrease of its",
            "elastic strain. This ratio is the follow-up factor of the slice for the whole dwell",
            "and is about twice that of the structure. The largest excess of a slice over the mean",
            f"in all analyses, in creep and plastic strain together, was {sig(largest, 2)} of its",
            "start-of-dwell elastic strain, within the bound of @eq:excess.",
        ),
        tables.follow_up(f),
    ]
