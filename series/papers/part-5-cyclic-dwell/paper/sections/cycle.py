"""Section 5: cyclic loading. The steady start-of-dwell stress of each slice, and the limiting
strain ranges for the creep strain of the layer relative to the bulk."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    bullets,
    closing,
    proof,
    sig,
    text,
)

import figures
import tables
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    first, longer = f.transient(3.0), f.transient(2.5)
    reversed_ = first["about_zero_strain"]
    assert first["cycles_ahead_of_bulk"] == longer["cycles_ahead_of_bulk"] == 1
    assert first["cycles_before_compressive_yield"] == 0
    dwell = f.results["transient"]["bulk_relaxed_to"]
    strain = 100 * f.yield_strain()  # one bulk yield strain, in per cent
    layer_elastic = strain * f.surface_yield / f.stiffness_ratio
    surface, same = f.surface, f.results["stiffness"]["rows"][0]
    assert same["ratio"] == 1
    law = f.results["hardening"]
    hard, overtakes = law["rows"][0], law["surface_overtakes_at"]
    assert len({f.percent(row["perfectly_plastic"]) for row in overtakes.values()}) == 1
    return [
        "## Cyclic loading {#sec:cycle}",
        "### Steady start-of-dwell stress",
        text(
            "The strain is now cycled with $Z = 1$. @eq:map gives the start-of-dwell stress of",
            "each cycle from that of the preceding one. Under its repeated application the",
            "start-of-dwell stress tends to that of a steady cycle,",
        ),
        tb.equation(
            "sigma_0^oo = max(0, min(sigma_y, R - sigma_y))",
            label="eq:steady",
        ),
        n.statement(
            "steady",
            """Let slices be cycled under strain control with dwells of one length, and let
            the first dwell of each start in tension or at zero stress. Let the creep rate of
            each be zero at zero stress, positive in tension and not decreasing with stress, as in
            Norton's law. The start-of-dwell stress of a
            slice with $2 sigma_y >= R$ does not increase from the second dwell on, and it tends
            to $max(R - sigma_y, 0)$. The steady start-of-dwell stress of any slice is
            @eq:steady. It is at most $R \\/ 2$, and equal to it only for
            $sigma_y = R \\/ 2$. With elastic follow-up, let every dwell start at the same strain
            of the section, and let $R$ be the elastic stress range of the slice on loading. If
            the start-of-dwell stress of the slice repeats from cycle to cycle, with a positive
            inelastic strain in each dwell, it is $min(sigma_y, R - sigma_y)$.""",
        ),
        proof(
            "The stress does not fall below zero in a dwell, because creep stops at zero stress.",
            "The stress drop from a higher start-of-dwell stress is at least that from a lower",
            f"one ({n.name('more')} with $q = 1$), and it is positive for any positive start. By",
            "@eq:map each start-of-dwell stress is the stress at the end of the preceding dwell,",
            "unless that is below $R - sigma_y$. From the second dwell on the start-of-dwell",
            "stresses therefore do not increase, and they are bounded below, so they converge.",
            "If the limit were above both $R - sigma_y$ and zero, the stress drop of every dwell",
            "would be at least that of a dwell from the limit, and the start-of-dwell stresses",
            "would decrease without bound. A slice with $2 sigma_y <= R$ starts each dwell after",
            "the first at $sigma_y$ by the first line of @eq:map. The smaller of $sigma_y$ and",
            "$R - sigma_y$ is at most half their sum, $R \\/ 2$, and equal to it only when the",
            "two are equal. With follow-up @eq:map holds with a $rho$ that is positive, so a",
            "start-of-dwell stress that repeats is $sigma_y$ in its first line and cannot be",
            "$sigma_0 - rho$ in its second.",
        ),
        n.statement(
            "steady-cycle",
            f"""In its steady cycle under strain control, with the creep laws of
            {n.name("steady")}, a slice with $sigma_y <= R <= 2 sigma_y$ reaches its compressive
            yield stress on unloading and reloads without yielding in tension. Its plastic strain in
            compression in each cycle equals the creep strain of its dwell.""",
        ),
        proof(
            "From $R - sigma_y$ less the stress drop $rho$ of the dwell, elastic unloading through",
            "$R$ would reach $-sigma_y - rho$, which is $rho$ beyond yield.",
            "Reloading from $-sigma_y$ through $R$ ends at $R - sigma_y$, within yield.",
        ),
        text(
            "A slice returns to its yield stress in each cycle only if it yields in both",
            "directions, which requires $2 sigma_y <= R$. In a slice of higher yield stress the",
            "stress relaxed in the dwell is not restored on reloading until the slice yields in",
            "compression, and until then the cycle shifts towards compression from dwell to",
            "dwell. If $sigma_y < R$, it eventually reaches the compressive yield stress, and",
            "the slice then carries a compressive mean stress of $sigma_y - R \\/ 2$. A slice",
            "with $sigma_y >= R$ does not yield in compression. Its start-of-dwell stress tends",
            "to zero, and its mean stress to $-R \\/ 2$. The assumption that significant cycling",
            "removes the residual stress of the layer [@chevalier2014b] therefore holds for a",
            "slice exactly when $2 sigma_y <= R$.",
        ),
        text(
            "By @eq:steady the steady start-of-dwell stress is highest, at $R \\/ 2$, for",
            "$sigma_y = R \\/ 2$ among slices of one modulus, and decreases on either side of",
            "it. In the steady cycle half the elastic stress range of a slice is thus an upper",
            "bound on its start-of-dwell stress, reached only by a slice with $sigma_y = R \\/",
            "2$. In a layer whose modulus increases towards the surface, $R$ increases with it,",
            "and the slices of higher yield stress retain more of their stress than they would",
            "with a uniform modulus (@fig:cycle, left).",
        ),
        tb.figure(
            figures.cycle(f),
            caption=(
                "Steady cycle of a slice under strain control as a function of its yield stress, "
                "for strain ranges of 3, 4 and 6 bulk yield strains. Left: start-of-dwell "
                "stress. The lines are @eq:steady, the filled points are the numerical solution "
                f"after {f.results['cycle']['cycles']} cycles, and the open squares are results "
                "for a hardening law in place of perfect plasticity, for the ranges of 3 and 4. "
                "Right: creep strain per cycle relative to that of the bulk, for a dwell in which "
                "the bulk relaxes to 0.7 of its yield stress, on a logarithmic scale. The modulus "
                "and the creep strength of a slice increase linearly with its yield stress "
                f"(assumed), to {sig(f.stiffness_ratio, 3)} and {sig(f.strength_ratio, 3)} times "
                "those of the bulk at the surface, where the yield stress is "
                f"{sig(f.surface_yield, 3)} times that of the bulk."
            ),
            label="fig:cycle",
        ),
        "### Limiting strain ranges",
        text(
            "In combination with the criterion of @sec:compare, @eq:steady gives two limiting",
            "strain ranges for the creep strain of a slice relative to that of the bulk. For a",
            "slice with $m$ times the modulus of the bulk and a creep rate lower by a factor of",
            "$k$ at equal stress they are",
        ),
        tb.equation(
            "(Delta epsilon_1) / epsilon_(y B) = 1 / m (sigma_y / sigma_(y B) + c), quad "
            "(Delta epsilon_2) / epsilon_(y B) = 1 / m (sigma_y / sigma_(y B) + C), quad "
            "c = min(m, k^(1 / n)), quad C = max(m, k^(1 / n))",
            label="eq:ranges",
        ),
        n.statement(
            "regions",
            """Let the bulk creep by Norton's law with the exponent $n > 0$ and have the yield
            stress $sigma_(y B)$. Let a slice of the layer have the yield stress $sigma_y$, $m > 0$
            times the modulus of the bulk and a creep rate lower by a factor of $k > 0$ at the same
            stress. Let their steady cycles under strain control be compared for dwells of any one
            length, with $Delta epsilon_1$, $Delta epsilon_2$, $c$ and $C$ from @eq:ranges. If
            $sigma_y >= (2 m - c) sigma_(y B)$, the creep strain per cycle of the slice is at most
            that of the bulk for every strain range up to $Delta epsilon_1$. If $sigma_y >= C
            sigma_(y B)$, it is at least that of the bulk for every strain range from $Delta
            epsilon_2$ on. If $n > 1$ and $sigma_y > C sigma_(y B)$, then at every strain range
            between $Delta epsilon_1$ and $Delta epsilon_2$ it is above that of the bulk for some
            dwell lengths and below it for others.""",
        ),
        proof(
            "Let $R$ be the elastic stress range of the bulk. That of the slice is $m R$. A",
            "strain range up to $Delta epsilon_1$ is $m R <= sigma_y + c sigma_(y B)$, and one",
            "from $Delta epsilon_2$ on is $m R >= sigma_y + C sigma_(y B)$. By @eq:steady the",
            "slice starts its dwells at the lower of $sigma_y$ and $m R - sigma_y$, or at zero",
            "if that is negative, and the bulk does the same with $m = 1$ and its own yield",
            "stress. From $Delta epsilon_2$ on both $sigma_y$ and $m R - sigma_y$ are at least",
            "$C sigma_(y B)$. The bulk does not start above $sigma_(y B)$, so the start-of-dwell",
            "stress of the slice is at least $C$ times that of the bulk. Up to $Delta epsilon_1$",
            "the slice starts at most at $m R - sigma_y$, or at zero. For $R >= 2 sigma_(y B)$ the",
            "bulk starts at $sigma_(y B)$, and $m R - sigma_y$ is at most $c$ times that. For",
            "$sigma_(y B) <= R <= 2 sigma_(y B)$ the bulk starts at $R - sigma_(y B)$. The",
            "difference $m R - sigma_y - c (R - sigma_(y B))$ does not decrease with $R$, because",
            "$m >= c$, and at $R = 2 sigma_(y B)$ it is $(2 m - c) sigma_(y B) - sigma_y <= 0$.",
            "For $R <= sigma_(y B)$ the bulk starts at zero, and so does the slice, because $m R",
            "<= m sigma_(y B) <= (2 m - c) sigma_(y B) <= sigma_y$. The start-of-dwell stress of",
            "the slice is thus at most $c$ times that of the bulk throughout. In both cases",
            f"{n.name('complete')} gives the result.",
            end=False,
        ),
        closing(
            "Now let $n > 1$ and $sigma_y > C sigma_(y B)$, and let $m R$ lie between $sigma_y +",
            "c sigma_(y B)$ and $sigma_y + C sigma_(y B)$. Then $m R - sigma_y$ lies between $c$",
            "and $C$ times $sigma_(y B)$. That is positive and below $sigma_y$, so the slice",
            "starts its dwells there. The bulk starts at $sigma_(y B)$ for $R >= 2 sigma_(y B)$.",
            "For a smaller $R$ it starts lower, at $R - sigma_(y B)$, which is positive, because",
            "$m R > sigma_y > m sigma_(y B)$. The start-of-dwell stress of the slice is then still",
            "more than $c$ times that of the bulk. The difference $m R - sigma_y - C (R -",
            "sigma_(y B))$ does not increase with $R$, because $m <= C$, and at $R = sigma_(y B)$",
            "it is $m sigma_(y B) - sigma_y < 0$, so the start-of-dwell stress of the slice is",
            f"also less than $C$ times that of the bulk. The last part of {n.name('complete')}",
            "gives the result.",
        ),
        text(
            "@eq:ranges requires only three ratios of the layer to the bulk: those of the yield",
            "stresses, of the moduli and of the creep strengths. For $n > 1$ and a slice that",
            f"satisfies both conditions of {n.name('regions')} on the yield stress, a higher",
            "yield stress extends the range of strain in which its creep strain does not exceed",
            "that of the bulk for any dwell length, and a higher modulus reduces it. The",
            "condition on the yield stress is needed for the band between $Delta epsilon_1$ and",
            "$Delta epsilon_2$: the creep strain of a slice with a yield stress below $C",
            "sigma_(y B)$ can exceed that of the bulk there for every dwell length.",
        ),
        "### Application to a carburised layer {#sec:layer}",
        text(
            "The following results are obtained from the model under strain control with the creep",
            "exponent and the ratios of the yield stresses, the moduli and the creep rates of",
            "@sec:compare. Strain ranges in per cent",
            "are rounded to the nearest 0.01 %.",
        ),
        bullets(
            "*Limiting strain ranges.* With the proof stresses and modulus of the cast of "
            "[@eatonmckay2022], the bulk yields in both directions above a strain range of "
            f"{f.percent(f.steel['bulk_yields_both_ways'])} %. In the steady cycle the creep "
            "strain per cycle at the surface of the layer is at most that of the bulk up to "
            f"{f.percent(surface['surface_behind_up_to'])} % and at least that of the bulk for "
            f"every dwell length from {f.percent(surface['surface_ahead_from'])} % on, and the "
            "surface slice returns to its own yield stress above "
            f"{f.percent(f.steel['surface_yields_both_ways'])} %. If modulus and creep strength "
            "increase with the yield stress as assumed in @sec:limits, no slice of the layer "
            "has more creep strain per cycle than the bulk below "
            f"{f.percent(f.steel['bulk_yields_both_ways'])} %, and the slices of lowest yield "
            "stress have more than the bulk just above it. That is consistent with the limit "
            "near 0.3 % that the numerical study of [@chevalier2018] gives for the layer as one "
            "material with a start-of-dwell stress of half its cyclic stress range. With the "
            "assumed increase of the modulus and the creep strength, the division into slices "
            "also shows which part of the layer has more creep strain than the bulk at each "
            "strain range. With increasing strain range, the surface is the last to exceed the "
            "bulk.",
            "*Position of the highest creep strain.* With the same assumed increase, at a "
            "strain range of three bulk yield strains, and for a dwell in which the bulk "
            f"relaxes to {dwell:g} of its yield stress, the slice with a yield stress of 1.75 "
            "times that of the bulk has "
            f"{sig(f.solver(3.0, 'solver_creep_over_bulk', 1.75), 2)} times the creep strain of "
            "the bulk per cycle, the slice at 2.25 has "
            f"{sig(f.solver(3.0, 'solver_creep_over_bulk', 2.25), 2)} times, and the surface "
            f"{sig(first['last_creep_over_bulk'], 2)} times (@fig:cycle, right). "
            "[@chevalier2014b] found a peak below the surface in one dwell, from a different "
            "cause.",
            "*First dwell.* At a strain range of three bulk yield strains the surface slice "
            "starts its first dwell at its yield stress, because the first loading takes "
            "it from zero stress through the whole range. For a dwell in which the bulk relaxes "
            f"to {dwell:g} of its yield stress, its creep strain is then "
            f"{sig(first['first_creep_over_bulk'], 2)} times that of the bulk, "
            f"{sig(first['first_creep'] * strain, 2)} % for this cast. From the second dwell on "
            "it is lower than that of the bulk. At a strain range of 2.5 bulk yield strains the "
            "first dwell is the same, and the stress of the slice then decreases to a level at "
            "which the creep rate is very low: the slice accumulates "
            f"{sig(longer['creep_before_compressive_yield'] * strain, 2)} % in total until it "
            f"first yields in compression, {longer['cycles_before_compressive_yield']} cycles "
            "later, while the bulk accumulates "
            f"{sig(longer['bulk_creep_per_cycle'] * strain, 1)} % in every cycle. By the "
            f"argument of {n.name('once')} the total before the slice first yields in "
            "compression is at most its first elastic strain, "
            f"{sig(layer_elastic, 2)} % here, which is about a third of the bounding creep "
            "ductility of 0.75 % advised for the layer [@chevalier2018].",
            "*First dwell of a cycle about zero strain.* In a cycle about zero strain the first "
            "loading covers only half the range. For the same dwell length the surface slice then "
            "starts its first dwell at "
            f"{sig(reversed_['first_start'], 3)} times the yield stress of the bulk at a strain "
            "range of three bulk yield strains, with "
            f"{sig(reversed_['first_creep_over_bulk'], 2)} times the creep strain of the bulk. At "
            "a strain range of 2.5 bulk yield strains the total before the first yield in "
            "compression decreases from "
            f"{sig(longer['creep_before_compressive_yield'] * strain, 2)} % to "
            f"{sig(longer['about_zero_strain']['creep_before_compressive_yield'] * strain, 2)} %.",
        ),
        tb.figure(
            figures.regions(f),
            caption=(
                "Creep strain per steady cycle of a slice relative to that of the bulk under "
                f"strain control ({n.name('regions')}), as a function of the strain range and "
                "the yield stress of the slice. Grey: at most that of the bulk for every dwell "
                "length. Blue: at least that of the bulk for every dwell length. White: "
                "dependent on the dwell length. The dotted and dashed lines denote equal creep "
                "strain for dwells in which the bulk relaxes to 0.9 and 0.7 of its yield "
                "stress. The right panel enlarges the frame in the left one, around the surface "
                "of the layer (thin grey line). The blue line is the slice with the highest "
                "steady start-of-dwell stress. The modulus and the creep strength of a slice "
                f"are taken to increase with its yield stress, to {sig(f.stiffness_ratio, 3)} "
                f"and {sig(f.strength_ratio, 3)} times those of the bulk at the surface "
                "(assumed). The top axis uses the proof stress and modulus of "
                "[@eatonmckay2022]."
            ),
            label="fig:regions",
        ),
        bullets(
            "*Effect of the modulus of the layer.* For a surface with the modulus of the bulk "
            "the creep strain per steady cycle would be at most that of the bulk up to "
            f"{f.percent(same['surface_behind_up_to'])} % and at least that of the bulk from "
            f"{f.percent(same['surface_ahead_from'])} % on (@tbl:stiffness). A layer of higher "
            "modulus is loaded to a higher stress at the same strain and, unless it starts its "
            "dwells at zero stress or at its yield stress, has a higher steady start-of-dwell "
            "stress, so that both limiting strain ranges decrease. At a large strain range, "
            "where every slice returns to its yield stress, the layer of higher modulus has "
            "less creep strain, because its elastic strain at the start of the dwell is lower.",
        ),
        tables.stiffness(f),
        bullets(
            "*Fatigue damage and mean stress.* Every slice has the strain range of the section, so "
            "that in this model fatigue damage differs between layer and bulk only through "
            f"their endurance. By {n.name('steady-cycle')} a slice with a yield "
            "stress between $R \\/ 2$ and $R$ has, in its steady cycle, no plastic strain in "
            "tension and a compressive mean stress. If the bulk yields in both "
            "directions, a specimen with a layer of area fraction $phi$ and a yield stress "
            "between $R \\/ 2$ and $R$ should then show a compressive mean stress of about "
            "$phi (sigma_y - R \\/ 2)$ that develops as the layer approaches its steady cycle. "
            "Records of strain-controlled dwell tests on carburised specimens would provide a "
            "test of this prediction.",
        ),
        "### Effect of strain hardening",
        text(
            "The theorems are for perfect plasticity. The cycle was also computed with the",
            "hardening law of Armstrong and Frederick. A slice with the saturated strength $h$",
            f"first yields at $theta h$ with $theta = {law['first_yield']:g}$. From there its",
            "back stress $alpha$ follows the plastic strain $epsilon^p$ by",
        ),
        tb.equation(
            "d alpha = g ((1 - theta) h thin d epsilon^p - alpha thin abs(d epsilon^p))",
            label="eq:hardening",
        ),
        text(
            f"with $g = {law['rate']:g} \\/ epsilon_(y B)$, so that its strength saturates at",
            "$h$. The constants $theta$ and $g$ are assumed. In the computed cases the",
            "qualitative behaviour is unchanged. At a strain range of three bulk yield strains",
            "the start-of-dwell stress ceases to increase with the strength, and the slices of",
            "high strength start far below their strength. The values differ: the slices with",
            f"1.5 and 2.5 times that of the bulk start at {hard['start'][1]:.2f} and",
            f"{hard['start'][3]:.2f} times the yield stress of the bulk, against",
            f"{hard['perfectly_plastic'][1]:.2f} and {hard['perfectly_plastic'][3]:.2f} for",
            "perfect plasticity (@fig:cycle, open squares). The creep strain at the surface",
            "equals that of the bulk at a lower strain range,",
            f"{f.percent(overtakes['0.9']['hardening'])} % and",
            f"{f.percent(overtakes['0.7']['hardening'])} % for dwells in which the bulk relaxes",
            "from its yield stress to 0.9 and 0.7 of it, where perfect plasticity gives",
            f"{f.percent(overtakes['0.9']['perfectly_plastic'])} % for both.",
        ),
    ]
