"""Section 5: the cycle. The start-of-dwell stress of each slice from cycle to cycle, and
where that puts the layer against the bulk."""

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
        "## The cycle {#sec:cycle}",
        text(
            "Now the strain is cycled, with $Z = 1$. @eq:map gives the start of each dwell",
            "from the dwell before it. Repeating it gives the cycle that a slice settles",
            "into, and the start-of-dwell stress of that cycle:",
        ),
        tb.equation(
            "sigma_0^oo = max(0, min(sigma_y, R - sigma_y))",
            label="eq:steady",
        ),
        n.statement(
            "steady",
            """Let slices be cycled under strain control with dwells of one length, and let
            the first dwell of each start in tension or at zero stress. Let the creep rate of
            each be zero at zero stress, positive in tension and not falling with stress, as in
            Norton's law. The start-of-dwell stress of a
            slice with $2 sigma_y >= R$ does not rise from the second dwell on, and it tends
            to $max(R - sigma_y, 0)$. The steady start-of-dwell stress of any slice is
            @eq:steady. It is at most $R \\/ 2$, and equal to it only for
            $sigma_y = R \\/ 2$. With elastic follow-up, let every dwell start at the same strain
            of the section, and let $R$ be the elastic stress range of the slice on loading. If
            the start-of-dwell stress of the slice repeats from cycle to cycle, with a positive
            inelastic strain in each dwell, it is $min(sigma_y, R - sigma_y)$.""",
        ),
        proof(
            "A dwell never takes the stress below zero, because creep stops there. It takes at",
            "least as much off a higher start as off a lower one",
            f"({n.name('more')} with $q = 1$), and a positive amount off any positive start.",
            "By @eq:map each start is the end of the dwell before it,",
            "unless that is below $R - sigma_y$. The starts therefore fall and are bounded",
            "below, so they converge. If the limit were above both $R - sigma_y$ and zero,",
            "every dwell would take off at least what a dwell from the limit takes, and the",
            "starts would fall without bound. A slice with $2 sigma_y <= R$ restarts at",
            "$sigma_y$ by the",
            "first line of @eq:map. The smaller of $sigma_y$ and $R - sigma_y$ is at most",
            "half their sum, $R \\/ 2$, and equal to it only when the two are equal. With",
            "follow-up @eq:map holds with a $rho$ that is positive, so a start that repeats is",
            "$sigma_y$ in its first line and cannot be $sigma_0 - rho$ in its second.",
        ),
        n.statement(
            "steady-cycle",
            """In its steady cycle under strain control, with the creep laws of the last
            proposition, a slice with $sigma_y <= R <= 2 sigma_y$ reaches its compressive yield
            stress on unloading and reloads without yielding in tension. Its plastic strain in
            compression each cycle equals the creep strain of its dwell.""",
        ),
        proof(
            "From $R - sigma_y$ less the drop $rho$ of the dwell, unloading through $R$",
            "would reach $-sigma_y - rho$ elastically, which is $rho$ beyond yield.",
            "Reloading from $-sigma_y$ through $R$ ends at $R - sigma_y$, within yield.",
        ),
        text(
            "**What they say.** The cycle returns a slice to its yield stress only if the slice",
            "yields in both directions, which needs $2 sigma_y <= R$. A harder slice keeps what",
            "the dwell took away. Its cycle moves down, dwell by dwell. If $sigma_y < R$ it",
            "meets the compressive yield stress in the end, and then carries a compressive mean",
            "stress of $sigma_y - R \\/ 2$. A slice with $sigma_y >= R$ does not yield in",
            "compression. Its starts fall to zero, and its mean stress to $-R \\/ 2$. The",
            "assumption that significant cycling removes the stresses of the layer",
            "[@chevalier2014b] therefore holds for a slice exactly when $2 sigma_y <= R$. By",
            "@eq:steady the start-of-dwell stress is highest, at $R \\/ 2$, for $sigma_y = R \\/",
            "2$ among slices of one modulus, and falls on either side of it. In the steady cycle",
            "half its own elastic stress range is thus an upper bound on the start-of-dwell",
            "stress of every slice, reached only by a slice with $sigma_y = R \\/ 2$. In a layer",
            "whose modulus rises towards the surface, $R$ rises with it, and the harder slices",
            "keep more of their stress (@fig:cycle, left).",
        ),
        tb.figure(
            figures.cycle(f),
            caption=(
                "The steady cycle of a slice under strain control, against its yield stress, "
                "for strain ranges of 3, 4 and 6 bulk yield strains. Left: start-of-dwell "
                "stress. Lines are @eq:steady; filled points are the solver after "
                f"{f.results['cycle']['cycles']} cycles; open squares are a hardening law in "
                "place of perfect plasticity, for the ranges of 3 and 4. Right: creep strain "
                "per cycle over the bulk's, for a dwell in which the bulk relaxes to 0.7 of its "
                "yield stress, on a logarithmic scale. The modulus and the creep strength of a "
                "slice rise linearly with its yield stress (assumed), to "
                f"{sig(f.stiffness_ratio, 3)} and {sig(f.strength_ratio, 3)} times the bulk's "
                f"at the surface, where the yield stress is {sig(f.surface_yield, 3)} times the "
                "bulk's."
            ),
            label="fig:cycle",
        ),
        text(
            "Together with the criterion of @sec:compare this gives the strain ranges at which a",
            "slice changes from behind the bulk to ahead of it. For a slice that is $m$ times as",
            "stiff as the bulk and creeps $k$ times more slowly they are",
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
            times the modulus of the bulk and a creep rate $k > 0$ times lower at the same stress.
            Compare their steady cycles under strain control, for dwells of any one length, and
            take $Delta epsilon_1$, $Delta epsilon_2$, $c$ and $C$ from @eq:ranges. If $sigma_y >=
            (2 m - c) sigma_(y B)$, the creep strain per cycle of the slice is at most the bulk's
            for every strain range up to $Delta epsilon_1$. If $sigma_y >= C sigma_(y B)$, it is at
            least the bulk's for every strain range from $Delta epsilon_2$ on. If $n > 1$ and
            $sigma_y > C sigma_(y B)$, then at every strain range between $Delta epsilon_1$ and
            $Delta epsilon_2$ it is above the bulk's for some dwell lengths and below it for
            others.""",
        ),
        proof(
            "Let $R$ be the elastic stress range of the bulk. That of the slice is $m R$. A",
            "strain range up to $Delta epsilon_1$ is $m R <= sigma_y + c sigma_(y B)$, and one",
            "from $Delta epsilon_2$ on is $m R >= sigma_y + C sigma_(y B)$. By @eq:steady the",
            "slice starts its dwells at the lower of $sigma_y$ and $m R - sigma_y$, or at zero",
            "if that is negative, and the bulk does the same with $m = 1$ and its own yield",
            "stress. From $Delta epsilon_2$ on both $sigma_y$ and $m R - sigma_y$ are at least",
            "$C sigma_(y B)$. The bulk never starts above $sigma_(y B)$, so the slice starts at",
            "least $C$ times higher. Up to $Delta epsilon_1$ the slice starts at most at $m R -",
            "sigma_y$, or at zero. For $R >= 2 sigma_(y B)$ the bulk starts at $sigma_(y B)$,",
            "and $m R - sigma_y$ is at most $c$ times that. For $sigma_(y B) <= R <= 2 sigma_(y",
            "B)$ the bulk starts at $R - sigma_(y B)$. The difference $m R - sigma_y - c (R -",
            "sigma_(y B))$ does not fall with $R$, because $m >= c$, and at $R = 2 sigma_(y B)$",
            "it is $(2 m - c) sigma_(y B) - sigma_y <= 0$. For $R <= sigma_(y B)$ the bulk",
            "starts at zero, and so does the slice, because $m R <= m sigma_(y B) <= (2 m - c)",
            "sigma_(y B) <= sigma_y$. The slice thus starts at most $c$ times as high as the",
            f"bulk throughout. In both cases {n.name('complete')} gives the result.",
            end=False,
        ),
        closing(
            "Now let $n > 1$ and $sigma_y > C sigma_(y B)$, and let $m R$ lie between $sigma_y +",
            "c sigma_(y B)$ and $sigma_y + C sigma_(y B)$. Then $m R - sigma_y$ lies between $c$",
            "and $C$ times $sigma_(y B)$. That is positive and below $sigma_y$, so the slice",
            "starts its dwells there. The bulk starts at $sigma_(y B)$ for $R >= 2 sigma_(y B)$.",
            "For a smaller $R$ it starts lower, at $R - sigma_(y B)$, which is positive, because",
            "$m R > sigma_y > m sigma_(y B)$. The slice then still starts more than $c$ times as",
            "high as the bulk. The difference $m R - sigma_y - C (R - sigma_(y B))$ does not",
            "rise with $R$, because $m <= C$, and at $R = sigma_(y B)$ it is $m sigma_(y B) -",
            "sigma_y < 0$, so the slice also starts less than $C$ times as high. The last part",
            f"of {n.name('complete')} gives the result.",
        ),
        text(
            "@eq:ranges needs only three ratios of the layer to the bulk: of the yield stresses,",
            "of the moduli and of the creep strengths. The higher the yield stress of a slice,",
            "the wider the range of strain over which it stays behind the bulk, and the stiffer",
            "the slice, the narrower that range. The condition on the yield stress is needed for",
            "the band between $Delta epsilon_1$ and $Delta epsilon_2$: a slice softer than $C",
            "sigma_(y B)$ can be ahead there for every dwell length.",
        ),
        text(
            "**What follows for a carburised layer.** Five things, all from the model, with the",
            "ratios of the yield stresses, the moduli and the creep rates of @sec:compare.",
            "Strain ranges in per cent are rounded to the nearest 0.01 %.",
        ),
        bullets(
            "*Three ranges of strain.* With the proof stresses and modulus of the cast of "
            "[@eatonmckay2022], the bulk yields in both directions above a strain range of "
            f"{f.percent(f.steel['bulk_yields_both_ways'])} %. In the settled cycle the surface "
            "of the layer has no more creep strain per cycle than the bulk up to "
            f"{f.percent(surface['surface_behind_up_to'])} %, at least as much for every dwell "
            f"length from {f.percent(surface['surface_ahead_from'])} % on, and restarts at its "
            f"own yield stress above {f.percent(f.steel['surface_yields_both_ways'])} %. If "
            "modulus and creep strength rise with the yield stress as assumed in @sec:limits, "
            "no slice of the layer has more creep strain per cycle than the bulk below "
            f"{f.percent(f.steel['bulk_yields_both_ways'])} %, and the softest slices are ahead "
            "of the bulk just above it. That is consistent with the limit near 0.3 % that the "
            "numerical study of [@chevalier2018] gives for the layer as one material with a "
            "start-of-dwell stress of half its cyclic stress range. With the "
            "assumed rise of the modulus and the creep strength, the slices add which part of the "
            "layer is ahead at each strain range, and that the surface is the last.",
            "*The worst slice can be below the surface.* At a strain range of three bulk "
            f"yield strains, and for a dwell in which the bulk relaxes to {dwell:g} of its yield "
            "stress, the slice with a yield stress of 1.75 has "
            f"{sig(f.solver(3.0, 'solver_creep_over_bulk', 1.75), 2)} times the creep strain "
            "of the bulk per cycle, the slice at 2.25 has "
            f"{sig(f.solver(3.0, 'solver_creep_over_bulk', 2.25), 2)} times, and the surface "
            f"{sig(first['last_creep_over_bulk'], 2)} times (@fig:cycle, right). [@chevalier2014b] "
            "found a peak below the surface in one dwell, from a different cause.",
            "*The cost of the surface comes at the start.* At a strain range of three the first "
            "dwell finds the surface slice at its yield stress, because the first loading takes "
            "it from zero stress through the whole range. For a dwell in which the bulk relaxes "
            f"to {dwell:g} of its yield stress, it then has "
            f"{sig(first['first_creep_over_bulk'], 2)} times the creep strain of the bulk, "
            f"{sig(first['first_creep'] * strain, 2)} % for this cast. From the second dwell on "
            "it has less than the bulk. At a strain range of 2.5 it is the same in the first "
            "dwell, and the slice then falls so low that it hardly creeps: it accumulates "
            f"{sig(longer['creep_before_compressive_yield'] * strain, 2)} % in total until it "
            f"first yields in compression, {longer['cycles_before_compressive_yield']} cycles "
            "later, while the bulk accumulates "
            f"{sig(longer['bulk_creep_per_cycle'] * strain, 1)} % in every cycle. By the "
            f"argument of {n.name('once')} the total before the slice first yields in "
            f"compression is at most its first elastic strain, {sig(layer_elastic, 2)} % here, "
            "which is about a third of the bounding creep ductility of 0.75 % advised for the "
            "layer [@chevalier2018]. In a cycle about zero strain the first loading is only "
            "half as long. The surface then starts its first dwell at "
            f"{sig(reversed_['first_start'], 3)} at a strain range of three, with "
            f"{sig(reversed_['first_creep_over_bulk'], 2)} times the creep strain of the bulk, "
            f"and the total of {sig(longer['creep_before_compressive_yield'] * strain, 2)} % "
            "falls to "
            f"{sig(longer['about_zero_strain']['creep_before_compressive_yield'] * strain, 2)} "
            "%.",
        ),
        tb.figure(
            figures.regions(f),
            caption=(
                f"{n.name('regions')} as a map. Grey: the slice has no more creep strain per "
                "cycle than the bulk for every dwell length. Blue: at least as much for every "
                "dwell length. White: the answer depends on the dwell length. The dotted and "
                "dashed lines are equal creep strain for dwells in which the bulk relaxes to "
                "0.9 and 0.7 of its yield stress. The right panel enlarges the frame in the "
                "left one, around the surface of the layer (thin grey line). The blue line is "
                "the slice with the highest start-of-dwell stress. The modulus and the creep "
                "strength of a slice are taken to rise with its yield stress, to "
                f"{sig(f.stiffness_ratio, 3)} and {sig(f.strength_ratio, 3)} times the bulk's "
                "at the surface (assumed). The top axis uses the proof stress and modulus of "
                "[@eatonmckay2022]."
            ),
            label="fig:regions",
        ),
        bullets(
            "*The stiffness of the layer matters.* A surface with the modulus of the bulk would "
            "have no more creep strain than the bulk up to "
            f"{f.percent(same['surface_behind_up_to'])} % and at least as much from "
            f"{f.percent(same['surface_ahead_from'])} % on (@tbl:stiffness). A stiffer layer is "
            "loaded to a higher stress at the same strain and restarts higher, so both strain "
            "ranges fall. At a large strain range, where every slice restarts at its yield "
            "stress, the stiffer layer has less creep strain, because it has less elastic "
            "strain to lose.",
        ),
        tables.stiffness(f),
        bullets(
            "*Fatigue and mean stress.* Every slice has the strain range of the section, so "
            "in this model fatigue damage differs between layer and bulk only through "
            f"their endurance. By {n.name('steady-cycle')} a slice with a yield "
            "stress between $R \\/ 2$ and $R$ has, in its steady cycle, no plastic strain in "
            "tension and a compressive mean stress. If the bulk yields in both "
            "directions, a specimen with a layer of area fraction $phi$ and a yield stress "
            "between $R \\/ 2$ and $R$ should then show a compressive mean stress of about "
            "$phi (sigma_y - R \\/ 2)$ that builds up over the first dwells. Records of "
            "strain-controlled dwell tests on carburised specimens would test this.",
        ),
        text(
            "**A check outside the theorems.** The cycle was also computed with the hardening",
            "law of Armstrong and Frederick in place of perfect plasticity. A slice with the",
            "saturated strength $h$ first yields at $theta h$ with "
            f"$theta = {law['first_yield']:g}$. From there its "
            "back stress $alpha$ follows the plastic strain $epsilon^p$ by",
        ),
        tb.equation(
            "d alpha = g ((1 - theta) h thin d epsilon^p - alpha thin abs(d epsilon^p))",
            label="eq:hardening",
        ),
        text(
            f"with $g = {law['rate']:g} \\/ epsilon_(y B)$, so that its strength saturates at",
            "$h$. The constants $theta$ and $g$ are assumed. The pattern stays. At a strain",
            "range of three the start-of-dwell stress stops rising with the strength, and the",
            "hard slices start far below their own. The values differ: the slices of strength",
            f"1.5 and 2.5 start at {hard['start'][1]:.2f} and {hard['start'][3]:.2f},",
            f"against {hard['perfectly_plastic'][1]:.2f} and",
            f"{hard['perfectly_plastic'][3]:.2f} (@fig:cycle, open squares). The surface has",
            "the creep strain of the bulk at a lower strain range,",
            f"{f.percent(overtakes['0.9']['hardening'])} % and",
            f"{f.percent(overtakes['0.7']['hardening'])} % for dwells in which the bulk relaxes",
            "from its yield stress to 0.9 and 0.7 of it, where perfect plasticity gives",
            f"{f.percent(overtakes['0.9']['perfectly_plastic'])} % for both.",
        ),
    ]
