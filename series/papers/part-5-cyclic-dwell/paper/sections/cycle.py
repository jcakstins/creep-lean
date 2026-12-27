"""Section 5: the cycle. The start-of-dwell stress of each slice from cycle to cycle, and
where that puts the layer against the bulk."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    bullets,
    proof,
    sig,
    text,
)

import figures
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    first = f.transient(3.0)
    dwell = f.results["transient"]["bulk_relaxed_to"]
    strain = 100 * f.yield_strain()  # one bulk yield strain, in per cent
    layer_elastic = 100 * f.steel["layer_proof"] / f.steel["modulus"]
    law = f.results["hardening"]
    hard = law["rows"]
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
            "**What they say.** The cycle returns a slice to its yield stress only if the",
            "slice yields in both directions, which needs $2 sigma_y <= R$. A harder slice",
            "keeps what the dwell took away. Its cycle moves down, dwell by dwell. If",
            "$sigma_y < R$ it meets the compressive yield stress in the end, and then carries",
            "a compressive mean stress of $sigma_y - R \\/ 2$. A slice with $sigma_y >= R$ does",
            "not yield in compression. Its starts fall to zero, and its mean stress to $-R \\/ 2$.",
            "The assumption that significant cycling",
            "removes the stresses of the layer [@chevalier2014b] therefore holds for a slice",
            "exactly when $2 sigma_y <= R$. By @eq:steady the start-of-dwell stress is",
            "highest, at $R \\/ 2$, in the slice with $sigma_y = R \\/ 2$, and falls on",
            "either side of it (@fig:cycle, left). In the steady cycle half the elastic stress",
            "range is thus an upper bound on the start-of-dwell stress of every slice, reached",
            "only by a slice with $sigma_y = R \\/ 2$.",
        ),
        tb.figure(
            figures.cycle(f),
            caption=(
                "The steady cycle of a slice under strain control, against its yield stress, "
                "for strain ranges of 3, 4 and 6 bulk yield strains. Left: start-of-dwell "
                "stress. Lines are @eq:steady; filled "
                "points are the solver after "
                f"{f.results['cycle']['cycles']} cycles, where the hardest slices at a range "
                "of 3 are still falling towards their limit; open squares are a hardening law in "
                "place of perfect plasticity. Right: creep strain per cycle over the bulk's, "
                "for a dwell in which the bulk relaxes to 0.7 of its "
                "yield stress. The scale is logarithmic and stops at 0.0001."
            ),
            label="fig:cycle",
        ),
        n.statement(
            "regions",
            """Let the bulk creep by Norton's law with the exponent $n$ and have the yield stress
            $sigma_(y B)$. Let a slice of the layer have the yield stress $sigma_y >= sigma_(y B)$,
            the same modulus, and a creep rate $k >= 1$ times lower at the same stress. Compare
            their steady cycles under strain control, for dwells of any one length. If
            $R <= 2 sigma_(y B)$, the creep strain per cycle of the slice is at most the
            bulk's. If $R >= 2 sigma_(y B)$, it is at most the bulk's when
            $sigma_y >= R - sigma_(y B)$, and at least the bulk's when
            $k^(1 \\/ n) sigma_(y B) <= sigma_y <= R - k^(1 \\/ n) sigma_(y B)$.""",
        ),
        proof(
            "By @eq:steady the bulk starts its dwells at $R - sigma_(y B)$, or at zero, in the",
            "first case and at $sigma_(y B)$ in the second, and the slice at",
            f"$min(sigma_y, R - sigma_y)$ or zero. Apply {n.name('less')} where the slice",
            f"starts no higher than the bulk, and {n.name('more')} where it starts at least",
            "$k^(1 \\/ n)$ times higher.",
        ),
        text(
            "**What follows for a carburised layer.** Four things, all from the model. All slices",
            "are given the modulus of the bulk; @sec:limits says what a stiffer layer changes.",
        ),
        bullets(
            "*Three ranges of strain.* With the proof stresses and modulus of the cast of "
            "[@eatonmckay2022], the bulk yields in both directions above a strain range of "
            f"{f.percent('bulk_yields_both_ways')} %. Below that no slice of the layer has, once "
            "its cycle has settled, more creep strain per cycle than the bulk. In the settled "
            "cycle the surface of the layer has no more than the "
            f"bulk up to {f.percent('surface_no_higher_than_bulk')} %, at least as much for every "
            f"dwell length above {f.percent('surface_ahead_for_any_dwell')} %, and restarts at "
            f"its own yield stress above {f.percent('surface_yields_both_ways')} %. If the creep "
            "strength rises with the yield stress as assumed in @sec:limits, the softest slices "
            f"of the layer are ahead of the bulk already just above "
            f"{f.percent('bulk_yields_both_ways')} %. That is consistent with the limit near 0.3 % "
            "that the numerical study of [@chevalier2018] gives for the layer as one "
            "material with a start-of-dwell stress of half its cyclic stress range. What "
            "the slices add is which part of the layer is ahead at each strain range, and "
            "that the surface is the last.",
            "*The worst slice can be below the surface.* At a strain range of three bulk "
            f"yield strains, and for a dwell in which the bulk relaxes to {dwell:g} of its yield "
            "stress, the slice with a yield stress of 1.5 has "
            f"{sig(f.solver(3.0, 'solver_creep_over_bulk', 1.5), 2)} times the creep strain "
            "of the bulk per cycle, the slice at 2.0 has "
            f"{sig(f.solver(3.0, 'solver_creep_over_bulk', 2.0), 2)} times, and the surface "
            "almost none (@fig:cycle, right). [@chevalier2014b] found a peak below the "
            "surface in one dwell, from a different cause.",
            "*The cost of the surface comes at the start.* At a strain range of three the "
            "first dwell finds the surface slice at its yield stress. For a dwell in "
            f"which the bulk relaxes to {dwell:g} of its yield stress, it then has "
            f"{sig(first['first_creep_over_bulk'], 2)} times the creep strain of the bulk, "
            f"{sig(first['first_creep'] * strain, 2)} % for this cast. Over "
            f"{f.results['transient']['cycles']} cycles it "
            f"accumulates {sig(first['creep_after_all_cycles'] * strain, 2)} % in total, "
            f"while the bulk accumulates {sig(first['bulk_creep_per_cycle'] * strain, 2)} % in "
            "every cycle. By the "
            f"argument of {n.name('once')} the total before the slice first yields in "
            "compression is at most its first elastic strain, "
            f"{sig(layer_elastic, 2)} % here, which is about half the bounding creep "
            "ductility of 0.75 % advised for the layer [@chevalier2018].",
        ),
        tb.figure(
            figures.regions(f),
            caption=(
                f"{n.name('regions')} as a map. Grey: the slice has no more creep strain per "
                "cycle than the bulk for every dwell length. Blue: at least as much for every "
                "dwell length. Between them the answer depends on the dwell length; the dotted "
                "and dashed lines are equal creep strain for dwells in which the bulk relaxes "
                "to 0.9 and 0.7 of its yield stress. The blue line is the slice with the "
                "highest start-of-dwell stress. The creep strength of a slice is taken to "
                "rise with its yield stress, to "
                f"{sig(f.strength_ratio, 3)} times the bulk's at the surface (assumed). The "
                "top axis uses the proof stress and modulus of [@eatonmckay2022]."
            ),
            label="fig:regions",
        ),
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
            f"with $g = {law['rate']:g} \\/ epsilon_(y B)$, so that its strength saturates at $h$.",
            "The constants $theta$ and $g$ are assumed. The start-of-dwell stress still",
            "peaks near $sigma_y = R \\/ 2$ and falls for harder slices, but the values",
            "differ: at a strain range of three the slices of strength 1.5 and 2.5 start at",
            f"{sig(hard[0]['start'][1], 2)} and {sig(hard[0]['start'][3], 2)} against",
            f"{sig(hard[0]['perfectly_plastic'][1], 2)} and",
            f"{sig(hard[0]['perfectly_plastic'][3], 2)} (@fig:cycle, open squares).",
        ),
    ]
