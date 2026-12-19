"""Section 8: what an assessor could do differently, each point resting on a theorem, and
what the results do not change."""

from __future__ import annotations

import tables
from context import Context
from sources import number
from wording import hours, percent_less, percent_more, sig, text


def section(paper: Context) -> list:
    return [
        "## What an assessor could do differently {#sec:assessment}",
        text(
            "Most of this paper proves that rules already in use are safe, and says exactly",
            "when. On its own that changes no number in an assessment. The six points below",
            "are what could be done differently. Each rests on a theorem, and each states the",
            "condition under which it holds. None is a proposal to change R5, which the",
            "authors of this draft have not consulted.",
        ),
        *_points(paper),
        *_unchanged(paper),
    ]


def _points(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    held_rate, held_modified = results["constraint"]["cases"]
    held_stress = [
        case["held_mean_stress"]["spindler_rate_dependent"]["critical"]
        for case in (held_rate, held_modified)
    ]
    follow_ups = [number(z) for z in results["follow_up_benefit"]["follow_ups"]]
    three, five = follow_ups.index(3.0), follow_ups.index(5.0)
    step = [
        row["damage"][five] / row["damage"][three] for row in tables.benefit_rows(results, 1500.0)
    ]
    growth = results["follow_up_scan"]["proportional_growth"]["primary_creep_restarted"]
    base_scatter = tables.scatter_rows(results, "primary creep restarted")
    variants = {row["constant"]: row for row in results["ductility_ranges"]["variants"]}
    base, cast_bq = variants["published curve"], variants["cast BQ, stress-modified"]
    rate_only, shelved = (
        variants["cast BQ, rate only"],
        variants["cast BQ, stress-modified, shelved"],
    )
    (at_300,) = tables.bound_rows(
        results,
        model="full law, primary creep restarted",
        follow_up=3.0,
        dwell=1500.0,
        start_stress=300.0,
    )
    bound_rows = tables.bound_rows(
        results, model="full law, primary creep restarted", follow_up=3.0, dwell=1500.0
    )
    over_mean = [row["bound"] / row["mean_law_damage"] for row in bound_rows]
    drop = [
        1 - row["bar_damage_creeping_shank"] / row["dwell_model_damage"]
        for row in results["stepped_bar"]
    ]
    return [
        text(
            "**1. Bounds when the follow-up factor is uncertain or varies in time.** When the",
            "damage rate does not fall with stress, the damage of a dwell whose factor varies",
            "lies between those of the dwells with its smallest and its largest value",
            f"({n.name('follow-up')}(ii)). For a constant factor the damage also grows at most",
            f"in proportion to $Z$ ({n.name('proportional')}). So an over-estimate of $Z$ by a",
            "factor $r$ over-estimates the damage by a factor between 1 and $r$, and a damage",
            "computed at one value can be scaled to bound the damage at a larger one. With the",
            "public data, going from $Z = 3$ to $Z = 5$ raises the damage per dwell by",
            f"{percent_more(min(step))} to {percent_more(max(step))} %, against the 67 % of",
            f"proportional growth. {n.name('proportional')} is proved for creep without",
            "hardening and without a primary load; with primary creep restarted, proportional",
            f"growth was exceeded in {growth['above_proportional']} of {growth['cases']} cases,",
            f"by at most {percent_more(growth['largest_growth_over_proportional'])} %.",
        ),
        text(
            "**2. A closed form for the damage of a dwell.** For a constant follow-up factor,",
            "no primary load, a creep law without hardening and a ductility that depends on",
            "strain rate and stress, the damage is an integral over stress",
            f"({n.name('stress-integral')}). For Norton creep it is the reference damage times",
            f"the master curve, @eq:master ({n.name('master-curve')}). This generalises the",
            "lower-shelf estimate $Z Delta sigma \\/ (overline(E) epsilon_L)$ and gives a",
            "hand check on the post-processing of a finite-element analysis: once the start",
            "stress, the dwell length and the follow-up factor are given, the stress at the",
            "end of the dwell fixes the damage.",
        ),
        text(
            "**3. Primary load.** The creep strain of a dwell splits exactly into forward",
            "creep at the primary stress plus $Z_s (sigma_0 - sigma) \\/ overline(E)$",
            f"({n.name('primary')}(iii)), which converts between the two definitions of the",
            f"follow-up factor, @eq:conv ({n.name('conversion')}). For the same numerical",
            "value of the factor, letting the stress relax towards zero and clipping it at",
            "the primary stress under-estimates the damage whenever the damage rate does not",
            f"fall with stress ({n.name('primary')}(vi)).",
        ),
        text(
            "**4. Which creep law is bounding.** The fastest creep law of the scatter band is",
            "the worst case when the ductility is constant, or depends on stress only and",
            f"does not rise with it ({n.name('clock')}(ii)). When the ductility rises with",
            "strain rate it need not be. For Norton creep and a ductility between its shelves",
            f"there is a simple test ({n.name('worst-case')}). If the fastest law leaves the",
            "stress at the end of the dwell above $x^* sigma_0$, it is the bounding law.",
            "Otherwise the fastest law under-estimates the damage, and the bounding law is the",
            "one that relaxes the stress to $x^* sigma_0$, or the slowest of the band if even",
            "that law relaxes the stress further. The ratio $x^*$",
            "depends only on the creep exponent and the two exponents of the ductility. It is",
            f"{sig(base['worst_relaxation_ratio'], 2)} for the base curve and",
            f"{sig(cast_bq['worst_relaxation_ratio'], 2)} for the published stress-modified",
            "exponents of cast BQ. The size of the effect depends on the ductility curve. In",
            "the runs with the full creep law, the most damaging creep rate of the band gave",
            f"at most {percent_more(tables.largest_ratio(base_scatter, follow_up=3.0))} % more",
            "damage than the fastest for $Z = 3$ and",
            f"{percent_more(tables.largest_ratio(base_scatter, follow_up=1.0))} % for $Z = 1$",
            f"with the base curve, {percent_more(rate_only['largest_worst_over_fastest'])} %",
            "with the published fit against strain rate, and a factor of up to",
            f"{sig(cast_bq['largest_worst_over_fastest'], 2)} with the published",
            f"stress-modified fit ({sig(shelved['largest_worst_over_fastest'], 2)} when that",
            "fit is given shelves). An assessment that samples the creep rate, as",
            "probabilistic assessments do, covers this without further action. A deterministic",
            "assessment that took the fastest creep law as the conservative one would not.",
            "The public sources do not say which creep law R5 prescribes for the relaxation",
            "calculation.",
        ),
        text(
            "**5. A damage bound that needs no creep law.** For Norton creep the damage of a",
            f"dwell is at most @eq:bound whatever the creep coefficient ({n.name('shelves')}).",
            "Its inputs are the follow-up factor, the start stress, the dwell length, the",
            "modulus and the ductility curve. It can screen a dwell before any creep data are",
            "chosen, and it bounds the effect of creep-rate scatter in one step. It is not",
            "tight: at $Z = 3$ and 1500 h it is",
            f"{sig(min(over_mean), 2)} to {sig(max(over_mean), 2)} times the damage with the",
            "mean creep law, and it improves on the lower-shelf estimate only for short",
            "dwells. At $Z = 3$ and 300 MPa that means",
            f"{percent_less(at_300['bound'] / at_300['lower_shelf_estimate'])} %",
            "below the lower-shelf estimate at 1500 h, and no gain beyond about",
            f"{hours(float(sig(base['longest_useful_dwell'], 2)))} h with the base curve or",
            f"{hours(float(sig(rate_only['longest_useful_dwell'], 2)))} h with the published",
            "fit against strain rate. With a hardening creep law the bound is a numerical",
            "observation and not a theorem.",
        ),
        text(
            "**6. A follow-up factor from elastic compliances is an upper bound when the rest",
            "of the structure creeps too.** In the stepped bar of @sec:bar the damage in the",
            f"gauge is {100 * min(drop):.0f} to {100 * max(drop):.0f} % lower than the dwell",
            "model with the elastic factor gives. This is where an inelastic analysis buys",
            f"margin. For creep without hardening it follows from {n.name('follow-up')}(ii).",
        ),
        text(
            "**7. Where points 4 and 5 stop.** Both assume that the multiaxial ductility",
            "factor is constant through the dwell, which holds where the stress components",
            "relax in proportion, as at a free surface. Where a mean stress is held in place",
            "while the equivalent stress relaxes, the ductility falls through the dwell and",
            f"the picture changes ({n.name('constraint')}). The bound of point 5 no longer",
            "holds. The test of point 4 depends on the constraint ratio",
            "$a = lambda sigma_h \\/ sigma_0$: from",
            f"$a = {sig(held_rate['critical_constraint'], 2)}$ with the base curve and",
            f"$a = {sig(held_modified['critical_constraint'], 2)}$ with the published",
            "stress-modified exponents, the fastest creep law is the bounding one whatever",
            "the dwell (@tbl:constraint). With Spindler's rate-dependent multiaxial constants",
            "those are held mean stresses of",
            f"{100 * held_stress[0]:.0f} % and {100 * held_stress[1]:.0f} %",
            "of the start stress. Below the surface, at a stress concentration or close to a",
            "weld, points 4 and 5 therefore need the history of the mean stress from the",
            "structural analysis before they are used.",
        ),
    ]


def _unchanged(paper: Context) -> list:
    n = paper.numbered
    return [
        "### What the results do not change",
        text(
            "The value $Z = 3$ is a statement about structures, not about the dwell equation,",
            "and nothing here proves or disproves it. The results add the price of the choice",
            "(point 1). Neglecting relaxation is conservative whenever the damage rate does",
            f"not fall with stress ({n.name('follow-up')}(iii), {n.name('direction')}), which",
            "for Norton creep holds with every ductility curve considered here. It is not true",
            "“in any situation” as a mathematical statement, because it fails when",
            "$n_1 > 1 + m_1 \\/ n$ and for the hardening law of the counterexample",
            f"({n.name('hardening')}). Neither exception resembles the public data for Type",
            "316H. The point is that the rule depends on properties of the material laws, and",
            "those properties are now explicit.",
        ),
        text(
            "Which ductility constants matter can be said exactly. The direction of the",
            "follow-up effect depends on the exponents alone, through",
            "$n_1 <= 1 + m_1 \\/ n$. The worst-case ratio $x^*$ and the peak $kappa$ depend on",
            "$n$, $n_1$ and $m_1$ alone. The level of the curve and its shelves set the size",
            "of the damage, how far the fastest creep law can mislead and where the bound of",
            "point 5 is useful. An assessor with the R66 constants can evaluate @eq:root and",
            "@eq:useful directly.",
        ),
    ]
