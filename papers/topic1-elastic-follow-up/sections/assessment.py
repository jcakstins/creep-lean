"""Section 6: what an assessor could do differently, the limits of the work and the
conclusions, in one place so that nothing is said three times."""

from __future__ import annotations

import math

import tables
from context import Context
from sources import number
from wording import count, hours, percent_less, percent_more, sig, steps, text


def section(paper: Context) -> list:
    return [
        "## Use in assessment, limits and conclusions {#sec:assessment}",
        text(
            "The new results say which creep law is the bounding one for a dwell, and give",
            "a bound that needs none. The points below are what an assessor could do",
            "differently. Each rests on a theorem, and each states the condition under which",
            "it holds. None is a proposal to change R5, which the authors of this draft have",
            "not consulted.",
        ),
        *_points(paper),
        *_unchanged(paper),
        *_limits(paper),
        *_conclusions(paper),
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
        "### What an assessor could do differently",
        text(
            "**1. Which creep law is bounding.** The fastest creep law of the scatter band is",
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
            "**2. A damage bound that needs no creep law.** For Norton creep the damage of a",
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
            "**3. Where points 1 and 2 stop.** Both assume that the multiaxial ductility",
            "factor is constant through the dwell, which holds where the stress components",
            "relax in proportion, as at a free surface. Where a mean stress is held in place",
            "while the equivalent stress relaxes, the ductility falls through the dwell and",
            f"the picture changes ({n.name('constraint')}). The bound of point 2 no longer",
            "holds. The test of point 1 depends on the constraint ratio",
            "$a = lambda sigma_h \\/ sigma_0$: from",
            f"$a = {sig(held_rate['critical_constraint'], 2)}$ with the base curve and",
            f"$a = {sig(held_modified['critical_constraint'], 2)}$ with the published",
            "stress-modified exponents, the fastest creep law is the bounding one whatever",
            "the dwell (@tbl:constraint). With Spindler's rate-dependent multiaxial constants",
            "those are held mean stresses of",
            f"{100 * held_stress[0]:.0f} % and {100 * held_stress[1]:.0f} %",
            "of the start stress. Below the surface, at a stress concentration or close to a",
            "weld, points 1 and 2 therefore need the history of the mean stress from the",
            "structural analysis before they are used.",
        ),
        text(
            "**4. A closed form for the damage of a dwell.** For a constant follow-up factor,",
            "no primary load, a creep law without hardening and a ductility that depends on",
            "strain rate and stress, the damage is an integral over stress",
            f"({n.name('stress-integral')}). For Norton creep it is the reference damage times",
            f"the master curve, @eq:master ({n.name('master-curve')}). This generalises the",
            "lower-shelf estimate $Z Delta sigma \\/ (overline(E) epsilon_L)$ and gives a",
            "hand check on the post-processing of a finite-element analysis: once the start",
            "stress, the dwell length and the follow-up factor are given, the stress at the",
            "end of the dwell fixes the damage.",
        ),
        "Three further points come from the supporting results of @sec:rules.",
        text(
            "**5. Bounds when the follow-up factor is uncertain or varies in time.** When the",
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
            f"by at most {percent_more(growth['largest_growth_over_proportional'])} %",
            f"({n.study('study-follow-up')}).",
        ),
        text(
            "**6. Primary load.** The creep strain of a dwell splits exactly into forward",
            "creep at the primary stress plus $Z_s (sigma_0 - sigma) \\/ overline(E)$",
            f"({n.name('primary')}(iii)), which converts between the two definitions of the",
            f"follow-up factor, @eq:conv ({n.name('conversion')}). For the same numerical",
            "value of the factor, letting the stress relax towards zero and clipping it at",
            "the primary stress under-estimates the damage whenever the damage rate does not",
            f"fall with stress ({n.name('primary')}(vi)).",
        ),
        text(
            "**7. A follow-up factor from elastic compliances is an upper bound when the rest",
            "of the structure creeps too.** In the stepped bar of",
            f"{n.study('study-stepped-bar')} the damage in the",
            f"gauge is {100 * min(drop):.0f} to {100 * max(drop):.0f} % lower than the dwell",
            "model with the elastic factor gives. This is where an inelastic analysis buys",
            f"margin. For creep without hardening it follows from {n.name('follow-up')}(ii).",
        ),
    ]


def _unchanged(paper: Context) -> list:
    n = paper.numbered
    return [
        text(
            "**What the results do not change.**",
            "The value $Z = 3$ is a statement about structures, not about the dwell equation,",
            "and nothing here proves or disproves it. The results add the price of the choice",
            "(point 5). Neglecting relaxation is conservative whenever the damage rate does",
            f"not fall with stress ({n.name('follow-up')}(iii), {n.name('direction')}), which",
            "for Norton creep holds with every ductility curve considered here. It is not true",
            "“in any situation” as a mathematical statement, because it fails when",
            "$n_1 > 1 + m_1 \\/ n$ and for the hardening law of the counterexample",
            f"({n.name('hardening')}). Neither exception resembles the public data for Type",
            "316H. The point is that the rule depends on properties of the material laws, and",
            "those properties are now explicit. Which ductility constants matter is set out",
            "in @sec:ductility; an assessor with the R66 constants can evaluate @eq:root and",
            "@eq:useful directly.",
        ),
    ]


def _limits(paper: Context) -> list:
    n = paper.numbered
    low_stress = max(paper.results["relaxation_tests"]["rows"], key=_miss)
    scan = paper.results["follow_up_scan"]
    return [
        "### Limits and further work {#sec:limits}",
        text(
            "**The model.** It is a single point with a scalar stress, in a tensile dwell at",
            "one temperature. The stress at the start of the dwell is an input. Solutions of",
            "the dwell equations are assumed to exist, except for Norton creep. The multiaxial",
            "ductility factor is constant only when the stress state relaxes proportionally.",
            "@sec:constraint treats the opposite limit, a mean stress that is held, with an",
            "exponential factor used beyond the stress states of the tests it was fitted to;",
            "a mean stress that relaxes in part, which is what a structure would give, is",
            "not modelled. There the stress dependence of the ductility is taken at the",
            "equivalent stress and not, as in R5, at the maximum principal stress (@sec:held).",
            "Compressive dwells, a change of temperature within a dwell and a start stress",
            "below the primary stress are not modelled.",
        ),
        text(
            "**What is not proved.** No theorem covers a primary load together with strain",
            f"hardening, which is the combination that practice uses; the {scan['cases']}-case",
            f"scan of {n.study('study-follow-up')} supports it. No theorem covers the",
            "two-branch creep law together with a",
            "rate-dependent ductility. The master curve, the worst-case ratio and the bound",
            f"({n.name('master-curve')} to {n.name('shelves')}) are proved for Norton creep",
            "with a constant follow-up factor and no primary load; for the full creep law",
            "they are numerical observations, and the relaxation tests of @sec:experiments",
            "show that primary creep carries most of the measured relaxation. The critical",
            "constraint ratio of @sec:held is numerical; only the sufficient value",
            f"$1 + m_1 - n_1$ is proved ({n.name('constraint')}). The bounding",
            f"cycle ({n.name('bounding-cycle')}) and the results for a factor that varies in",
            "time are proved without a primary load.",
        ),
        text(
            "**Data.** The material data are public mean values. The base ductility curve was",
            "read by eye from a published plot. The published fits belong to one cast, and",
            "the stress-modified fit is used here at 550 °C, below the 570 to 700 °C of the",
            "tests it was fitted to; that changes its level and not its exponents. A later",
            "paper on the method [@spindlerpayten2011] was not available to this work. The",
            "creep law is stated to be valid up to 1 % strain. The elastic constants and the",
            "stresses are assumed round numbers. The numbers in @sec:numerics show the size of",
            "effects in the model and should not be read as an assessment.",
        ),
        text(
            "**Experiments.** The relaxation model is not validated at low stress: in the one",
            f"test from {low_stress['start_stress']:g} MPa its stress drop was",
            f"{tables.stress_drop_ratio(low_stress):.1f} times the measured one. What no",
            "experiment tests is in conclusion 4 below and in @sec:experiments.",
        ),
        text(
            "**What only access to R5 can settle.** Three points could not be checked from",
            "public sources: whether the current revision defines $Z_s$ through @eq:floor,",
            'and which stress it uses for $sigma_"ss"$; the ductility constants that',
            "assessments use for Type 316H; and whether R5 prescribes mean or bounding creep",
            "data for the relaxation calculation.",
        ),
        text(
            "**Novelty.** The results of @sec:new, and the two short consequences among the",
            f"supporting results ({n.name('proportional')}, {n.name('conversion')}), are",
            "called new only in the sense that they",
            "were not found in the literature reviewed. The search was made by an AI model",
            "over openly accessible sources and the papers that the first author supplied. R5",
            "itself, its supporting reports and conference proceedings behind a paywall were",
            "not searched, and results of this kind may exist there.",
        ),
        text(
            "**Review.** The modelling choices were checked against the published sources by",
            "the AI model that produced this draft, and the Lean definitions were audited in a",
            "second, independent run of the model. Neither is a substitute for review by an",
            "engineer who uses the procedure. The proposed second author has not yet seen the",
            "draft.",
        ),
        text(
            "**Further work.** Parts II to IV of this series concern carburisation",
            "(https://github.com/jcakstins/two-material-creep). A carburised surface layer",
            "has a different creep strength and ductility from the metal beneath it",
            "[@cakstins2020], so each layer acts as elastic follow-up for the other, and the",
            "ordering and bounding results of this paper are the lemmas that those parts use.",
            "Two extensions of this part remain: a theorem for a primary load with strain",
            "hardening, and the evolution of the start-of-dwell stress from cycle to cycle.",
        ),
    ]


def _conclusions(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    statements = len(paper.sources.statements)
    scan = results["follow_up_scan"]
    variants = {row["constant"]: row for row in results["ductility_ranges"]["variants"]}
    base, cast_bq = variants["published curve"], variants["cast BQ, stress-modified"]
    with_follow_up = results["follow_up_tests"]["rows"]
    tests = results["relaxation_tests"]["rows"] + with_follow_up
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in tests)
    return [
        "### Conclusions {#sec:conclusions}",
        text(
            "For one dwell at one material point, with the stress relaxing under elastic",
            "follow-up as in R5 and creep damage counted by ductility exhaustion:",
        ),
        steps(
            f"""For Norton creep the damage of a dwell is a reference damage, which contains
            no creep law, times one curve of the relaxation ratio ({n.name("master-curve")}).
            The creep rate that gives the most damage is the one that relaxes the stress to
            $x^*$ of its start value ({n.name("worst-case")}): $x^*$ is
            {sig(base["worst_relaxation_ratio"], 2)} for the base curve and
            {sig(cast_bq["worst_relaxation_ratio"], 2)} for the published stress-modified
            exponents of one cast. The fastest creep law of a scatter band is therefore the
            bounding one only for dwells that relax the stress little. With the published
            stress-modified fit and the full creep law, the most damaging creep rate of the
            band gave up to {sig(cast_bq["largest_worst_over_fastest"], 2)} times the damage
            of the fastest.""",
            f"""The peak of that curve bounds the damage of a dwell without any creep
            coefficient ({n.name("shelves")}). The bound is not tight, and it improves on the
            lower-shelf estimate only for short dwells; point 2 above gives the sizes.""",
            f"""Conclusions 1 and 2 need the stress components to relax in proportion. If a
            mean stress is held in place while the equivalent stress relaxes, and the
            multiaxial ductility falls exponentially with the ratio of the two, the damage is
            unbounded in the creep coefficient, and from a constraint ratio
            $a = lambda sigma_h \\/ sigma_0$ of $1 + m_1 - n_1$ the fastest creep law is
            always the worst case ({n.name("constraint")}). Numerically that happens
            earlier, from the values of point 3: for the base curve at a small held mean
            stress, and for the published stress-modified exponents only at more than a
            uniaxial or an equal-biaxial stress holds.""",
            f"""With nothing fitted, the relaxation equation with follow-up reproduces
            {len(misses) - 1} of {len(misses)} published relaxation tests on Type 316H within
            {math.ceil(misses[-2]):.0f} MPa, {count(len(with_follow_up))} of them with
            measured follow-up factors up to
            {max(row["follow_up"] for row in with_follow_up):g}. It overstates the effect of
            follow-up on the remaining stress by {tables.follow_up_effect_excess(results)}
            and is not validated at low stress. Published tests
            support the direction of every follow-up result. The size of the damage effect,
            the master curve, the worst-case creep rate and the bound are predictions of the
            model that no published test was found to measure.""",
            f"""These results rest on rules that assessments already rely on, which hold under
            exact conditions (@sec:rules). A larger follow-up factor is the conservative
            choice for every creep law that is non-decreasing in stress, provided the damage
            rate does not fall with stress; for Norton creep with stress-modified ductility
            the condition is $n_1 <= 1 + m_1 \\/ n$, which all the public ductility data for
            Type 316H used here satisfy, and neglecting relaxation is then a bound. The rule
            carries over to a primary load, to a follow-up factor that varies in time, to
            dwells of different lengths and to separable strain hardening. It is not a
            theorem for a general hardening law with a rate-dependent ductility: there is a
            counterexample. With the public creep law for Type 316H, {scan["cases"]} cases
            showed no exception. Without hardening and without a primary load, the damage of
            a dwell grows at most in proportion to the follow-up factor
            ({n.name("proportional")}), which bounds the price of a conservative choice of
            $Z$.""",
            f"""All {statements} statements are machine-checked in Lean 4, and each numbered
            result is also proved in ordinary mathematics in this paper. Proofs, code, data
            and text are regenerated from one repository.""",
        ),
        text(
            "The first three conclusions, and the proportional bound of the fifth, were not",
            "found in the literature reviewed. The rest of the fifth confirms existing",
            "practice and gives its exact conditions. None of them changes R5, and none has",
            "been reviewed by someone with access to it.",
        ),
    ]


def _miss(row: dict) -> float:
    return abs(row["model_end_stress"] - row["measured_end_stress"])
