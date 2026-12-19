"""Section 6: the numerical study. Sizes for the effects, and tests of the cases that the
theorems do not reach. Every number is read from results.json."""

from __future__ import annotations

import math

import tabard as tb

import figures
import tables
from context import Context
from sources import number
from wording import hours, percent_less, percent_more, sig, text


def section(paper: Context) -> list:
    return [
        "## Numerical study {#sec:numerics}",
        text(
            "The study uses mean properties of Type 316H steel at 550 °C taken from public",
            "documents. It puts sizes on the effects in the model and tests the cases that",
            "the theorems do not reach. It is not an assessment of any component.",
        ),
        *_data_and_method(paper),
        *_follow_up(paper),
        *_master_curve(paper),
        *_creep_rate(paper),
        *_ductility_constants(paper),
        *_held_mean_stress(paper),
        *_stepped_bar(paper),
    ]


def _data_and_method(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    gap = results["master_curve"]["largest_gap_from_curve"]
    identity = max(
        abs(row["identity"] / row["finite_difference"] - 1)
        for row in results["sensitivity_identity"]
    )
    return [
        "### Data, method and checks {#sec:data}",
        text(
            "The creep law is the RCC-MR law [@rccmr] with the coefficients tabulated by",
            "Coules and co-authors [@coules2020; @coules2022], who credit them to the R66",
            "handbook. At constant stress the creep strain is",
        ),
        tb.equation(
            "epsilon_c = a_1 t^(a_2) sigma^(a_3) quad (t <= t_p), quad quad "
            "epsilon_c = a_1 t_p^(a_2) sigma^(a_3) + a_4 sigma^(a_5) (t - t_p) quad (t > t_p)",
            label="eq:rccmr",
        ),
        text(
            "with the transition time $t_p$ at which the primary and secondary rates are",
            "equal. Under a varying stress the law is applied with strain hardening: the",
            "creep rate is the larger of the secondary rate $a_4 sigma^(a_5)$ and the primary",
            "rate at the current creep strain. Wang and co-authors tabulate the same primary",
            "constants and note that they were derived from data for Type 316L(N) steel and",
            "are valid up to 1 % strain [@wang2016]. @tbl:material gives the values. The",
            "ductility curve depends on strain rate only; @sec:ductility varies every one of",
            "its constants. The scatter of 0.3805 belongs to the creep law of the assessments",
            "it comes from and is used here only to set a plausible width for the band.",
        ),
        tables.material(results),
        text(
            "The dwell is @eq:floor with strain hardening, with both creep rates taken at the",
            "same creep strain. Stress, creep strain and damage are integrated together with",
            "the LSODA method [@petzold1983] of SciPy [@virtanen2020] at a relative tolerance",
            "of $10^(-10)$. Each dwell starts with primary creep restarted unless stated.",
        ),
        text(
            f"Three things guard the numbers. The package has {paper.sources.tests} unit",
            "tests, which compare the solver with @eq:norton, with the creep curve",
            "@eq:rccmr and with exact damage integrals. A separate script, which shares no",
            "code with the package, evaluates every Lean statement at sample parameters",
            f"({paper.sources.checks} checks); a failure there would mean that the Lean",
            "definitions do not say what this text says. The stored results are regenerated",
            "and compared to one part in a million by the repository's automated checks. Two",
            "identities tie the solver to the theorems: for Norton creep its results lie on",
            f"the master curve of {n.name('master-curve')} to within",
            f"{sig(gap * 1e9, 1)} parts in $10^9$, and for the full model the derivative",
            "@eq:sens, with the damage accumulated between the shelves in place of $d_c$,",
            f"agrees with finite differences to within {identity * 1e6:.0f} parts in a",
            "million.",
        ),
    ]


def _follow_up(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    follow_ups = [number(z) for z in results["follow_up_benefit"]["follow_ups"]]
    index = {z: follow_ups.index(z) for z in follow_ups}
    at_1500 = tables.benefit_rows(results, 1500.0)
    step = [row["damage"][index[5.0]] / row["damage"][index[3.0]] for row in at_1500]
    pure = [row["damage"][index[1.0]] / row["damage"][index[3.0]] for row in at_1500]
    none = [row["damage"][index[math.inf]] / row["damage"][index[3.0]] for row in at_1500]
    largest_finite_strain = max(
        row["creep_strain"][i]
        for row in at_1500
        for i, z in enumerate(follow_ups)
        if not math.isinf(z)
    )
    relaxation = {number(curve["follow_up"]): curve for curve in results["curves"]["relaxation"]}
    scan = results["follow_up_scan"]
    restarted = scan["proportional_growth"]["primary_creep_restarted"]
    carried = scan["proportional_growth"]["creep_strain_carried_in"]
    return [
        "### The size of the follow-up effect {#sec:fz}",
        text(
            "@fig:relax shows one dwell of 1500 h from 300 MPa with a primary stress of",
            f"{results['follow_up_benefit']['primary_stress']:g} MPa. With $Z = 1$ the",
            f"stress falls to {relaxation[1.0]['stress'][-1]:.0f} MPa, and with $Z = 10$ it is",
            f"still at {relaxation[10.0]['stress'][-1]:.0f} MPa. The damage of the dwell is",
            f"{sig(relaxation[1.0]['damage'][-1])} for $Z = 1$,",
            f"{sig(relaxation[3.0]['damage'][-1])} for $Z = 3$ and",
            f"{sig(relaxation[10.0]['damage'][-1])} for $Z = 10$.",
        ),
        tb.figure(
            figures.relaxation(results),
            caption=(
                "Stress (top) and accumulated creep damage (bottom) through a dwell of 1500 h "
                "from 300 MPa, for three elastic follow-up factors and for no relaxation. "
                "Mean Type 316H data at 550 °C, primary creep restarted. The time axis and "
                "the damage axis are logarithmic."
            ),
            label="fig:relax",
        ),
        text(
            "@tbl:benefit gives the damage per dwell for five start stresses, and",
            "@fig:follow shows it against $Z$. Raising $Z$ from 3 to 5 raises the damage per",
            f"dwell by {percent_more(min(step))} to {percent_more(max(step))} %. Pure",
            f"relaxation, $Z = 1$, gives {sig(min(pure), 2)} to {sig(max(pure), 2)} of the",
            f"damage at $Z = 3$. Neglecting relaxation costs a factor of {sig(min(none), 2)}",
            f"at the lowest start stress and {sig(max(none), 2)} at the highest. The",
            "follow-up factor is therefore a first-order input to the damage. For finite $Z$",
            f"the creep strain of the dwell is at most {sig(100 * largest_finite_strain, 2)} %,",
            "inside the stated validity of the creep law.",
        ),
        tables.benefit(results, 1500.0),
        tb.figure(
            figures.damage_against_follow_up(results),
            caption=(
                "Creep damage per dwell against the elastic follow-up factor, for four "
                "start-of-dwell stresses. Dwell of 1500 h, primary stress 60 MPa, mean Type "
                "316H data at 550 °C. Both axes are logarithmic."
            ),
            label="fig:follow",
        ),
        text(
            "**The combination that no theorem covers.** A primary load together with strain",
            "hardening, a two-branch creep law and a rate-dependent ductility is what",
            "practice uses, and no result of @sec:rules covers it. It was scanned over",
            f"{scan['cases']} cases: three stress exponents of the ductility (0, 1 and 2),",
            "four start stresses from 150 to 400 MPa, dwells of 500 and 10 000 h, primary",
            "stresses of 0, 60 and 100 MPa, primary creep restarted or 1 % creep strain",
            "carried in, and creep-rate factors of 0.17, 1 and 6. Each case was run at seven",
            "values of $Z$ from 1 to no relaxation. The damage was non-decreasing in $Z$ in",
            f"{scan['non_decreasing']} of the {scan['cases']} cases. That is evidence, not",
            "proof.",
        ),
        text(
            f"**{n.name('proportional')} outside its hypotheses.** The same scan tests",
            "whether damage grows at most in proportion to $Z$ when the creep law hardens.",
            f"With 1 % creep strain carried in it did in all {carried['cases']} cases. With",
            "primary creep restarted it did not: between successive values of $Z$ the damage",
            f"grew faster than $Z$ in {restarted['above_proportional']} of",
            f"{restarted['cases']} cases, by up to",
            f"{percent_more(restarted['largest_growth_over_proportional'])} %. The",
            "proportional bound is a theorem only without hardening and without a primary",
            "load.",
        ),
    ]


def _master_curve(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    study = results["master_curve"]
    worst, peak = study["worst_relaxation_ratio"], study["peak"]
    search = study["solver_search"]
    search_gap = max(abs(point["relaxation_ratio"] / worst - 1) for point in search)
    full = study["full_model_points"]
    highest_full = max(point["damage_over_reference"] for point in full)
    summary = study["bound"]["summary"]
    cases = sum(model["cases"] for model in summary.values())
    above = sum(model["above_bound"] for model in summary.values())
    closest = max(model["largest_damage_over_bound"] for model in summary.values())
    rows = tables.bound_rows(
        results, model="full law, primary creep restarted", follow_up=3.0, dwell=1500.0
    )
    (at_300,) = [row for row in rows if row["start_stress"] == 300.0]
    below_shelf = [row["bound"] / row["lower_shelf_estimate"] for row in rows]
    over_mean = [row["bound"] / row["mean_law_damage"] for row in rows]
    relaxation_wins = [
        f"{row['start_stress']:g}" for row in rows if row["no_relaxation_damage"] < row["bound"]
    ]
    return [
        "### The master curve and the bound {#sec:curve}",
        text(
            "@fig:master shows the master curve for the Type 316H exponents. The open",
            "circles are solver results for Norton creep with the unshelved ductility over",
            f"{len(study['norton_points'])} dwells: three follow-up factors, three start",
            "stresses, three dwell lengths and three creep rates. They lie on the curve, as",
            f"{n.name('master-curve')} says they must. A numerical search for the creep rate",
            f"that gives the most damage, in {len(search)} cases, ended each time at a",
            f"relaxation ratio within {sig(search_gap * 1e6, 1)} parts in a million of",
            f"$x^* = {sig(worst)}$. The grey points are the same dwells with the full creep",
            "law and the shelved ductility, which no theorem covers. All of them lie below",
            f"the curve, and the highest is at {sig(highest_full)} of the reference damage,",
            f"against the peak of {sig(peak)}.",
        ),
        tb.figure(
            figures.master_curve(results),
            caption=(
                "The master curve of dwell damage for n = 8.2, n₁ = 0.28 and m₁ = 0, with "
                "solver results for Norton creep (open circles, which the theorem covers) and "
                "for the full creep law with primary creep and a shelved ductility (grey "
                "points, which it does not). The dashed line is the curve for a ductility "
                "that does not depend on strain rate."
            ),
            label="fig:master",
        ),
        text(
            "@tbl:bound compares the bound @eq:bound with computed damage at $Z = 3$ and",
            "1500 h. The largest damage found over creep rates from 0.01 to 1000 times the",
            f"mean stayed below the bound in all {cases} cases examined, which cover Norton",
            "creep, the full law with primary creep restarted and the full law with 1 %",
            f"creep strain carried in ({above} above; the closest reached {sig(closest, 2)}",
            "of the bound). For the full law that is a numerical observation, not a theorem.",
        ),
        tables.bound(results),
        text(
            "The bound has a price and a limit, and @tbl:bound shows both. It is",
            f"{sig(min(over_mean), 2)} to {sig(max(over_mean), 2)} times the damage computed",
            "with the mean creep law, because it covers every creep rate. Against the",
            "lower-shelf estimate, which also needs no creep law, it is",
            f"{percent_less(max(below_shelf))} to {percent_less(min(below_shelf))} % lower in",
            f"this table ({percent_less(at_300['bound'] / at_300['lower_shelf_estimate'])} %",
            "at 300 MPa). At high start stress it is far below the damage without",
            "relaxation. At the lowest start stresses",
            f"({' and '.join(relaxation_wins)} MPa here) neglecting relaxation with the mean",
            "creep law gives less than the bound, and is then the simpler choice.",
        ),
    ]


def _creep_rate(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    variants = results["creep_scatter"]["variants"]
    base = variants["primary creep restarted"]
    carried = variants["creep strain carried in"]
    every_ratio = max(row["worst_over_fastest"] for rows in variants.values() for row in rows)
    slower_wins = [row for row in base if row["worst_over_fastest"] > 1 + 1e-9]
    (slow_curve,) = [
        curve
        for curve in results["curves"]["damage_against_creep_rate"]
        if (curve["start_stress"], curve["follow_up"]) == (400.0, 1.0)
    ]
    slow_mean = slow_curve["damage"][slow_curve["creep_rate_factor"].index(1.0)]
    shares = [row["rate_dependent_share"] for row in base]
    factors = results["creep_scatter"]["creep_rate_factors"]
    return [
        "### Scatter in creep rate {#sec:fa}",
        text(
            f"The creep law was multiplied by factors from {factors[0]:g} to {factors[-1]:g}",
            "and the damage per dwell found for each. @tbl:scatter gives the largest damage",
            "in the band divided by the damage with the fastest creep. For $Z = 3$ the",
            f"fastest creep is within {percent_more(tables.largest_ratio(base, follow_up=3.0))} %",
            "of the worst case at every stress. For $Z = 1$ the ratio reaches",
            f"{tables.largest_ratio(base, follow_up=1.0):.2f} at 400 MPa: there the worst",
            "case is a slower creep law. @fig:rate shows why. For $Z = 3$ the damage rises",
            "with the creep rate over the band. For $Z = 1$ from 400 MPa it falls, and the",
            "fastest law of the range plotted gives",
            f"{percent_less(slow_curve['damage'][-1] / slow_mean)} % less damage than the",
            "mean law.",
        ),
        tb.figure(
            figures.damage_against_creep_rate(results),
            caption=(
                "Creep damage per dwell against the factor applied to the creep rate, divided "
                "by the damage with the mean creep law. Dwell of 1500 h, no primary load, "
                "primary creep restarted. With pure relaxation from a high stress (blue) "
                "slower creep gives more damage; for Z = 3 (grey) faster creep does."
            ),
            label="fig:rate",
        ),
        tables.scatter(results),
        text(
            f"This is the behaviour that {n.name('worst-case')} describes for Norton creep.",
            f"A slower law was the worst case in {len(slower_wins)} of the {len(base)} base",
            "cases, and in each of them the mean creep law relaxed the stress to at most",
            f"{max(row['end_over_start_stress'] for row in slower_wins):.2f} of its start",
            "value. The effect is small with these data because much of the damage",
            "accumulates on the lower shelf of the ductility, where",
            f"{n.name('clock')}(ii) says that faster creep can only add damage: between",
            f"{100 * min(shares):.0f} and {100 * max(shares):.0f} % of the damage accumulates",
            "on the rate-dependent part of the curve. With 1 % creep strain carried in, the",
            f"ratio is at most {tables.largest_ratio(carried, follow_up=1.0):.2f}. Moving the",
            "knee of the ductility curve to lower strain rates, or removing the shelves,",
            f"raises the largest ratio to {every_ratio:.2f}.",
        ),
    ]


def _ductility_constants(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    study = results["ductility_ranges"]
    variants = study["variants"]
    by_name = {row["constant"]: row for row in variants}
    swept = [row for row in variants if not row["constant"].startswith("cast BQ")]
    steps = sum(row["follow_up_steps"] for row in variants)
    decreasing = sum(row["decreasing_steps"] for row in variants)
    cases = sum(row["cases"] for row in variants)
    above = sum(row["above_bound"] for row in variants)
    closest = max(row["largest_damage_over_bound"] for row in variants)
    slower_worse = sum(row["largest_worst_over_fastest"] > 1.0 for row in variants)
    assert slower_worse == len(variants), "the text says a slower law was worse in every variant"
    improvement = [row["smallest_bound_over_lower_shelf_estimate"] for row in swept]
    useful = [row["longest_useful_dwell"] for row in swept]
    over_fastest = [row["largest_worst_over_fastest"] for row in swept]

    def values(constant: str) -> list[float]:
        return [number(row["value"]) for row in swept if row["constant"] == constant]

    rate_only = by_name["cast BQ, rate only"]
    stress_modified = by_name["cast BQ, stress-modified"]
    shelved = by_name["cast BQ, stress-modified, shelved"]
    return [
        "### Sensitivity to the ductility constants {#sec:ductility}",
        text(
            "The ductility constants that assessments use for Type 316H are not public. Two",
            "public sources are used here: the curve read from a plot, which is the base case,",
            "and the published fits for one cast [@spindler2006]. Which conclusions depend on",
            "the constants can be said exactly. The direction of the follow-up effect depends",
            f"only on the exponents, through $n_1 <= 1 + m_1 \\/ n$ ({n.name('direction')}).",
            "The worst-case relaxation ratio $x^*$ and the peak $kappa$ depend only on $n$,",
            f"$n_1$ and $m_1$ ({n.name('worst-case')}); @fig:exponents shows them. The level of",
            "the curve and its shelves set the size of the damage. Multiplying the whole",
            "ductility curve by a factor divides every damage, and both terms of @eq:bound,",
            "by that factor, so no conclusion about ratios depends on the level.",
        ),
        tb.figure(
            figures.exponent_map(results),
            caption=(
                "The worst-case relaxation ratio x* (left) and the peak κ of the master curve "
                "(right) against the rate exponent n₁ of the ductility, for three creep "
                "exponents with m₁ = 0 and, dashed, for n = 8.2 with m₁ = 1."
            ),
            label="fig:exponents",
        ),
        text(
            "For the full creep law, which the theorems do not cover, each constant of the",
            "base curve was varied on its own over a wide range (@tbl:ductility): the rate",
            f"exponent from {min(values('rate exponent')):g} to",
            f"{max(values('rate exponent')):g}, the stress exponent up to",
            f"{max(values('stress exponent')):g}, the knee rate over four decades, the lower",
            "shelf from 0.9 to 5 % and the upper shelf from 10 % to none. The published fits",
            f"were run as well (@tbl:castbq). In all {len(variants)} variants the three",
            "conclusions held. The damage did not fall in any of",
            f"{hours(steps)} steps of the follow-up factor ({decreasing} decreases). The",
            "largest damage over all creep rates stayed below @eq:bound in all",
            f"{cases} cases ({above} above; the closest reached {sig(closest, 2)} of the",
            "bound). And in each variant there were dwells in which a slower creep law gave",
            "more damage than the fastest.",
        ),
        text(
            "What the constants change is the size of two effects. Over the variants of the",
            f"base curve, the bound is between {sig(min(improvement), 2)} and",
            f"{sig(max(improvement), 2)} of the lower-shelf estimate at best, and at $Z = 3$",
            "and 300 MPa it improves on that estimate for dwells shorter than",
            f"{hours(float(sig(min(useful), 2)))} to {hours(float(sig(max(useful), 2)))} h.",
            "The most damaging creep rate of the band gives between",
            f"{percent_more(min(over_fastest))} and {percent_more(max(over_fastest))} % more",
            "damage than the fastest. A ductility that falls with stress ($m_1 > 0$), a low",
            "lower shelf or a low knee rate make both effects larger.",
        ),
        tables.ductility_ranges(results),
        text(
            "The published fits for cast BQ behave very differently from each other",
            "(@tbl:castbq). The fit against strain rate alone has a lower shelf of 6.0 % and",
            "leaves it only at high strain rates, so most of a dwell is spent on the shelf:",
            "the bound improves on the lower-shelf estimate only for dwells shorter than",
            f"{hours(float(sig(rate_only['longest_useful_dwell'], 2)))} h, and the most",
            "damaging creep rate of the band gives",
            f"{percent_more(rate_only['largest_worst_over_fastest'])} % more damage than the",
            "fastest. The stress-modified fit has a rate exponent of 0.84 and a stress",
            "exponent of 4.3, for which",
            f"$x^* = {sig(stress_modified['worst_relaxation_ratio'], 2)}$:",
            "the damage rate then depends weakly on creep rate and strongly on stress, and",
            "the creep law that gives the most damage is one slow enough to leave the stress",
            "almost unrelaxed. In the runs with the full creep law the most damaging creep",
            f"rate of the band gave up to {sig(stress_modified['largest_worst_over_fastest'], 2)}",
            "times the damage of the fastest. That fit has no shelves, and at 550 °C and low",
            "strain rates its ductility falls far below any lower shelf, so only its ratios",
            "are meaningful. With the shelves of the first fit added the factor is",
            f"{sig(shelved['largest_worst_over_fastest'], 2)}. The published exponents",
            "therefore put Type 316H well inside the range where the fastest creep law is not",
            "the bounding one, and how much that matters depends on the lower shelf.",
        ),
        tables.published_fits(results),
    ]


def _held_mean_stress(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    study = results["constraint"]
    rate, modified = study["cases"]
    assert (rate["name"], modified["name"]) == ("rate", "stress_modified")
    factor = study["sensitivities"]
    gap = max(case["largest_solver_gap"] for case in study["cases"])
    assert gap < 1e-8, "the text says the solver agrees with the closed form"
    whole = study["principal_stress_variant"][-1]  # a uniaxial stress, all its mean stress held
    at_equivalent = whole["turning_points_equivalent_stress"]
    at_principal = whole["turning_points_principal_stress"]
    assert len(at_equivalent) == len(at_principal) == 2, "the text names a maximum and a minimum"
    points = sum(case["solver_points"] for case in study["cases"])
    for case in study["cases"]:
        rises = case["solver_rises_throughout"]
        assert rises["above_critical"] and rises["proved"], "the text says so"
        assert not rises["unconstrained"] and not rises["below_critical"], "the text says so"

    def row(case: dict, constraint: float) -> dict:
        return min(case["rows"], key=lambda r: abs(r["constraint"] - constraint))

    third = factor["spindler_rate_dependent"] / 3  # the mean stress of a uniaxial stress, held
    rate_third, modified_third = row(rate, third), row(modified, third)
    modified_two_thirds = row(modified, 2 * third)
    return [
        "### A held mean stress {#sec:held}",
        text(
            f"{n.name('constraint')} needs one more number, the constraint ratio",
            "$a = lambda sigma_h \\/ sigma_0$. The sensitivity $lambda$ of the multiaxial",
            "ductility factor is",
            f"{factor['spindler_rate_dependent']:.4g} with the constants that Spindler",
            "recommends where the ductility depends on strain rate,",
            f"{factor['spindler_rate_independent']:.4g} with those for a ductility that does",
            f"not, and {factor['rice_tracey']:.3g} for the void-growth factor of Rice and",
            "Tracey [@spindler2004]. For scale, the mean stress of a uniaxial stress is one",
            "third of its equivalent stress, and that of an equal-biaxial stress two thirds.",
            "@fig:held shows the curve $Phi_a$ of @eq:heldcurve for the two sets of ductility",
            "exponents used in this paper. The dwell solver, which integrates @eq:held in",
            f"time and knows nothing of the closed form, agrees with it in all {points}",
            "dwells tried.",
        ),
        tb.figure(
            figures.constrained_curves(results),
            caption=(
                "Dwell damage over reference damage with a held mean stress, for rising "
                "constraint ratios a (λ times the held mean stress over the start stress). "
                "Left: the base ductility curve, which depends "
                "on strain rate only. Right: the published stress-modified exponents of "
                "cast BQ. Dashed: the peak κ of the curve without constraint, which bounds "
                "it. The reference damage contains the ductility as lowered at the start "
                "of the dwell."
            ),
            label="fig:held",
        ),
        text(
            "The two ductility forms respond very differently (@tbl:constraint). For the",
            "base curve the turning point is gone from",
            f"$a = {sig(rate['critical_constraint'], 2)}$, which with Spindler's",
            "rate-dependent constants is a held mean stress of",
            f"{100 * rate['held_mean_stress']['spindler_rate_dependent']['critical']:.0f} %",
            "of the start stress; the theorem guarantees it from",
            f"$a = {sig(rate['proved_constraint'], 2)}$. So for a ductility that depends on",
            "strain rate only, a small held mean stress is enough to make the fastest creep",
            "law the worst case again. If a mean stress of one third of the start stress is",
            f"held ($a = {sig(third, 3)}$), the damage is",
            f'{sig(rate_third["curve"]["0.6"] / rate["peak"], 2)} times $kappa d_"ref"$ when',
            "the stress relaxes to 0.6 of its start value and",
            f"{sig(rate_third['curve']['0.4'] / rate['peak'], 2)} times when it relaxes to",
            "0.4, so the bound @eq:kappa fails at ordinary relaxation ratios.",
        ),
        text(
            "The stress-modified exponents are far less sensitive, because that ductility",
            "rises steeply as the stress falls, which works against the falling multiaxial",
            "factor. The turning point survives up to",
            f"$a = {sig(modified['critical_constraint'], 2)}$, a held mean stress of",
            f"{sig(modified['held_mean_stress']['spindler_rate_dependent']['critical'], 2)}",
            "of the start stress, which is more than a uniaxial or an equal-biaxial stress",
            "has. With one third held, the curve still peaks near",
            f"$x = {sig(modified_third['turning_points'][0], 2)}$, at",
            f"{sig(modified_third['local_maximum'], 2)} against",
            f"$kappa = {sig(modified['peak'], 2)}$ without constraint, and passes that peak",
            "again only when the stress has relaxed below",
            f"{sig(modified_third['passes_local_maximum_below'], 2)} of its start value;",
            "with two thirds held, below",
            f"{sig(modified_two_thirds['passes_local_maximum_below'], 2)}. For these",
            f"exponents the worst case of {n.name('worst-case')} is therefore robust to a",
            "held mean stress of ordinary size, and the bound holds with a slightly larger",
            "constant provided the stress does not relax that far.",
        ),
        text(
            "One assumption matters for this second case. The theorem takes the stress",
            "dependence of the ductility at the equivalent stress. Public notes say that R5",
            "takes it at the maximum principal stress (@sec:model), which a held mean stress",
            "keeps from relaxing, so the ductility rises less as the dwell goes on. In a",
            "numerical trial with that convention, for a uniaxial stress whose whole mean",
            "stress is held, the turning point remained, at",
            f"$x = {sig(at_principal[0], 2)}$ against {sig(at_equivalent[0], 2)}, but the",
            "local minimum, below which the damage climbs again, moved from",
            f"$x = {sig(at_equivalent[1], 2)}$ up to {sig(at_principal[1], 2)}. No theorem",
            "covers that convention.",
        ),
        tables.constraint_thresholds(results),
        text(
            "The critical values are numerical. As a check that does not use the closed",
            "form, the dwell solver was run for creep coefficients that relax the stress to",
            "between 97 % and 10 % of its start value: for both sets of exponents every",
            "faster creep law gave more damage at 1.1 times the critical value and at the",
            "proved value, and not at 0.9 times the critical value or without constraint.",
            "These numbers are for Norton creep without shelves. Primary creep, a primary",
            "load and a mean stress that relaxes in part were not studied.",
        ),
    ]


def _stepped_bar(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    bar = results["stepped_bar"]
    agreement = max(
        abs(row["bar_damage_elastic_shank"] / row["dwell_model_damage"] - 1) for row in bar
    )
    assert agreement < 1e-8, "the text says the two agree to eight significant figures"
    drop = [1 - row["bar_damage_creeping_shank"] / row["dwell_model_damage"] for row in bar]
    return [
        "### Where a follow-up factor comes from {#sec:bar}",
        text(
            "The dwell model takes $Z$ as given. Consider a bar with a gauge length of",
            "10 mm in series with a shank of twice the cross-section, pulled until the gauge",
            "stress is 300 MPa and then held at fixed overall length for 1500 h. If the",
            "shank is elastic, the follow-up factor seen by the gauge is the elastic",
            "compliance of the whole bar divided by that of the gauge, and the dwell model",
            "with that factor reproduces the bar to eight significant figures (@tbl:bar). If",
            "the shank is made of the same steel it creeps too, at half the stress, and the",
            "factor that the gauge sees is the elastic value divided by",
            "$1 + L_s dot(epsilon)_s \\/ (L_g dot(epsilon)_g)$, with $L$ the lengths and",
            "$dot(epsilon)$ the creep rates of shank and gauge. It is never above the elastic",
            f"value, and the damage in the gauge is {100 * min(drop):.0f} to",
            f"{100 * max(drop):.0f} % lower than the dwell model with the elastic factor",
            "gives. A follow-up factor taken from elastic compliances is therefore an upper",
            "bound when the rest of the structure creeps as well. For a creep law without",
            f"hardening that follows from {n.name('follow-up')}(ii); for the hardening law",
            "used here it is a numerical observation.",
        ),
        tables.stepped_bar(results),
    ]
