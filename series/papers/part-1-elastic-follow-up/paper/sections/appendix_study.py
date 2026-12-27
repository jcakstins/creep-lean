"""Appendix B: the numerical study and the comparison with published tests, in brief. It
puts sizes on the results of Section 3 and tries them outside the hypotheses of the theorems.
Nothing in it is a theorem. Every number is read from results.json."""

from __future__ import annotations

import math

import tabard as tb
from paperkit import (
    Context,
    count,
    hours,
    number,
    sig,
    text,
)

import tables


def section(paper: Context) -> list:
    return [
        "## Appendix B. Numerical study and published tests {#app:study}",
        text(
            "This appendix puts sizes on the results of @sec:claims and tries them outside",
            "the hypotheses of the theorems. Nothing in it is a theorem, and it is not an",
            "assessment of any component.",
        ),
        *_data(paper),
        *_bound_and_scatter(paper),
        *_ductility(paper),
        *_held(paper),
        *_tests(paper),
    ]


def _data(paper: Context) -> list:
    results = paper.results
    identity = max(
        abs(row["identity"] / row["finite_difference"] - 1)
        for row in results["sensitivity_identity"]
    )
    return [
        "### B.1 Data, method and checks {#app:data}",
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
            "with $t_p$ the time at which the primary and secondary rates are equal. Under a",
            "varying stress it is applied with strain hardening: the creep rate is the larger",
            "of the secondary rate and the primary rate at the current creep strain. The",
            "primary constants were derived from data for Type 316L(N) steel and are valid",
            "up to 1 % strain [@wang2016]. @tbl:material gives the values. Stress, creep",
            "strain and damage are integrated together with the LSODA method [@petzold1983]",
            "of SciPy [@virtanen2020] at a relative tolerance of $10^(-10)$, with primary",
            "creep restarted at the start of each dwell unless stated.",
        ),
        tables.material(results),
        text(
            f"The package has {paper.sources.tests} unit tests. A separate script, which",
            "shares no code with it, evaluates every Lean statement at sample parameters",
            f"({paper.sources.checks} checks); a failure there would mean that the Lean",
            "definitions do not say what this text says. For the full model the derivative",
            "@eq:sens, with the damage accumulated between the shelves in place of $d_c$",
            "(derived in A.10),",
            f"agrees with finite differences to {identity * 1e6:.0f} parts in a million.",
        ),
    ]


def _bound_and_scatter(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    curve = results["master_curve"]
    search = curve["solver_search"]
    search_gap = max(
        abs(point["relaxation_ratio"] / curve["worst_relaxation_ratio"] - 1) for point in search
    )
    rows = tables.bound_rows(
        results, model="full law, primary creep restarted", follow_up=3.0, dwell=1500.0
    )
    relaxation_wins = [
        f"{row['start_stress']:g}" for row in rows if row["no_relaxation_damage"] < row["bound"]
    ]
    base = tables.scatter_rows(results, "primary creep restarted")
    slower_wins = [row for row in base if row["worst_over_fastest"] > 1 + 1e-9]
    shares = [row["rate_dependent_share"] for row in base]
    return [
        "### B.2 The bound and the creep-rate band with the public creep law {#app:bound}",
        text(
            "A numerical search for the creep rate that gives the most damage, in",
            f"{len(search)} Norton dwells, ended each time within",
            f"{sig(search_gap * 1e6, 1)} parts in a million of $x^*$. @tbl:bound compares",
            "@eq:bound with computed damage for the public creep law, which the theorems do",
            "not cover. At the lowest start stresses",
            f"({' and '.join(relaxation_wins)} MPa) neglecting relaxation with the mean creep",
            "law gives less than the bound, and is then the simpler choice.",
        ),
        tables.bound(results),
        text(
            "@tbl:scatter gives the largest damage in the creep-rate band over the damage",
            f"with the fastest law. A slower law was the worst in {len(slower_wins)} of the",
            f"{len(base)} base cases, and in each of them the mean law relaxed the stress to",
            f"at most {max(row['end_over_start_stress'] for row in slower_wins):.2f} of its",
            "start value. The effect is small with the base curve because only",
            f"{100 * min(shares):.0f} to {100 * max(shares):.0f} % of the damage accumulates",
            "on the rate-dependent part of the ductility curve; on the lower shelf",
            f"{n.name('clock')}(ii) applies.",
        ),
        tables.scatter(results),
    ]


def _ductility(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    variants = results["ductility_ranges"]["variants"]
    swept = [row for row in variants if not row["constant"].startswith("cast BQ")]
    steps = sum(row["follow_up_steps"] for row in variants)
    assert sum(row["decreasing_steps"] for row in variants) == 0, "the text says none fell"
    assert all(row["largest_worst_over_fastest"] > 1.0 for row in variants), "in every variant"

    def values(constant: str) -> list[float]:
        return [number(row["value"]) for row in swept if row["constant"] == constant]

    return [
        "### B.3 The ductility constants {#app:ductility}",
        text(
            "The ductility constants that assessments use are not public. Each constant of",
            "the base curve was varied on its own (@tbl:ductility): the rate exponent from",
            f"{min(values('rate exponent')):g} to {max(values('rate exponent')):g}, the",
            f"stress exponent up to {max(values('stress exponent')):g}, the strain rate at",
            "which the ductility leaves its lower shelf over four decades, the lower shelf",
            "from 0.9 to 5 % and the upper shelf from 10 % to none. The published fits for",
            "one cast [@spindler2006] were run as well (@tbl:castbq). In all",
            f"{len(variants)} variants the computed damage stayed below @eq:bound, it did not",
            f"fall in any of {hours(steps)} steps of the follow-up factor, and there were",
            "dwells in which a slower creep law gave more damage than the fastest, as",
            f"{n.name('conservative-law')}(i) leads one to expect. Multiplying the whole",
            "ductility curve by a factor divides every damage and both terms of @eq:bound by",
            "that factor, so the ratios in these tables do not depend on its level. The",
            "stress-modified fit has no shelves; at 550 °C and low strain rates its",
            "ductility falls far below any lower shelf, so only its $x^*$ and $kappa$ carry",
            "over.",
        ),
        tables.ductility_ranges(results),
        tables.published_fits(results),
    ]


def _held(paper: Context) -> list:
    results = paper.results
    study = results["constraint"]
    rate, modified = study["cases"]
    assert (rate["name"], modified["name"]) == ("rate", "stress_modified")
    factor = study["sensitivities"]
    points = sum(case["solver_points"] for case in study["cases"])
    assert max(case["largest_solver_gap"] for case in study["cases"]) < 1e-8, "solver agrees"
    for case in study["cases"]:
        rises = case["solver_rises_throughout"]
        assert rises["above_critical"] and rises["proved"], "the text says so"
        assert not rises["unconstrained"] and not rises["below_critical"], "the text says so"

    def row(case: dict, constraint: float) -> dict:
        return min(case["rows"], key=lambda r: abs(r["constraint"] - constraint))

    def power(case: dict) -> str:
        """The power of the stress with which the ductility changes along a dwell, @eq:held."""
        return sig(case["creep_exponent"] * case["rate_exponent"] - case["stress_exponent"], 2)

    third = factor["spindler_rate_dependent"] / 3  # the mean stress of a uniaxial stress, held
    rate_third, modified_third = row(rate, third), row(modified, third)
    return [
        "### B.4 A held mean stress {#app:held}",
        text(
            "@tbl:constraint gives the constraint ratio $a = lambda sigma_h \\/ sigma_0$",
            "from which a faster creep law never gives less damage. The sensitivity",
            f"$lambda$ is {factor['spindler_rate_dependent']:.4g} with the constants that",
            "Spindler recommends where the ductility depends on strain rate,",
            f"{factor['spindler_rate_independent']:.4g} where it does not, and",
            f"{factor['rice_tracey']:.3g} for the void-growth factor of Rice and Tracey",
            "[@spindler2004]. The critical values are computed from @eq:heldcurve. The",
            f"dwell solver, which does not use the closed form, agrees with it in {points}",
            "dwells, and with it every faster law gave more damage at 1.1 times the",
            "critical value and not at 0.9 times.",
        ),
        text(
            "The two sets of exponents respond very differently. For the base exponents, a",
            "held mean stress of one third of the start stress",
            f"($a = {sig(third, 3)}$) gives",
            f'{sig(rate_third["curve"]["0.6"] / rate["peak"], 2)} times $kappa d_"ref"$ when',
            "the stress relaxes to 0.6 of its start value, so the bound @eq:kappa fails at",
            "ordinary relaxation ratios. For the stress-modified exponents the ductility at a",
            "fixed strain rate rises steeply as the stress falls. This offsets most of its fall",
            "with the strain rate. Without the held stress the ductility of the dwell goes as",
            f"$sigma^({power(modified)})$, against $sigma^({power(rate)})$ for the base exponents.",
            "With one third held the curve of the stress-modified exponents still peaks near",
            f"$x = {sig(modified_third['turning_points'][0], 2)}$, at",
            f"{sig(modified_third['local_maximum'], 2)} against",
            f"$kappa = {sig(modified['peak'], 2)}$, and passes that peak again only when the",
            "stress has relaxed below",
            f"{sig(modified_third['passes_local_maximum_below'], 2)} of its start value.",
            "These numbers are for Norton creep without shelves.",
        ),
        tables.constraint_thresholds(results),
    ]


def _tests(paper: Context) -> list:
    results = paper.results
    fixed = results["relaxation_tests"]["rows"]
    study = results["follow_up_tests"]
    rows = study["rows"]
    differences = [row["model_end_stress"] - row["measured_end_stress"] for row in rows]
    high = [d for row, d in zip(rows, differences, strict=True) if row["follow_up"] > 20]
    drops = [tables.stress_drop_ratio(row) for row in rows]
    within_tenth = sum(abs(ratio - 1) <= 0.10 for ratio in drops)
    strains = [row["loading_strain_percent"] for row in rows]
    worst = max(fixed, key=lambda row: abs(row["model_end_stress"] - row["measured_end_stress"]))
    replot = tables.replot_summary(results)
    cast = results["creep_fatigue_replot"]
    return [
        "### B.5 Published relaxation and creep-fatigue tests {#app:tests}",
        text(
            "Nothing is fitted in these comparisons. @tbl:tests has the",
            f"{count(len(fixed))} relaxation tests at fixed strain of [@wang2016]. The one",
            f"that is missed started from {worst['start_stress']:g} MPa at",
            f"{worst['temperature']} °C: the model relaxes the stress by",
            f"{worst['start_stress'] - worst['model_end_stress']:.0f} MPa where the test",
            f"relaxed it by {worst['start_stress'] - worst['measured_end_stress']:.0f} MPa.",
            f"@tbl:followup has the {count(len(rows))} tests with springs in series of",
            "[@wang2018]. All are reproduced within",
            f"{math.ceil(max(map(abs, differences))):.0f} MPa, with a mean absolute",
            f"difference of {sum(map(abs, differences)) / len(rows):.1f} MPa. The signs are",
            "not random: at low follow-up the model mostly relaxes too much, and in the",
            f"three tests with $Z$ above 20 it relaxes too little, by {min(high):.0f} to",
            f"{max(high):.0f} MPa. The stress drop of the model, which sets the creep strain",
            f"of the dwell, is between {min(drops):.2f} and {max(drops):.2f} of the measured",
            f"one, and within 10 % of it in {count(within_tenth)} of the",
            f"{count(len(rows))} tests. The measured effect of follow-up on the stress",
            f"after 1000 h is overstated by {tables.follow_up_effect_excess(results)}.",
        ),
        text(
            "Three things limit the second comparison. The material was aged in the",
            "laboratory after service, and the creep law used here is not a law for that",
            f"material. Loading produced strains of {min(strains):.1f} to",
            f"{max(strains):.1f} %, mostly plastic, which the model ignores. And the authors",
            "of the tests, who fitted the RCC-MR law to forward-creep tests on the same",
            "material, found that both of its hardening forms “overestimate the level of",
            "stress relaxation for almost all of the tests and durations” [@wang2018].",
            "Agreement at this level with a law that was not fitted may be partly fortunate.",
        ),
        tables.relaxation_tests(results),
        tables.follow_up_tests(results),
        text(
            f"For the {replot['tests']} creep-fatigue tests of [@spindler2006, Table 1], the",
            "source does not state its Young's modulus. With",
            f"{cast['modulus'] / 1e3:.0f} GPa its damage totals are recomputed to within",
            f"{sig(100 * replot['recompute_gap'], 1)} %, which confirms that the table was",
            "read correctly. The tests cover start stresses of",
            f"{replot['stresses'][0]:.0f} to {replot['stresses'][1]:.0f} MPa, dwells of a",
            "quarter of an hour to 48 h and relaxation ratios of",
            f"{replot['ratios'][0]:.2f} to {replot['ratios'][1]:.2f}. For a small stress drop, a",
            "record with the fitted logarithmic constant $B'$ has the shape of Norton relaxation",
            "with $n = 1 + 1\\/B'$ (A.10), which is where the implied exponents of @sec:tests come",
            "from.",
            "With the cast's own creep exponent and the same end-of-dwell stress, the master",
            f"curve gives {sig(1 / replot['over_paper'][1], 2)} to",
            f"{sig(1 / replot['over_paper'][0], 2)} times the calculated damage of these",
            "dwells.",
        ),
    ]
