"""Appendix B: the numerical study and the comparison with published tests. It quantifies the
results of Section 3 and examines them outside the hypotheses of the theorems. Nothing in it is a
theorem. Every number is read from results.json."""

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
from tables import upper


def section(paper: Context) -> list:
    return [
        "## Appendix B. Numerical study and published tests {#app:study}",
        text(
            "In this appendix the results of @sec:claims are quantified and are examined outside",
            "the hypotheses of the theorems. All results given here are computed and not proved,",
            "and they do not constitute an assessment of any component.",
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
        "### B.1 Material data, numerical method and verification {#app:data}",
        text(
            "The creep law is the RCC-MR law [@rccmr] with the coefficients tabulated in",
            "[@coules2020; @coules2022], where they are attributed to the R66 handbook. At",
            "constant stress the creep strain is",
        ),
        tb.equation(
            "epsilon_c = a_1 t^(a_2) sigma^(a_3) quad (t <= t_p), quad quad "
            "epsilon_c = a_1 t_p^(a_2) sigma^(a_3) + a_4 sigma^(a_5) (t - t_p) quad (t > t_p)",
            label="eq:rccmr",
        ),
        text(
            "with $t_p$ the time at which the primary and secondary rates are equal. Under",
            "varying stress the law is applied with strain hardening: the creep rate is the",
            "larger of the secondary rate and the primary rate at the current creep strain. The",
            "primary constants were derived from data for Type 316L(N) steel and are valid",
            "up to 1 % strain [@wang2016]. The values are given in @tbl:material. Stress, creep",
            "strain and damage are integrated simultaneously by the LSODA method [@petzold1983]",
            "of SciPy [@virtanen2020] with a relative tolerance of $10^(-10)$. Primary creep is",
            "restarted at the start of each dwell unless stated otherwise.",
        ),
        tables.material(results),
        text(
            f"The numerical package has {paper.sources.tests} unit tests. A separate script,",
            "which shares no code with the package, evaluates every Lean statement at sample",
            f"parameters ({paper.sources.checks} checks). A failure of such a check would indicate",
            "that the Lean definitions differ from those in the text. For the full model the",
            "derivative @eq:sens, with the damage accumulated between the shelves in place of",
            "$d_c$ (derived in A.10), agrees with finite differences to",
            f"{identity * 1e6:.0f} parts in a million.",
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
        "### B.2 Damage bound and creep-rate band for the public creep law {#app:bound}",
        text(
            "In a numerical search for the creep rate that gives the greatest damage, the",
            f"relaxation ratio obtained in each of {len(search)} Norton dwells was within",
            f"{sig(search_gap * 1e6, 1)} parts in a million of $x^*$. In @tbl:bound the bound",
            "@eq:bound is compared with the damage computed for the public creep law, which is",
            "not covered by the theorems. At the lowest start stresses",
            f"({' and '.join(relaxation_wins)} MPa) the damage computed without relaxation for",
            "the mean creep law is lower than the bound, and is then the simpler estimate for that",
            "law.",
        ),
        tables.bound(results),
        text(
            "The ratio of the largest damage in the creep-rate band to the damage for the",
            "highest creep rate is given in @tbl:scatter. A creep rate below the highest one",
            f"gave the greatest damage in {len(slower_wins)} of the {len(base)} base cases. In",
            "each of these the stress relaxed under the mean creep law to at most",
            f"{upper(max(row['end_over_start_stress'] for row in slower_wins))} of its",
            "start value.",
            f"With the base curve, {100 * min(shares):.0f} to {100 * max(shares):.0f} % of the",
            "damage accumulates on the rate-dependent part of the ductility curve. The damage on",
            "the shelves does not contribute to the last term of @eq:sens",
            f"({n.name('clock')}(v)), which is the only term that reduces the damage as the",
            "creep rate increases.",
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
        "### B.3 Sensitivity to the ductility constants {#app:ductility}",
        text(
            "The ductility constants used in assessments are not public. Each constant of the",
            "base curve was varied with the others unchanged (@tbl:ductility): the rate exponent",
            f"from {min(values('rate exponent')):g} to {max(values('rate exponent')):g}, the",
            f"stress exponent up to {max(values('stress exponent')):g}, the strain rate at which",
            "the ductility leaves its lower shelf over four decades, the lower shelf from 0.9 to",
            "5 % and the upper shelf from 10 % to none. With the lower shelf the strain rate at",
            "which the ductility leaves it changes as well, because $C$ is unchanged. The",
            "published fits for one cast [@spindler2006] were also analysed (@tbl:castbq). In",
            f"all {len(variants)} variants the computed damage remained below @eq:bound and did",
            f"not decrease in any of {hours(steps)} increments of the follow-up factor. In every",
            "variant there were dwells in which a creep rate below the highest one gave the",
            f"greater damage, which is consistent with {n.name('conservative-law')}(i).",
            "Multiplication of the entire ductility curve by a factor divides every damage and",
            "both terms of @eq:bound by that factor, so that the ratios in these tables do not",
            "depend on its level. The stress-modified fit has no shelves. At 550 °C and low",
            "strain rates its ductility is far below any lower shelf, and only its $x^*$ and",
            "$kappa$ are therefore transferable.",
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
        "### B.4 Non-relaxing mean stress {#app:held}",
        text(
            "The constraint ratio $a = lambda sigma_h \\/ sigma_0$ at and above which the damage",
            "does not decrease with the creep rate is given in @tbl:constraint. The sensitivity",
            f"$lambda$ is {factor['spindler_rate_dependent']:.4g} for the constants recommended",
            "by Spindler where the ductility depends on strain rate,",
            f"{factor['spindler_rate_independent']:.4g} where it does not, and",
            f"{factor['rice_tracey']:.3g} for the void-growth factor of Rice and Tracey",
            "[@spindler2004]. The critical values are computed from @eq:heldcurve. The",
            "numerical solution of the dwell, which does not use the closed form, agrees with it",
            f"in {points} dwells. In these solutions the damage increased with every increase of",
            "the creep rate at 1.1 times the critical value, but not at 0.9 times.",
        ),
        text(
            "The effect differs considerably between the two sets of exponents. For the base",
            "exponents, a held mean stress of one third of the start stress",
            f"($a = {sig(third, 3)}$) gives",
            f'{sig(rate_third["curve"]["0.6"] / rate["peak"], 2)} times $kappa d_"ref"$ when',
            "the stress relaxes to 0.6 of its start value. The bound @eq:kappa is therefore",
            "exceeded at relaxation ratios within the range of the published tests. For the",
            "stress-modified exponents the ductility at a fixed strain rate increases steeply as",
            "the stress decreases, which offsets most of its decrease with the strain rate.",
            "Without the held stress the ductility during the dwell is proportional to",
            f"$sigma^({power(modified)})$, against $sigma^({power(rate)})$ for the base exponents.",
            "With one third held, the curve for the stress-modified exponents retains a local",
            f"maximum near $x = {sig(modified_third['turning_points'][0], 2)}$, with the value",
            f"{sig(modified_third['local_maximum'], 2)} against",
            f"$kappa = {sig(modified['peak'], 2)}$, and exceeds this value again only if the",
            "stress relaxes below",
            f"{upper(modified_third['passes_local_maximum_below'])} of its start value.",
            "These values are for Norton creep and a ductility without shelves.",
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
            "No parameter was fitted in these comparisons. The results for the",
            f"{count(len(fixed))} relaxation tests at fixed strain of [@wang2016] are given in",
            "@tbl:tests. The largest difference is for the test with a start stress of",
            f"{worst['start_stress']:g} MPa at {worst['temperature']} °C, for which the",
            f"calculated stress drop is {worst['start_stress'] - worst['model_end_stress']:.0f}",
            f"MPa and the measured one {worst['start_stress'] - worst['measured_end_stress']:.0f}",
            f"MPa. The results for the {count(len(rows))} tests with springs in series of",
            "[@wang2018] are given in @tbl:followup. All end-of-dwell stresses are predicted",
            f"within {math.ceil(max(map(abs, differences))):.0f} MPa, with a mean absolute",
            f"difference of {sum(map(abs, differences)) / len(rows):.1f} MPa. The differences",
            "are systematic: at low follow-up factors the relaxation is mostly overestimated,",
            "and in the three tests with $Z$ above 20 it is underestimated, by",
            f"{min(high):.0f} to {max(high):.0f} MPa. The calculated stress drop, which",
            f"determines the creep strain of the dwell, is {min(drops):.2f} to",
            f"{max(drops):.2f} times the measured one and is within 10 % of it in",
            f"{count(within_tenth)} of the {count(len(rows))} tests. The measured effect of",
            "elastic follow-up on the stress after 1000 h is overestimated by",
            f"{tables.follow_up_effect_excess(results)}.",
        ),
        text(
            "The second comparison has three limitations. First, the material was aged in the",
            "laboratory after service, and the creep law used here was not derived for this",
            f"material. Second, loading produced strains of {min(strains):.1f} to",
            f"{max(strains):.1f} %, mostly plastic, which are neglected in the model. Third, the",
            "authors of the tests fitted the RCC-MR law to forward creep tests on the same",
            "material and found that both of its hardening forms “overestimate the level of",
            "stress relaxation for almost all of the tests and durations” [@wang2018].",
            "The agreement obtained with a law that was not fitted may therefore be partly",
            "fortuitous.",
        ),
        tables.relaxation_tests(results),
        tables.follow_up_tests(results),
        text(
            f"For the {replot['tests']} creep-fatigue tests of [@spindler2006, Table 1], the",
            "Young's modulus is not stated in the source. With a modulus of",
            f"{cast['modulus'] / 1e3:.0f} GPa the published damage totals are reproduced to within",
            f"{upper(100 * replot['recompute_gap'], 1)} %, which verifies the transcription of",
            "the table. The tests cover start stresses of",
            f"{replot['stresses'][0]:.0f} to {replot['stresses'][1]:.0f} MPa, dwells of",
            "0.25 to 48 h and relaxation ratios of",
            f"{replot['ratios'][0]:.2f} to {replot['ratios'][1]:.2f}. For a small stress drop, a",
            "record with the fitted logarithmic constant $B'$ has the shape of Norton relaxation",
            "with $n = 1 + 1\\/B'$ (A.10). The implied exponents of @sec:tests are obtained from",
            "this relation. With the creep exponent of the cast and the same end-of-dwell stress,",
            f"the master curve gives {sig(1 / replot['over_paper'][1], 2)} to",
            f"{sig(1 / replot['over_paper'][0], 2)} times the calculated damage of these",
            "dwells.",
        ),
    ]
