"""Section 7: what published experiments say about the model and about each conclusion.

No experiment was done for this paper. The comparisons with relaxation tests and the replot of
published creep-fatigue tests are computed by study.py and fit nothing; the other evidence is
quoted from the sources cited.
"""

from __future__ import annotations

import math

import tabard as tb

import figures
import tables
from context import Context
from wording import count, hours, sig, text


def section(paper: Context) -> list:
    return [
        "## Link to experiments {#sec:experiments}",
        text(
            "The theorems are statements about a model. Whether the model describes steel is",
            "an experimental question. This section collects what published tests say about",
            "each part of the model and about each conclusion. No new experiment was done for",
            "this work, and the comparisons below fit nothing: the creep law is the public",
            "mean law of @sec:data.",
        ),
        *_fixed_strain(paper),
        *_with_follow_up(paper),
        *_replot(paper),
        *_conclusions_tested(paper),
    ]


def _fixed_strain(paper: Context) -> list:
    rows = paper.results["relaxation_tests"]["rows"]
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in rows)
    worst = max(rows, key=lambda row: abs(row["model_end_stress"] - row["measured_end_stress"]))
    norton_only = [
        row["secondary_creep_only_end_stress"] - row["measured_end_stress"] for row in rows
    ]
    return [
        "### Relaxation at fixed strain",
        text(
            f"Wang and co-authors report {count(len(rows))} relaxation tests on ex-service",
            "Type 316H held at constant strain, so with $Z = 1$ [@wang2016]. @tbl:tests",
            "compares the stress at the end of each with the dwell model.",
            f"{count(len(rows) - 1).capitalize()} of the {count(len(rows))} are reproduced",
            f"within {math.ceil(misses[-2]):.0f} MPa. The other, which started from",
            f"{worst['start_stress']:g} MPa at {worst['temperature']} °C, is missed by",
            f"{misses[-1]:.0f} MPa: the model relaxes the stress by",
            f"{worst['start_stress'] - worst['model_end_stress']:.0f} MPa where the test",
            f"relaxed it by {worst['start_stress'] - worst['measured_end_stress']:.0f} MPa.",
            "The model is therefore not validated at low stress, where its primary-creep term",
            "is extrapolated furthest. For scale, the forward-creep predictions of the same",
            "paper, with constants fitted to that material, lie “between error bounds of about",
            "25MPa and -23MPa” for time hardening and between “18MPa and about -40MPa” for",
            "strain hardening.",
        ),
        text(
            "The column for secondary creep alone shows that most of the measured relaxation",
            "is primary creep: with the Norton branch alone the model leaves the stress",
            f"{min(norton_only):.0f} to {max(norton_only):.0f} MPa too high. The theorems that",
            "assume Norton creep (@sec:new) therefore describe these tests in form only, and",
            "the numerical results for the full creep law are the relevant comparison.",
        ),
        tables.relaxation_tests(paper.results),
    ]


def _with_follow_up(paper: Context) -> list:
    n = paper.numbered
    study = paper.results["follow_up_tests"]
    rows = study["rows"]
    differences = [row["model_end_stress"] - row["measured_end_stress"] for row in rows]
    high = [d for row, d in zip(rows, differences, strict=True) if row["follow_up"] > 20]
    drops = [tables.stress_drop_ratio(row) for row in rows]
    within_tenth = sum(abs(ratio - 1) <= 0.10 for ratio in drops)
    shortfall = min(rows, key=tables.stress_drop_ratio)
    excess = max(rows, key=tables.stress_drop_ratio)
    effect = study["effect_at_1000_h"]["rows"]
    low_z, high_z = study["effect_at_1000_h"]["follow_ups"]
    strains = [row["loading_strain_percent"] for row in rows]

    def listed(values: list[float]) -> str:
        *first, last = (f"{value:.0f}" for value in values)
        return f"{', '.join(first)} and {last}"

    return [
        "### Relaxation with elastic follow-up",
        text(
            "The same group relaxed specimens of ex-service, laboratory-aged Type 316H at",
            "550 °C in series with springs, which gave measured follow-up factors from",
            f"{min(row['follow_up'] for row in rows):g} to",
            f"{max(row['follow_up'] for row in rows):g} [@wang2018]. @tbl:followup compares",
            f"the {count(len(rows))} tests with the dwell model at the measured factor. All",
            f"are reproduced within {math.ceil(max(map(abs, differences))):.0f} MPa, with a",
            f"mean absolute difference of {sum(map(abs, differences)) / len(rows):.1f} MPa,",
            f"over start stresses from {min(row['start_stress'] for row in rows):g} to",
            f"{max(row['start_stress'] for row in rows):g} MPa and durations from",
            f"{hours(min(row['hours'] for row in rows))} to",
            f"{hours(max(row['hours'] for row in rows))} h.",
            "The signs are not random. At low follow-up the model mostly relaxes too much,",
            "and in the three tests with $Z$ above 20 it relaxes too little, by",
            f"{min(high):.0f} to {max(high):.0f} MPa. The same paper gives the measured effect",
            f"of follow-up directly: after 1000 h the specimens with $Z = {high_z:g}$ held",
            f"about {listed([row['measured_difference'] for row in effect])} MPa more than",
            f"those with $Z = {low_z:g}$, from",
            f"{listed([row['start_stress'] for row in effect])} MPa. The model gives",
            f"{listed([row['model_difference'] for row in effect])} MPa. So the model has the",
            "direction and the size of the effect of follow-up on the remaining stress, and",
            f"overstates it by {tables.follow_up_effect_excess(paper.results)}.",
        ),
        text(
            "For damage the stress drop matters more than the stress, because the creep strain",
            "of the dwell is $Z$ times the stress drop over the modulus",
            f"({n.name('basics')}(iii)).",
            f"The stress drop of the model is between {min(drops):.2f} and {max(drops):.2f} of",
            f"the measured one, and within 10 % of it in {count(within_tenth)} of the",
            f"{count(len(rows))} tests. The largest shortfall is at",
            f"$Z = {shortfall['follow_up']:g}$",
            f"from {shortfall['start_stress']:g} MPa, where a small error in the stress is a",
            "large error in the stress drop. The largest excess is in the test of",
            f"{excess['hours']:g} h.",
        ),
        text(
            "Three things limit this comparison. The material was aged in the laboratory after",
            "service, and the creep law used here is not a law for that material. Loading",
            f"produced strains of {min(strains):.1f} to {max(strains):.1f} %, mostly plastic,",
            "which the model ignores. And the authors of the tests, who fitted the RCC-MR law",
            "to forward-creep tests on the same material, found that both of its hardening",
            "forms “overestimate the level of stress relaxation for almost all of the tests and",
            "durations” [@wang2018]. Agreement at this level with a law that was not fitted",
            "may therefore be partly fortunate.",
        ),
        tables.follow_up_tests(paper.results),
    ]


def _replot(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    study = results["creep_fatigue_replot"]
    replot = tables.replot_summary(results)
    assert replot["recorded_above_bound"] == 0, "the text says every point is below the bound"
    return [
        "### Published creep-fatigue tests on the master curve",
        text(
            "Published tests can be placed on the axes of",
            f"{n.name('master-curve')} without a new experiment.",
            f"Table 1 of [@spindler2006] lists, for {replot['tests']} creep-fatigue tests on",
            "Type 316H cast BQ at 570 °C, the stress at the start of the dwell, the dwell",
            "length, the follow-up factor, a fit to the relaxation recorded in one cycle, and",
            "the fatigue and creep damage at failure by the stress-modified method. The paper",
            f"does not state its Young's modulus. With {study['modulus'] / 1e3:.0f} GPa its",
            "totals are recomputed here to within",
            f"{sig(100 * replot['recompute_gap'], 1)} %, which confirms that the table was read",
            "correctly. Each test then gives two dwell damages: the one calculated from its",
            "recorded relaxation, and the one a dwell must have done if the test failed at a",
            "total damage of one. @fig:replot shows both, divided by the reference damage of",
            "the test, against the relaxation ratio.",
        ),
        tb.figure(
            figures.creep_fatigue_replot(results),
            caption=(
                f"The {replot['tests']} creep-fatigue tests of [@spindler2006] on cast BQ at "
                "570 °C. Filled: dwell damage calculated from each test's recorded relaxation "
                "with the published stress-modified ductility. Open: dwell damage implied by "
                "the cycles to failure, for failure at a total damage of one. Curves: the "
                f"master curve for the cast's creep exponent of {study['creep_exponent']:g} and "
                "for the median exponent that the recorded relaxation implies."
            ),
            label="fig:replot",
        ),
        text(
            "**Where the tests sit.** The tests cover start stresses of",
            f"{replot['stresses'][0]:.0f} to {replot['stresses'][1]:.0f} MPa and dwells of a",
            "quarter of an hour to 48 h, and their calculated damage per dwell spans a factor",
            f"of {sig(replot['spread_per_dwell'], 2)}. Divided by the reference damage it spans",
            f"a factor of {sig(replot['spread_recorded'], 2)}, in one band that rises with the",
            "relaxation ratio. This collapse is not evidence for the theorem, because it",
            "could not have failed: for a relaxation record of the fitted form, the division",
            "cancels the start stress, the follow-up factor, the modulus and the coefficient",
            "of the ductility exactly, and what remains depends only on the fitted constant",
            "$B'$ and the relaxation ratio. That is dimensional analysis.",
        ),
        text(
            "**What the records add.** The recorded relaxation is close to logarithmic in",
            "time. Norton creep with a large exponent $n$ relaxes as",
            "$x approx 1 - ln(1 + c t) \\/ (n - 1)$, so a record with the fitted constant",
            "$B'$ has the shape of Norton creep with $n = 1 + 1\\/B'$. These implied exponents",
            f"run from {replot['implied'][0]:.0f} to {replot['implied'][1]:.0f}, far above the",
            f"{study['creep_exponent']:g} that the source gives for the cast from creep tests;",
            "the records come from cycles near mid-life. With the implied exponent the",
            f"master curve is within {sig(100 * replot['implied_gap'], 2)} % of every point,",
            "which measures how good that approximation is. With the cast's creep exponent",
            "and the same end-of-dwell stress the curve gives",
            f"{sig(1 / replot['over_paper'][1], 2)} to {sig(1 / replot['over_paper'][0], 2)}",
            "times the calculated damage of these dwells. Every point is below the bound",
            f"$kappa$ of {n.name('worst-case')}. That is an observation: the bound is proved",
            "for Norton relaxation, not for these records.",
        ),
        text(
            "**What this does not test.** The filled points are calculated damage, so they",
            "say nothing about the damage law, and the ductility constants were fitted to",
            "these same tests. The damage that a dwell did can only be inferred from the",
            "cycles to failure, and on that measure the tests span a factor of",
            f"{sig(replot['spread_at_failure'], 2)}, with {replot['failure_above_bound']} of",
            f"{replot['tests']} above $kappa$. That is the scatter in total damage at failure",
            "that the source reports, expressed per dwell. It is too wide to confirm or",
            "refute a single curve, and it does not contradict the bound, which is on",
            "calculated damage with a mean ductility.",
        ),
    ]


def _conclusions_tested(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    tests = results["relaxation_tests"]["rows"] + results["follow_up_tests"]["rows"]
    ratios = [row["measured_end_stress"] / row["start_stress"] for row in tests]
    base = results["master_curve"]["worst_relaxation_ratio"]
    replot = tables.replot_summary(results)
    (cast_bq,) = (
        row
        for row in results["ductility_ranges"]["variants"]
        if row["constant"] == "cast BQ, stress-modified"
    )
    return [
        "### What the tests say about the conclusions",
        text(
            f"**The stress stays higher with more follow-up** ({n.name('follow-up')}(i),",
            f"{n.name('hardening')}(ii)). Supported, by the tests above and by creep-fatigue",
            "tests on Type 316H at 815 °C: in holds of 600 s the stress relaxed by 73.6 %,",
            "56.6 % and 41.9 % of its start value for follow-up factors of 1, 6 and 12",
            "[@wangornl2019].",
        ),
        text(
            "**The creep strain of a dwell is $Z$ times the stress drop over the modulus**",
            f"({n.name('basics')}(iii)). For a specimen in series with an elastic spring this",
            "is kinematics. The tests support the premise that $Z$ stays constant through the",
            "dwell: the measured paths of stress against strain “are approximately linear”",
            "[@wang2018].",
        ),
        text(
            f"**More follow-up gives more creep damage per dwell** ({n.name('direction')}).",
            "The direction is supported, and the size is not tested. At 815 °C the specimen",
            "with a factor of 12 failed after 180 cycles and those with 1 and 6 after 200,",
            "one test each [@wangornl2019]. Among 26 creep-fatigue tests on Type 316H at",
            "570 °C, those under diametral strain control with large strain ranges had an",
            "estimated factor of 1.33 [@spindler2006]. The tests on two other austenitic",
            "steels behind the stress-modified method include dwells controlled to factors",
            "of about 2 and 3.8 [@spindler2007]. No test was found that measures damage per",
            "dwell against $Z$ with everything else fixed.",
        ),
        text(
            "**The damage law.** Ductility exhaustion with a ductility that depends on strain",
            "rate and stress is the damage law with the best published agreement with",
            "creep-fatigue endurance for this steel. Over those 26 tests it predicted a total",
            "damage at failure with a geometric mean of 0.93 and a standard deviation of 0.20",
            "in the logarithm to base 10, against 1.15 and 0.31 for a ductility that depends",
            "on strain rate alone and 4.9 and 1.45 for the time-fraction rule [@spindler2006].",
            "The agreement is still a band: two standard deviations are a factor of 2.5 either",
            "way.",
        ),
        text(
            "**The master curve**",
            f"({n.name('master-curve')}). Not tested. The replot above places",
            f"{replot['tests']} creep-fatigue tests on its axes and shows that their",
            "recorded relaxation is close to logarithmic in time, unlike Norton creep with",
            "the cast's exponent, but their damage is calculated, and the damage inferred from failure",
            "scatters too widely to test a curve.",
        ),
        text(
            "**The most damaging creep rate, and the bound**",
            f"({n.name('worst-case')}, {n.name('shelves')}). Not tested. No experiment was",
            "found that varies the creep rate alone and measures the damage of a dwell. The",
            f"measured relaxation ratios of the {len(tests)} relaxation tests above lie",
            f"between {min(ratios):.2f} and {max(ratios):.2f}, and those of the",
            f"{replot['tests']} creep-fatigue tests between {replot['ratios'][0]:.2f} and",
            f"{replot['ratios'][1]:.2f}. The first range straddles the worst-case ratio of the",
            f"base data ({base:.2f}). All but {count(replot['above_worst'])} of the tests lie",
            "below that of the published stress-modified exponents",
            f"({cast_bq['worst_relaxation_ratio']:.2f}), which is the side on which slower",
            "creep gives more damage, so dwells of this kind are where the answer matters. A",
            "test would vary the dwell length or the follow-up factor at one strain range, so",
            "that the relaxation ratio changes and the fatigue damage does not, or would hold",
            "specimens from casts of different creep strength at the same start stress and",
            "follow-up factor, and compare their damage by cavity counts or by cycles to",
            "failure.",
        ),
        text(
            "In short, the relaxation equation with follow-up is supported by",
            f"{len(tests)} tests to about {_largest_miss(results, exclude_worst=True):.0f} MPa,",
            "except at low stress, and the direction of every follow-up result is supported.",
            "The size of the damage effect, the master curve, the worst-case creep rate and",
            "the bound are predictions of the model that have not been tested against",
            "measured damage.",
        ),
    ]


def _largest_miss(results: dict, *, exclude_worst: bool) -> float:
    tests = results["relaxation_tests"]["rows"] + results["follow_up_tests"]["rows"]
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in tests)
    return math.ceil(misses[-2] if exclude_worst else misses[-1])
