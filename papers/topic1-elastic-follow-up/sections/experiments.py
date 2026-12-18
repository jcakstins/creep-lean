"""Section 7: what published experiments say about the model and about each conclusion.

No experiment was done for this paper. The comparisons with relaxation tests are computed by
study.py and fit nothing; the other evidence is quoted from the sources cited.
"""

from __future__ import annotations

import math

import tables
from context import Context
from wording import count, hours, text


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


def _conclusions_tested(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    tests = results["relaxation_tests"]["rows"] + results["follow_up_tests"]["rows"]
    ratios = [row["measured_end_stress"] / row["start_stress"] for row in tests]
    base = results["master_curve"]["worst_relaxation_ratio"]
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
            "**The most damaging creep rate, and the bound**",
            f"({n.name('worst-case')}, {n.name('shelves')}). Not tested. No experiment was",
            "found that varies the creep rate alone and measures the damage of a dwell. The",
            f"measured relaxation ratios of the {len(tests)} tests above lie between",
            f"{min(ratios):.2f} and {max(ratios):.2f}. That range straddles the worst-case",
            f"ratio of the base data ({base:.2f}) and lies below that of the published",
            f"stress-modified exponents ({cast_bq['worst_relaxation_ratio']:.2f}), so dwells of",
            "this kind are where the answer matters. A test would hold specimens from casts",
            "of different creep strength at the same start stress and follow-up factor and",
            "compare their damage, by cavity counts or by cycles to failure.",
        ),
        text(
            "In short, the relaxation equation with follow-up is supported by",
            f"{len(tests)} tests to about {_largest_miss(results, exclude_worst=True):.0f} MPa,",
            "except at low stress, and the direction of every follow-up result is supported.",
            "The size of the damage effect, the worst-case creep rate and the bound are",
            "predictions of the model that have not been tested.",
        ),
    ]


def _largest_miss(results: dict, *, exclude_worst: bool) -> float:
    tests = results["relaxation_tests"]["rows"] + results["follow_up_tests"]["rows"]
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in tests)
    return math.ceil(misses[-2] if exclude_worst else misses[-1])
