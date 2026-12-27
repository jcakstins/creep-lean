"""Sections 4 to 6: what published tests say about the claims, what the claims would change
in an assessment, and the limits of the work."""

from __future__ import annotations

import math

from paperkit import (
    Context,
    bullets,
    count,
    sig,
    steps,
    text,
)

import tables


def section(paper: Context) -> list:
    return [*_tests(paper), *_use(paper), *_limits(paper)]


def _tests(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    with_follow_up = results["follow_up_tests"]["rows"]
    fixed = results["relaxation_tests"]["rows"]
    tests = fixed + with_follow_up
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in tests)
    norton_only = [
        row["secondary_creep_only_end_stress"] - row["measured_end_stress"] for row in fixed
    ]
    ratios = [row["measured_end_stress"] / row["start_stress"] for row in tests]
    replot = tables.replot_summary(results)
    assert replot["recorded_above_bound"] == 0, "the text says every point is below the bound"
    cast = results["creep_fatigue_replot"]
    return [
        "## What published tests say {#sec:tests}",
        text(
            "No experiment was done for this work, and no published test was found that",
            "measures a lead claim: none varies the creep rate alone and measures the damage",
            "of a dwell. Three comparisons were possible; Appendix B has the tables.",
        ),
        bullets(
            f"""**The relaxation equation.** With the public mean creep law and nothing
            fitted, the model gives the end-of-dwell stress of {len(misses) - 1} of
            {len(misses)} published relaxation tests on Type 316H within
            {math.ceil(misses[-2]):.0f} MPa, {count(len(with_follow_up))} of them with
            measured follow-up factors from
            {min(row["follow_up"] for row in with_follow_up):g} to
            {max(row["follow_up"] for row in with_follow_up):g} [@wang2016; @wang2018]; one
            test from a low stress is missed by {misses[-1]:.0f} MPa. Most of the measured
            relaxation is primary creep: with the Norton branch alone the stress stays
            {min(norton_only):.0f} to {max(norton_only):.0f} MPa too high in the tests at
            fixed strain. {n.name("master-curve")} and {n.name("worst-case")} therefore
            describe these tests in form only.""",
            f"""**Where real dwells sit.** The measured relaxation ratios of those tests lie
            between {min(ratios):.2f} and {max(ratios):.2f}, on both sides of the $x^*$ of
            the base exponents, so the choice of {n.name("conservative-law")} matters for
            dwells of this kind.""",
            f"""**Creep-fatigue tests on one cast.** For {replot["tests"]} tests on cast BQ at 570
            °C [@spindler2006, Table 1], the dwell damage calculated from each recorded relaxation,
            over the reference damage, lies below $kappa$ in every test. This is weak support. The
            division cancels the start stress, the follow-up factor and the modulus exactly (A.10),
            so the collapse of the points is not evidence for {n.name("master-curve")}. The records
            are close to logarithmic in time: read as Norton relaxation, for a small stress drop,
            they imply exponents of {replot["implied"][0]:.0f} to {replot["implied"][1]:.0f},
            against {cast["creep_exponent"]:g} from creep tests on the cast. And the damage that a
            dwell did can only be inferred from the cycles to failure, which span a factor of
            {sig(replot["spread_at_failure"], 2)} on that measure.""",
            """**The damage law.** Over the same tests the total damage at failure was
            predicted with a geometric mean of 0.93 by the stress-modified ductility, 1.15
            by a ductility against strain rate alone and 4.9 by the time-fraction rule
            [@spindler2006]. The tests are on one cast, so they compare the fits and do
            not show how the damage of a dwell changes with the creep rate.""",
        ),
    ]


def _use(paper: Context) -> list:
    n = paper.numbered
    return [
        "## What the claims would change in an assessment {#sec:use}",
        text(
            "These are suggestions that follow from the model. None is a proposal to change",
            "R5, which was not consulted.",
        ),
        steps(
            f"""**The bounding creep law.** Before a bounding creep law is chosen for a relaxation
            dwell, see which case of {n.name("conservative-law")} the ductility model is in. On a
            shelf, or for a ductility that depends on stress only and does not rise with it, it is
            the fastest law of a band that scales one creep law. For a ductility assigned to strain
            rate in the transition region, the fastest law is bounding only if it leaves the stress
            at the end of the dwell above $x^* sigma_0$; otherwise the bounding law is the one that
            relaxes the stress to $x^* sigma_0$, or the slowest of the band. An assessment that
            samples the creep rate covers this without further action.""",
            """**A screening bound.** For Norton creep @eq:bound bounds the damage of a dwell
            before a creep coefficient is chosen. It needs the creep exponent. It is not tight, and
            it improves on the lower-shelf estimate only for short dwells (@sec:bound).""",
            f"""**Constraint.** Below the surface, at a stress concentration or close to a
            weld, both points need the history of the mean stress
            ({n.name("constraint")}).""",
        ),
    ]


def _limits(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    variants = {row["constant"]: row for row in results["ductility_ranges"]["variants"]}
    base, modified = variants["published curve"], variants["cast BQ, stress-modified"]
    replot = tables.replot_summary(results)
    low_stress = max(
        results["relaxation_tests"]["rows"],
        key=lambda row: abs(row["model_end_stress"] - row["measured_end_stress"]),
    )
    return [
        "## Limits {#sec:limits}",
        bullets(
            f"""**The lower shelf at 550 °C is not measured.** Creep ductility data for Type
            316H at 550 °C exist only at very high stress, and the three-regime shape is
            assumed there by analogy with 600 to 700 °C [@wen2016]. One estimate is a lower
            shelf of 0.9 % and an upper shelf of 13.6 %, for a ductility taken as a function
            of stress and defined with an average creep rate [@quintero2016]. The base
            curve of this paper has {100 * base["lower_shelf"]:g} % and
            {100 * base["upper_shelf"]:g} %, read by eye from a public plot
            [@bradford23]. Every size of damage quoted here, and how far @eq:bound improves
            on the lower-shelf estimate, depends on it. The ratios $x^*$ and $kappa$ do
            not.""",
            f"""**The ductility exponents are uncertain.** Theory gives
            $n_1 = (n - 1) \\/ n$ and experiment about one half [@hales1994]. This paper
            uses 0.28 (the public plot), 0.33 (a fit for one cast) and 0.84 with
            $m_1 = 4.3$ (the stress-modified fit for that cast, whose rate exponent was set
            from theory) [@spindler2006]. Across them $x^*$ moves from
            {sig(base["worst_relaxation_ratio"], 2)} to
            {sig(modified["worst_relaxation_ratio"], 2)}.""",
            f"""**The ductility is assigned to strain rate, with one constant for all
            casts.** {n.name("conservative-law")} shows that the interior maximum depends
            on this, and that the tests of one cast cannot check it.""",
            f"""**One Norton exponent over the whole relaxation.** Published exponents
            change with stress: 2.3 below and 7.5 above 1.035 times the proof stress, for
            the average creep rate at 550 °C [@quintero2016, Table 2], and a creep model
            for this steel over a wide range of stress has an exponent that depends on
            stress [@esposito2016]. Recorded relaxations imply exponents of
            {replot["implied"][0]:.0f} to {replot["implied"][1]:.0f} (@sec:tests), and
            primary creep carries most of the measured relaxation. For the public creep
            law, {n.name("master-curve")} to {n.name("shelves")} are observations in a
            solver, and the relaxation model is not validated at low stress: in the test
            from {low_stress["start_stress"]:g} MPa its stress drop was
            {tables.stress_drop_ratio(low_stress):.1f} times the measured one.""",
            f"""**One point, one dwell, one temperature.** The stress at the start of the
            dwell is an input, so cyclic plasticity and the change from cycle to cycle are
            outside the model, as are compressive dwells and a start stress below the
            primary stress. {n.name("constraint")} treats only the limit of a mean stress
            that is held, with the stress dependence of the ductility taken at the
            equivalent stress and not, as public notes say R5 does, at the maximum
            principal stress [@bradford31].""",
            f"""**A primary load together with strain hardening,** which is what practice
            uses. {n.name("primary-hardening")} shows that the follow-up rule can then fail
            if the ductility depends on strain rate.
            With the public creep law the effect was below 1 % in the cases computed. This is
            computed, not proved (@sec:z), as are the values of the critical constraint in
            @sec:constraint. That a dwell exists is proved for a creep law without strain
            hardening that is non-decreasing, locally Lipschitz and zero at zero stress
            ({n.name("basics")}), and assumed for every other law.""",
            """**An inconsistency within this series.** Part III finds the cracking of a
            carburised layer insensitive to strain rate. If so, the ductility of the layer
            is not a function of strain rate, case (ii) applies there, and the fastest
            creep law is the worst.""",
            """**Sources not read.** R5 and R6, the R66 handbook and the RCC-MR code; the
            papers [@hales1983; @ainsworth1977b; @frederick1966] and a later paper on the
            stress-modified method [@spindlerpayten2011]; conference proceedings behind a
            paywall. The search was made by an AI model over openly accessible sources and
            the papers that the author supplied. Which creep data R5 prescribes for
            the relaxation calculation, and the ductility constants that assessments use,
            could not be checked.""",
            """**Review.** The author has read the draft but has not compared its results with the
            Lean statements. No engineer who uses the procedure has reviewed it.""",
        ),
    ]
