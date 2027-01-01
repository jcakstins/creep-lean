"""Sections 4 to 6: comparison with published tests, implications for structural integrity
assessment, and limitations."""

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
        row["secondary_creep_only_end_stress"] - row["measured_end_stress"] for row in tests
    ]
    shares = [tables.secondary_share(row) for row in tests]
    cooler = [
        share for row, share in zip(tests, shares, strict=True) if row.get("temperature", 550) < 550
    ]
    hotter = [
        share
        for row, share in zip(tests, shares, strict=True)
        if row.get("temperature", 550) == 550
    ]
    assert len(cooler) == 5 and len(hotter) == 13, "the counts of the two sources"
    ratios = [row["measured_end_stress"] / row["start_stress"] for row in tests]
    replot = tables.replot_summary(results)
    assert replot["recorded_above_bound"] == 0, "the text says every point is below the bound"
    decrease = 1 - results["follow_up_long_dwells"]["public_law"]["worst"]["lowest_over_earlier"]
    assert 0 < decrease < 0.01, "the limitations say that the effect is below 1 %"
    cast = results["creep_fatigue_replot"]
    return [
        "## Comparison with published tests {#sec:tests}",
        text(
            "No experiments were performed for the present work. No published test was identified",
            "that measures one of the principal results: none varies the creep rate alone and",
            "measures the damage of a dwell. Four comparisons were possible, and the tables are",
            "given in Appendix B.",
        ),
        bullets(
            f"""**Relaxation equation.** With the public mean creep law and no fitted parameters,
            the model predicts the end-of-dwell stress of {len(misses) - 1} of
            {len(misses)} published relaxation tests on Type 316H steel within
            {math.ceil(misses[-2]):.0f} MPa, {count(len(with_follow_up))} of them with
            measured follow-up factors from
            {min(row["follow_up"] for row in with_follow_up):g} to
            {max(row["follow_up"] for row in with_follow_up):g} [@wang2016; @wang2018]. For one
            test with a low start stress the difference is {misses[-1]:.0f} MPa. Primary creep
            contributes to the measured relaxation: the Norton branch alone predicts
            {100 * min(cooler):.1f} to {100 * max(cooler):.0f} % of the measured stress drop in the
            {count(len(cooler))} tests at 475 and 500 °C and {100 * min(hotter):.0f} to
            {100 * max(hotter):.0f} % in the {count(len(hotter))} tests at 550 °C, and the end
            stress is then {min(norton_only):.0f} to {max(norton_only):.0f} MPa too high.
            {n.name("master-curve")} and {n.name("worst-case")} therefore describe these tests in
            form only.""",
            f"""**Measured relaxation ratios.** The relaxation ratios measured in these tests lie
            between {min(ratios):.2f} and {max(ratios):.2f}, on both sides of the $x^*$ of
            the base exponents. The distinction made in {n.name("conservative-law")} is
            therefore relevant to dwells of this kind.""",
            f"""**Creep-fatigue tests on one cast.** For {replot["tests"]} tests on cast BQ at 570
            °C [@spindler2006, Table 1], the dwell damage calculated from each recorded relaxation,
            divided by the reference damage, is below $kappa$ in every test. This is weak support.
            The start stress, the follow-up factor and the modulus cancel exactly in this ratio
            (A.10), so that the collapse of the points is not evidence for
            {n.name("master-curve")}. The records are close to logarithmic in time. Interpreted as
            Norton relaxation for a small stress drop, they imply exponents of
            {replot["implied"][0]:.0f} to {replot["implied"][1]:.0f}, against
            {cast["creep_exponent"]:g} from creep tests on the cast. Furthermore, the actual damage
            of a dwell can only be inferred from the cycles to failure, and the ratio to the
            reference damage inferred in this way varies by a factor of
            {sig(replot["spread_at_failure"], 2)} between the tests.""",
            """**Damage law.** For the same tests the total damage at failure was predicted with a
            geometric mean of 0.93 by the stress-modified ductility, 1.15 by a ductility that
            depends on strain rate alone and 4.9 by the time-fraction rule [@spindler2006]. The
            tests are on one cast. They therefore compare the fits and do not show how the damage
            of a dwell varies with the creep rate.""",
        ),
    ]


def _use(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Implications for structural integrity assessment {#sec:use}",
        text(
            "The following implications are derived from the model. They are not proposals to",
            "change the R5 procedure, which was not available for the present work. In each of",
            "them the follow-up factor is constant during a dwell.",
        ),
        steps(
            f"""**Selection of the bounding creep law.** The case of {n.name("conservative-law")}
            to which the ductility model belongs should be identified before a creep law is
            selected for a relaxation dwell.
            {paper.claim("law-on-a-shelf", see=n.name("clock"))}
            {paper.claim("law-in-transition", see=n.name("conservative-law"))} With a primary load
            this rule does not apply. In a computed case of Norton creep every creep rate of a
            scatter band relaxes the stress below $x^* sigma_0$, and the highest one gives the
            greatest damage. An assessment in which the creep rate is sampled covers these cases
            without modification.""",
            f"""**Screening bound.** {paper.claim("bound", see="@eq:bound")} The creep exponent is
            required. The bound is not sharp, and it improves on the lower-shelf estimate only for
            short dwells (@sec:bound).""",
            f"""**Constraint.** Below the surface, at a stress concentration or close to a weld,
            both the selection of the creep law and the screening bound require the history of the
            mean stress. {paper.claim("mean-stress", see=n.name("constraint"))}""",
            f"""**Follow-up factor.** {paper.claim("follow-up", see=n.name("direction"))}
            {paper.claim("strain-hardening", see=n.name("primary-hardening"))}
            {paper.claim("counterexample")} For the public creep law of Type 316H steel this effect
            was below 1 % in the cases computed (@sec:z).""",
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
        "## Limitations {#sec:limits}",
        bullets(
            f"""**Lower-shelf ductility at 550 °C.** The lower shelf has not been measured at
            this temperature. Creep ductility data for Type 316H steel at 550 °C exist only at very
            high stress, and the three-regime form is assumed there by analogy with 600 to 700 °C
            [@wen2016]. One estimate is a lower
            shelf of 0.9 % and an upper shelf of 13.6 %, for a ductility expressed as a function
            of stress and defined with an average creep rate [@quintero2016]. The base
            curve of the present work has {100 * base["lower_shelf"]:g} % and
            {100 * base["upper_shelf"]:g} %, read by eye from a public plot
            [@bradford23]. All values of damage given here, and the extent to which @eq:bound
            improves on the lower-shelf estimate, depend on the lower shelf. The ratios $x^*$ and
            $kappa$ do not.""",
            f"""**Ductility exponents.** The exponents are uncertain. Theory gives
            $n_1 = (n - 1) \\/ n$ and experiment approximately one half [@hales1994]. The values
            used here are 0.28 (the public plot), 0.33 (a fit for one cast) and 0.84 with
            $m_1 = 4.3$ (the stress-modified fit for that cast, whose rate exponent was set
            from theory) [@spindler2006]. Over these values $x^*$ varies from
            {sig(base["worst_relaxation_ratio"], 2)} to
            {sig(modified["worst_relaxation_ratio"], 2)}.""",
            f"""**Assignment of the ductility to strain rate with one constant for all casts.**
            {n.name("conservative-law")} shows that the interior maximum depends on this
            assumption, and that under Norton creep tests on one cast cannot verify it.""",
            f"""**Single Norton exponent.** One exponent is assumed over the entire relaxation.
            Published exponents vary with stress: 2.3 below and 7.5 above 1.035 times the proof
            stress, for the average creep rate at 550 °C [@quintero2016, Table 2], and a creep model
            for this steel over a wide range of stress has an exponent that depends on stress
            [@esposito2016]. Recorded relaxations imply exponents of {replot["implied"][0]:.0f} to
            {replot["implied"][1]:.0f} (@sec:tests), and primary creep, which the Norton law does
            not contain, contributes to the measured relaxation. For the public creep law,
            {n.name("master-curve")} does not hold,
            and the bounds of {n.name("worst-case")} and {n.name("shelves")} are supported by
            observations in numerical solutions only. The relaxation model is not validated at low
            stress: in the test with a start stress of {low_stress["start_stress"]:g} MPa its stress
            drop was {tables.stress_drop_ratio(low_stress):.1f} times the measured one.""",
            f"""**Single material point, dwell and temperature.** The start-of-dwell stress is an
            input. Cyclic plasticity and the variation from cycle to cycle are therefore outside the
            model, as are compressive dwells and a start stress below the primary stress.
            {n.name("constraint")} treats only the limiting case of a mean stress of which one part
            is held constant and the rest relaxes in proportion to the equivalent stress, for Norton
            creep without a primary load, with one follow-up factor for the dwell and with the
            stress dependence of the ductility evaluated at the equivalent stress and not, as public
            notes state for R5, at the maximum principal stress [@bradford31].""",
            f"""**Primary load in combination with strain hardening.** This combination is used in
            practice. {n.name("primary-hardening")} shows that a larger follow-up factor can then
            be non-conservative if the ductility depends on strain rate. For the public creep law
            the effect was below 1 % in the cases computed. This is computed and not proved
            (@sec:z), as are the values of the critical constraint in @sec:constraint.""",
            f"""**Existence of the dwell.** The existence of a dwell is proved for a creep law
            without strain hardening that is non-decreasing, locally Lipschitz and zero at zero
            stress ({n.name("basics")}), and is assumed for every other law.""",
            f"""**Ductility of a carburised layer.** In the tests analysed in [@cakstins2026c]
            the cracking of a carburised layer depended only weakly on creep rate. The tests do not
            isolate the effect of the creep rate, and they do not establish that the ductility of
            the layer is independent of it. If this ductility is a function of stress only, and if
            only the creep coefficient scatters, case (ii) of {n.name("conservative-law")} applies
            for Norton creep without a primary load, and the highest creep rate is the most
            damaging.""",
            """**Sources not consulted.** The R5 and R6 procedures, the R66 handbook and the
            RCC-MR code, the papers [@hales1983; @ainsworth1977b; @frederick1966], a later paper on
            the stress-modified method [@spindlerpayten2011] and conference proceedings with
            restricted access were not available. The search was performed by an AI model over
            openly accessible sources and the papers supplied by the author. The creep data
            prescribed by R5 for the relaxation calculation, and the ductility constants used in
            assessments, could not be verified.""",
            """**Review.** The author has read an earlier version of this draft but has not compared
            its results with the Lean statements. The paper has not been reviewed by an engineer
            who uses the procedure.""",
        ),
    ]
