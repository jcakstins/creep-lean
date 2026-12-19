"""Section 1: the question, what is new here and on what evidence, what is known and used,
and what the paper leaves out."""

from __future__ import annotations

import math

from context import Context
from wording import bullets, count, sig, text


def section(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    statements = len(paper.sources.statements)
    variants = results["ductility_ranges"]["variants"]
    (cast_bq,) = (row for row in variants if row["constant"] == "cast BQ, stress-modified")
    cases = sum(row["cases"] for row in variants)
    assert not any(row["above_bound"] for row in variants), "the text says all were below"
    with_follow_up = results["follow_up_tests"]["rows"]
    tests = results["relaxation_tests"]["rows"] + with_follow_up
    misses = sorted(abs(row["model_end_stress"] - row["measured_end_stress"]) for row in tests)
    url = paper.sources.repository.url
    repository = (
        f"Everything is in one repository: {url}."
        if url
        else "Everything is in one repository, which is private while this draft is under review."
    )
    return [
        "## Introduction {#sec:intro}",
        text(
            "The UK's advanced gas-cooled reactors run with steel components in the creep",
            "range. Boiler components of Type 316H austenitic stainless steel have mean creep",
            "temperatures a little above 500 °C [@bradford2015], and their lifetime assessments",
            "follow the R5 procedure [@ainsworth2006; @r5]. In R5 Volume 2/3, creep-fatigue",
            "crack initiation is assessed cycle by cycle. Each cycle contains a dwell at high",
            "temperature, during which the stress at the assessed point relaxes and creep damage",
            "accumulates by ductility exhaustion [@spindler2007]. How fast the stress relaxes",
            "depends on how much of the surrounding structure unloads elastically into the",
            "creeping region, which R5 summarises in one number, the elastic follow-up factor",
            "$Z$: the creep strain accumulated divided by the elastic strain that the stress",
            "drop releases [@ainsworth2006]. With $Z = 1$ the total strain is fixed and the",
            "stress relaxes fastest. As $Z$ grows the stress relaxes more slowly.",
        ),
        text(
            "Two questions about such a dwell have the same form. The first is which follow-up",
            "factor is the conservative one. The guidance is to neglect relaxation, to take",
            "$Z = 3$, or to compute a value and round it up (@sec:background), and it rests on",
            "one claim: more follow-up never means less creep damage. The second is which",
            "creep rate is the conservative one. Creep rates scatter from cast to cast. A",
            "faster creep law relaxes the stress sooner but puts more creep strain into the",
            "dwell, and the ductility rises with creep strain rate and, in the stress-modified",
            "form, falls with stress, so it is not obvious which end of the scatter band gives",
            "the most damage. The first question has an accepted answer, which this paper",
            "states with its exact conditions and uses. The second has none that was found,",
            "and it is the subject of the new results.",
        ),
        text(
            "The dwell model is written as definitions in the Lean 4 proof assistant",
            f"[@demoura2021], using the Mathlib library [@mathlib2020], and {statements}",
            "statements about it are proved there, so the hypotheses on the page are exactly",
            "the ones used. Every result is also proved in ordinary mathematics, so that the",
            "paper can be checked without Lean.",
        ),
        "### What is new here",
        text(
            "Each item names its evidence. New means not found in the literature reviewed;",
            "@sec:limits says what that search covered.",
        ),
        bullets(
            f"""**The effect of creep rate splits into two terms** ({n.name("clock")}). A
            faster creep law runs through the same stress history sooner. For Norton creep
            the sensitivity of the damage to the creep coefficient is then the damage rate
            at the end of the dwell times its length, less the fraction $n_1$ of the damage,
            where $n_1$ is the rate exponent of the ductility. *Evidence:* proved in Lean
            and in @sec:new.""",
            f"""**A master curve.** For Norton creep the damage of a dwell is a reference
            damage, which contains no creep law, times one curve of the relaxation ratio
            ({n.name("master-curve")}). *Evidence:* proved in Lean and in @sec:new; the dwell
            solver reproduces the curve (@sec:curve).""",
            f"""**The most damaging creep rate.** The curve has a single maximum, at a ratio
            $x^*$ fixed by three exponents ({n.name("worst-case")}). The creep rate that
            gives the most damage is the one that relaxes the stress to $x^*$ of its start
            value, which in general is not the fastest. *Evidence:* proved in Lean and in
            @sec:new for Norton creep. With the published stress-modified exponents of one
            cast, $x^* = {sig(cast_bq["worst_relaxation_ratio"], 2)}$. In runs with the full
            creep law, which no theorem covers, the most damaging creep rate of the scatter
            band gave up to {sig(cast_bq["largest_worst_over_fastest"], 2)} times the damage
            of the fastest (@sec:ductility).""",
            f"""**A bound that needs no creep coefficient.** The maximum of the curve bounds
            the damage of the dwell whatever the creep coefficient ({n.name("shelves")}), and
            is below the lower-shelf estimate for short dwells. *Evidence:* proved in Lean
            and in @sec:new for Norton creep. For the full creep law the computed damage
            stayed below it in all {cases} cases of the study of the ductility constants
            (@sec:ductility), which is an observation and not a theorem.""",
            f"""**Where both stop.** They need the stress components to relax in proportion.
            If a mean stress is held in place while the equivalent stress relaxes, and the
            multiaxial ductility falls exponentially with the ratio of the two, the damage
            is unbounded in the creep coefficient, and from a constraint ratio of
            $1 + m_1 - n_1$ it rises with the creep coefficient throughout
            ({n.name("constraint")}). *Evidence:* proved in Lean and in @sec:constraint;
            the smaller critical ratio at which the turning point goes is numerical
            (@sec:held).""",
            f"""**What published tests do and do not test.** With nothing fitted, the
            relaxation equation with follow-up reproduces {len(misses) - 1} of
            {len(misses)} published relaxation tests on Type 316H within
            {math.ceil(misses[-2]):.0f} MPa, {count(len(with_follow_up))} of them with
            measured follow-up factors. No published test was found that measures the most
            damaging creep rate or the bound, and @sec:experiments says what such a test
            would vary. *Evidence:* comparison with published tests.""",
        ),
        "### What is known and used here",
        bullets(
            """Creep damage as ductility exhaustion, with a ductility that depends on strain
            rate and stress, is Spindler's method [@spindler2006; @spindler2007].""",
            """The relaxation equation with an elastic follow-up factor, its form with a
            primary load and the guidance on choosing $Z$ are R5 practice as described in
            published accounts [@ainsworth2006; @ainsworthkim2020; @bradfordholt2013].""",
            """The comparison principle for ordinary differential equations is classical
            [@walter1998].""",
            f"""That a larger follow-up factor gives a higher stress, more creep strain and
            more creep damage per dwell is established practice. It is stated here with its
            exact conditions ({n.name("follow-up")}, {n.name("direction")}), also for a
            primary load, a bounding cycle and separable strain hardening
            ({n.name("primary")}, {n.name("bounding-cycle")}, {n.name("hardening")}), with a
            counterexample for a general hardening law.""",
            f"""That the creep strain of a dwell is $Z$ times the stress drop over the
            modulus, and the lower-shelf estimate of dwell damage, are R5 relations
            [@ainsworth2006] ({n.name("basics")}, {n.name("stress-integral")}).""",
            f"""Two short consequences of these rules were not found stated in the
            literature reviewed, and are listed with them because each takes a few lines: damage
            per dwell grows at most in proportion to $Z$ ({n.name("proportional")}), and the
            two definitions of the follow-up factor differ by an explicit term
            ({n.name("conversion")}).""",
            """The creep law, the ductility curves and the test data are public and are
            cited where they are used (@sec:data, @sec:experiments).""",
        ),
        text(
            "@sec:model sets the scene: the background, the model and the supporting results",
            "in brief, with their full statements and proofs in Appendix A. @sec:new states",
            "and proves the new results. @sec:numerics puts sizes on them with public data",
            "for Type 316H steel and tests the cases that the theorems do not reach.",
            "@sec:experiments compares the model with published tests, and @sec:assessment",
            "gives what an assessor could do differently, the limits and the conclusions.",
        ),
        text(
            "The model is one material point under tensile stress at one temperature, for one",
            "dwell. The stress at the start of the dwell is an input, so cyclic plasticity and",
            "the evolution from cycle to cycle are outside it. So is carburisation, which is",
            "the subject of Parts II to IV of this series. R5 is proprietary and was not",
            "consulted,",
            "and neither were the RCC-MR code or the R66 materials handbook: every statement",
            "about them comes from the published sources cited, and @sec:limits lists what",
            "could not be checked for that reason. The proofs, the code and the text were",
            "generated by an AI model under the first author's direction; @sec:ai says how,",
            f"and how each part can be verified independently. {repository}",
        ),
    ]
