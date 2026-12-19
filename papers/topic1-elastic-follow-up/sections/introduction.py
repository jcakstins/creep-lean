"""Section 1: the question, what the paper adds in two tiers, and what it leaves out."""

from __future__ import annotations

from context import Context
from wording import bullets, count, text


def section(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    statements = len(paper.sources.statements)
    variants = len(results["ductility_ranges"]["variants"]) - 1  # all but the base curve
    plain_tests = len(results["relaxation_tests"]["rows"])
    follow_up_tests = len(results["follow_up_tests"]["rows"])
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
            "accumulates by ductility exhaustion [@spindler2007].",
        ),
        text(
            "How fast the stress relaxes depends on how much of the surrounding structure",
            "unloads elastically into the creeping region. R5 summarises this in one number, the",
            "elastic follow-up factor $Z$: the creep strain accumulated divided by the elastic",
            "strain that the stress drop releases [@ainsworth2006]. With $Z = 1$ the total",
            "strain is fixed and the stress relaxes fastest. As $Z$ grows the stress relaxes",
            "more slowly. The guidance on choosing $Z$ is to neglect relaxation, to take",
            "$Z = 3$, or to compute a value and round it up (@sec:background). All of it rests",
            "on one claim: more follow-up never means less creep damage.",
        ),
        text(
            "For Norton creep and a constant ductility the claim is easy to accept. The",
            "procedure as used is less simple. The ductility rises with creep strain rate and,",
            "in the stress-modified form, falls with stress, so a slower relaxation changes the",
            "denominator of the damage rate as well as the numerator. A primary load changes",
            "the relaxation equation. The creep law hardens with strain. And creep rates",
            "scatter from cast to cast, which raises a second question of the same kind. A",
            "faster creep law relaxes the stress sooner but puts more creep strain into the",
            "dwell, so it is not obvious which end of the scatter band is the conservative one.",
        ),
        text(
            "This paper writes the dwell model as definitions in the Lean 4 proof assistant",
            f"[@demoura2021], using the Mathlib library [@mathlib2020], and proves {statements}",
            "statements about it. A proof assistant checks every step of a proof against a",
            "small set of axioms, so the hypotheses on the page are exactly the ones used. That",
            "matters here because the content is in the hypotheses: which creep laws, which",
            "ductility laws, which loading. Each result is also proved in ordinary mathematics,",
            "with the core of the argument beside the statement and the full proof in",
            "Appendix A, so that the paper can be checked without Lean.",
        ),
        "The paper adds knowledge of two kinds, and keeps them apart.",
        text(
            "**Proofs of rules that assessments already rely on** (@sec:rules). The rules are",
            "established practice. What is new is a proof of each, with its exact conditions.",
        ),
        bullets(
            f"""Creep strain and creep damage per dwell do not fall as $Z$ rises, for any creep
            law that is non-decreasing in stress, provided the damage rate does not fall with
            stress ({n.name("follow-up")}, {n.name("direction")}). For Norton creep with
            stress-modified ductility the proviso is exactly $n_1 <= 1 + m_1 \\/ n$, and
            outside it the damage strictly falls as $Z$ rises.""",
            f"""The same holds with a primary load ({n.name("primary")}), for a follow-up
            factor that varies during the dwell, for dwells of different lengths bounded by
            one envelope cycle ({n.name("bounding-cycle")}) and for a separable
            strain-hardening law ({n.name("hardening")}).""",
            """It fails for a general strain-hardening law with a rate-dependent ductility. In
            a counterexample, pure relaxation gives more damage than $Z = 2$, which gives more
            than no relaxation at all.""",
        ),
        text(
            "**Results that were not found in the literature reviewed** (@sec:new).",
        ),
        bullets(
            f"""Damage per dwell grows at most in proportion to $Z$
            ({n.name("proportional")}).""",
            f"""With a primary load, the two definitions of the follow-up factor differ by an
            explicit term ({n.name("conversion")}).""",
            f"""For Norton creep the damage of a dwell is a reference damage, which contains
            no creep law, times one curve of the relaxation ratio ({n.name("master-curve")}).
            The curve has a single maximum, at a ratio $x^*$ fixed by three exponents
            ({n.name("worst-case")}). So the creep rate that gives the most damage is the one
            that relaxes the stress to $x^*$ of its start value, which in general is not the
            fastest; and the maximum bounds the damage of the dwell whatever the creep
            coefficient ({n.name("shelves")}).""",
            f"""Those two results need the stress components to relax in proportion. If a
            mean stress is held in place while the equivalent stress relaxes, and the
            multiaxial ductility falls exponentially with the ratio of the two, the damage is
            unbounded in the creep coefficient, and from a constraint ratio of
            $1 + m_1 - n_1$ it rises with the creep coefficient throughout
            ({n.name("constraint")}).""",
        ),
        text(
            "A numerical study with public data for Type 316H steel (@sec:numerics) puts sizes",
            "on these effects, tests the cases that the theorems do not reach, and repeats",
            f"every conclusion for {variants} variations of the ductility constants, among",
            "them the published fits for one cast. @sec:experiments compares the relaxation",
            f"model with {plain_tests + follow_up_tests} published relaxation tests,",
            f"{count(follow_up_tests)} of them with measured elastic follow-up, replots",
            "published creep-fatigue tests on the master curve, and says which claims no",
            "experiment has yet tested. @sec:assessment lists what an assessor could",
            "do differently, and @sec:conclusions the conclusions.",
        ),
        text(
            "The model is one material point under tensile stress at one temperature, for one",
            "dwell. The stress at the start of the dwell is an input, so cyclic plasticity and",
            "the evolution from cycle to cycle are outside it. So is carburisation, which is",
            "the subject of a planned second part. R5 is proprietary and was not consulted,",
            "and neither were the RCC-MR code or the R66 materials handbook: every statement",
            "about them comes from the published sources cited, and @sec:limits lists what",
            "could not be checked for that reason. The proofs, the code and the text were",
            "generated by an AI model under the first author's direction; @sec:ai says how,",
            f"and how each part can be verified independently. {repository}",
        ),
    ]
