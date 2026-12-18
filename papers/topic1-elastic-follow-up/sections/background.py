"""Section 2: enough background for a reader from outside R5 practice, or from outside
formal proof, to follow the rest. Quotations are from the published sources cited."""

from __future__ import annotations

from context import Context
from wording import text


def section(paper: Context) -> list:
    return [
        "## Background {#sec:background}",
        "### Creep damage by ductility exhaustion",
        text(
            "R5 Volume 2/3 takes the creep damage of a dwell to be the integral of the creep",
            "strain rate divided by the creep ductility at that rate [@ainsworth2006]. The",
            "ductility falls as the strain rate falls, from an upper shelf at high rates",
            "through a transition region to a lower shelf at low rates [@spindler2006].",
            "Spindler's stress-modified ductility exhaustion (SMDE) method lets the ductility",
            "depend on stress as well [@spindler2007]. In creep-fatigue tests on Type 316H",
            "steel it predicted the damage at failure better than the time-fraction rule and",
            "better than a ductility that depends on strain rate alone [@spindler2006]. The",
            "same paper gives constants for one cast of Type 316H: a rate exponent",
            "$n_1 = 0.84$, set from theory and not fitted, and a stress exponent $m_1 = 4.3$.",
            "The constants used in assessments are in the R66 handbook, which is not public.",
            "Public tutorial notes quote the form that R5 uses for plant assessments, with a",
            "lower shelf and a second branch that depends on stress [@bradford31], and R5",
            "multiplies the uniaxial ductility by a factor for the stress state",
            "[@spindler2004].",
        ),
        "### Elastic follow-up",
        text(
            "The idea of elastic follow-up is usually traced to Robinson's work on steam",
            "piping [@robinson1955], and Boyle and Nakamura survey its theory",
            "[@boylenakamura1987]. R5 offers three ways to choose $Z$ [@ainsworth2006]. The",
            "first is to neglect relaxation, which “is equivalent to taking Z as ∞ and results",
            "in a conservative estimate of creep damage in any situation”. The second applies",
            "to cycles that are nearly isothermal with small primary loads, where the factor",
            "“may be conservatively bounded by the value Z = 3”. The third is an inelastic",
            "computation, with the remark that “it is conservative to overestimate Z”. With a",
            "primary load the factor is defined after the steady-state creep strain has been",
            "subtracted [@ainsworthkim2020; @r5r6news56]; @sec:model gives the equations. A",
            "published probabilistic assessment of boiler components uses the same relaxation",
            "equation and restarts primary creep at each dwell [@bradfordholt2013].",
        ),
        text(
            "Relaxation with a controlled follow-up factor has been measured. Wang and",
            "co-authors relaxed Type 316H specimens at 550 °C in series with springs that gave",
            "factors between 1 and 23, and found that follow-up “decreases the rate of stress",
            "relaxation and introduces additional creep strain accumulation” [@wang2018].",
            "Creep-fatigue tests at 815 °C with factors of 1, 6 and 12 show the same",
            "[@wangornl2019]. @sec:experiments compares the model with both.",
        ),
        "### Which creep law",
        text(
            "Creep rates scatter. One study of Type 316H found secondary rates that differ by",
            "a factor of 11 between tests at nearly the same stress [@wang2016], and another",
            "reports a factor of two between tests under identical conditions [@wang2018].",
            "Probabilistic assessments treat the creep rate as a random variable with a",
            "scatter of 0.38 in the logarithm to base 10 [@zentuti2020; @chavoshi2021].",
            "Whether fast or slow creep is the bounding case for",
            "a relaxation dwell is not obvious. The review of R5 notes a trade-off of this kind",
            "for yield stress, where a lower-bound value “will maximise the strain range” but",
            "“may minimise the stress at the start of the dwell” and hence the creep damage",
            "[@ainsworth2006]. No published statement of which creep rate gives the most",
            "damage in a dwell was found.",
        ),
        "### Formal proof",
        text(
            "A proof assistant is a program that checks a proof, step by step, against a small",
            "set of axioms. The Lean proof assistant has been used in this way for results in",
            "chemical physics [@bobbin2024]; this work uses Lean 4 [@demoura2021] with its",
            "mathematical library Mathlib [@mathlib2020]. The mathematics needed here is",
            "classical: comparison theorems for",
            "ordinary differential equations [@walter1998] and calculus in one variable. What",
            "the proof assistant adds is certainty about the hypotheses. A statement that Lean",
            "accepts uses exactly the assumptions written in it, which matters for a procedure",
            "whose rules are quoted with phrases such as “in any situation”. No formalisation",
            "of a high-temperature assessment procedure was found in the literature reviewed,",
            "and no proof that the creep damage of a dwell is monotone in the follow-up factor",
            "when the ductility depends on strain rate and stress.",
        ),
    ]
