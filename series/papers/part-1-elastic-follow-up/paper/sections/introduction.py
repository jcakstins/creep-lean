"""Section 1: the question, what is claimed and on what evidence, what is already known, and
how far "new" can be taken."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    text,
)


def section(paper: Context) -> list:
    n = paper.numbered
    statements = len(paper.sources.statements)
    url = paper.sources.repository.url
    repository = (
        f"Proofs, code and data are in one repository: {url}."
        if url
        else "Proofs, code and data are in one repository, private while this draft is reviewed."
    )
    return [
        "## Introduction {#sec:intro}",
        text(
            "In a creep-fatigue assessment to R5, each cycle has a dwell in which the stress",
            "at the assessed point relaxes, at a rate set by the elastic follow-up factor",
            "$Z$, while creep damage accumulates by ductility exhaustion [@ainsworth2006].",
            "Creep rates scatter: one study of Type 316H found secondary rates that differ by",
            "a factor of 11 between tests at nearly the same stress [@wang2016]. A",
            "faster creep law relaxes the stress sooner but puts more creep strain into the",
            "dwell, at a higher strain rate and so at a higher ductility. This paper asks",
            "which creep law of a scatter band gives the most damage in a dwell, and whether",
            "the damage can be bounded without choosing a creep coefficient. The model is one",
            "material point in one dwell at constant temperature (@sec:model).",
        ),
        "### What is claimed",
        bullets(
            f"""**A master curve.** For Norton creep and a power-law ductility in strain rate
            and stress, the damage of a dwell is a reference damage, which contains no creep
            coefficient, times one curve of the relaxation ratio ({n.name("master-curve")}).
            The curve has one maximum, and its peak bounds the damage of the dwell whatever
            the creep coefficient ({n.name("worst-case")}, {n.name("shelves")}).
            *Evidence:* proved in Lean. *Conditions:* one Norton exponent over the whole
            relaxation and, for the maximum, a ductility assigned to strain rate in the
            transition region with $0 < n_1 < 1$ and $m_1 >= 0$.""",
            f"""**The conservative creep law depends on the ductility model**
            ({n.name("conservative-law")}). If the ductility is a function of strain rate
            in the transition region, neither the fastest nor the slowest law is always the
            worst. If it is a function of stress only that does not rise with stress, the
            fastest is. If the damage rate is a function of stress only that does not fall
            with stress, as in a time-fraction rule, the slowest is. Tests on
            one cast cannot tell these apart, so the first case is a property of the
            rate-assigned model and not a finding about the steel. *Evidence:* proved in
            Lean.""",
            f"""**Three smaller statements.** With a mean stress that does not relax, the bound is
            lost for $n_1 <= 1$, and from a stated constraint the fastest law is the worst for $n_1
            < 1$ ({n.name("constraint")}). For Norton creep with $n > 1$, no primary load and a
            ductility without shelves, a larger follow-up factor is the conservative choice exactly
            when $n_1 <= 1 + m_1 \\/ n$. With shelves it is conservative if this holds, with or
            without a primary load. For a creep law without strain hardening and no primary load,
            the damage grows at most in proportion to $Z$ ({n.name("direction")},
            {n.name("proportional")}). With primary and secondary creep and strain hardening a
            larger factor is still the conservative choice if there is no primary load, the
            secondary stress exponent is at least 1 and not above the primary one, $n_1 <= 1$ and
            $m_1 >= 0$. With a primary load it is if the ductility depends on stress only and does
            not rise with it. If the ductility depends on strain rate, the rule can then fail
            ({n.name("primary-hardening")}). *Evidence:* proved in Lean.""",
        ),
        "### What is already known",
        bullets(
            """Ductility exhaustion with a ductility in three regimes of strain rate, the
            damage increment as strain increment over the ductility at the current rate,
            and relaxation dwells that straddle the transition: Hales [@hales1994], after
            his paper of 1983 [@hales1983], which was not read for this work. The
            stress-modified form: Spindler [@spindler2006; @spindler2007].""",
            """The relaxation equation with a follow-up factor, its form with a primary
            load, and the split of the creep strain of a dwell into forward creep and $Z$
            times the stress drop over the modulus: [@ainsworth2006] and, for a reference
            stress, [@hughes2019, Eqs 8 to 10]. The lower-shelf estimate and the damage as
            an integral over stress follow at once.""",
            """That more follow-up means more damage and that neglecting relaxation is safe:
            the guidance quoted in [@ainsworth2006], and at the level of the structure
            Ainsworth's bounding theorems above shakedown [@ainsworth1977]. Its companion
            paper [@ainsworth1977b] and the paper of Frederick and Armstrong on steady
            cyclic states [@frederick1966] were not read.""",
            """That time-fraction damage is governed by the stress alone [@wen2016], and
            the comparison principle for differential equations [@walter1998].""",
        ),
        text(
            "New here means not found in the sources that could be read for this work. R5",
            "and R6 themselves, the R66 data handbook and the sources listed in @sec:limits",
            "were not available, so any of these results may already be known.",
        ),
        text(
            f"All {statements} statements about the model are machine-checked in Lean 4",
            "[@demoura2021; @mathlib2020]. The proofs, the code and the text were generated",
            "by Claude, an AI model made by Anthropic, under the author's direction;",
            f"@sec:ai says how each part can be verified. {repository}",
        ),
    ]
