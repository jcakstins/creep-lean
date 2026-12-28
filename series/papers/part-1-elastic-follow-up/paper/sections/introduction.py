"""Section 1: background, previous work, objectives and contributions, formal verification."""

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
        f"The proofs, the code and the data are available in one repository: {url}."
        if url
        else "The proofs, the code and the data are in one repository, which is private while "
        "this draft is under review."
    )
    return [
        "## Introduction {#sec:intro}",
        "### Background",
        text(
            "The upper sections of the boilers of the UK's advanced gas-cooled reactors (AGRs)",
            "operate in the creep range and contain components of Type 316H stainless steel",
            "[@bradford2015]. In a creep-fatigue assessment of such components to the R5",
            "procedure, each load cycle contains a dwell in which the stress at the assessed",
            "point relaxes at a rate that is governed by the elastic follow-up factor $Z$, while",
            "creep damage accumulates by ductility exhaustion [@ainsworth2006].",
        ),
        text(
            "Creep rates are subject to considerable scatter. In one study of Type 316H steel the",
            "secondary creep rates of tests at nearly the same stress differed by a factor of 11",
            "[@wang2016]. A higher creep rate relaxes the stress sooner, but increases the creep",
            "strain in the dwell. This strain accumulates at a higher strain rate, and therefore",
            "at a higher ductility if the ductility increases with strain rate. The creep law of",
            "a scatter band that gives the greatest damage in a dwell is consequently not evident.",
        ),
        "### Previous work",
        text(
            "Ductility exhaustion with a ductility in three regimes of strain rate was described",
            "by Hales [@hales1994], following an earlier paper [@hales1983] that was not",
            "consulted for the present work. The damage increment is the increment of creep",
            "strain divided by the ductility at the current strain rate, and the strain rates of",
            "a relaxation dwell often extend over the transition between the regimes. A",
            "stress-modified form of the ductility was introduced by Spindler [@spindler2006;",
            "@spindler2007].",
        ),
        text(
            "The relaxation equation with a follow-up factor, its form with a primary load, and",
            "the partition of the creep strain of a dwell into forward creep and $Z$ times the",
            "stress drop divided by the modulus are given in [@ainsworth2006] and, for a",
            "reference stress, in [@hughes2019, Eqs 8 to 10]. The lower-shelf estimate of the",
            "damage and its representation as an integral over stress follow directly.",
        ),
        text(
            "That a larger follow-up factor increases the damage, and that neglect of relaxation",
            "is conservative, is stated in the guidance quoted in [@ainsworth2006]. At the level",
            "of the structure, bounding theorems above shakedown were derived by Ainsworth",
            "[@ainsworth1977]. The companion paper [@ainsworth1977b] and the paper by Frederick",
            "and Armstrong on steady cyclic states [@frederick1966] were not consulted. Damage",
            "by the time-fraction rule is governed by the stress alone [@wen2016]. The",
            "comparison principle for differential equations, on which most of the proofs rest,",
            "is classical [@walter1998].",
        ),
        "### Objectives and contributions",
        text(
            "The objectives of the present work are to determine which creep law of a scatter",
            "band gives the greatest creep damage in a dwell, and to bound this damage without",
            "the selection of a creep coefficient. The analysis concerns a single material point",
            "in one dwell at constant temperature (@sec:model). All the results listed below are",
            "proved in Lean. The contributions are as follows.",
        ),
        bullets(
            f"""**Master curve of dwell damage.** For Norton creep and a power-law ductility in
            strain rate and stress, the damage of a dwell is the product of a reference damage,
            which contains no creep coefficient, and a single curve of the relaxation ratio
            ({n.name("master-curve")}). The curve has one maximum, which bounds the damage of the
            dwell for every creep coefficient ({n.name("worst-case")}, {n.name("shelves")}). The
            conditions are one Norton exponent over the entire relaxation and, for the maximum, a
            ductility assigned to strain rate in the transition region with $0 < n_1 < 1$ and $m_1
            >= 0$.""",
            f"""**Dependence of the conservative creep law on the ductility model**
            ({n.name("conservative-law")}). The scatter is assumed to affect the creep coefficient
            and not the ductility constants. If the ductility is a function of strain rate in the
            transition region, neither the highest nor the lowest creep rate of the band is
            conservative in every case. If the ductility is a function of stress only and does not
            increase with stress, the highest creep rate is conservative. If the damage rate is a
            function of stress only and does not decrease with stress, as in a time-fraction rule,
            the lowest creep rate is conservative. Tests on one cast cannot distinguish these
            cases. The first case is therefore a property of the rate-assigned model and not a
            finding about the steel.""",
            f"""**Effect of a non-relaxing mean stress** ({n.name("constraint")}). If part of the
            mean stress does not relax, and the multiaxial ductility factor is exponential in the
            ratio of mean to equivalent stress, the bound does not hold for $n_1 <= 1$. For $n_1 <
            1$ the highest creep rate is conservative at and above a specified level of
            constraint.""",
            f"""**Effect of the follow-up factor without strain hardening**
            ({n.name("direction")}, {n.name("proportional")}). For Norton creep with $n > 1$, no
            primary load and a ductility without shelves, a larger follow-up factor is conservative
            if and only if $n_1 <= 1 + m_1 \\/ n$. With shelves it is conservative if this condition
            holds, with or without a primary load. For a creep law without strain hardening and no
            primary load, the damage increases at most in proportion to $Z$.""",
            f"""**Effect of the follow-up factor with primary and secondary creep and strain
            hardening** ({n.name("primary-hardening")}). Without a primary load a larger factor
            remains conservative if the secondary stress exponent is at least 1 and does not exceed
            the primary one, $n_1 <= 1$ and $m_1 >= 0$, for a ductility with constant shelves. With
            a primary load it is conservative if the ductility depends on stress only and does not
            increase with it. With a primary load and a ductility that depends on strain rate it can
            be non-conservative.""",
        ),
        text(
            "A result is described as *new* if it was not found in the sources that could be",
            "consulted for the present work. The R5 and R6 procedures, the R66 data handbook and",
            "the sources listed in @sec:limits were not available, and any of the results may",
            "therefore already be known.",
        ),
        "### Formal verification",
        text(
            f"The {statements} statements about the model are proved in Lean 4, a proof",
            "assistant [@demoura2021], with the library Mathlib [@mathlib2020]. A statement and",
            "its proof are written in a formal language, and every step is checked by a small,",
            "fixed program. A result described as *proved* therefore holds for the model exactly",
            "as it is stated. A result described as *computed* or *observed* rests on computer",
            "algebra, a numerical solver or test data, each of which can be in error. The",
            "verification concerns the model and not the material: the validity of the model for",
            "the steel, and the novelty of a result, remain matters of judgement. The proofs,",
            "the code and the text were generated by Claude, an AI model made by Anthropic,",
            "under the direction of the author, and @sec:ai describes how each part can be",
            f"verified. {repository}",
        ),
    ]
