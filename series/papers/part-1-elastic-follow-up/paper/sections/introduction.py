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
            "strain in the dwell. At a given stress the strain rate is then higher, and so is the",
            "ductility if it increases with strain rate. The creep law of",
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
            "proved in Lean. In the list, $n$ is the exponent of Norton creep, and $n_1$ and",
            "$m_1$ are the exponents of the power-law ductility $C dot(epsilon)_c^(n_1)",
            "sigma^(-m_1)$ at the creep strain rate $dot(epsilon)_c$ and the stress $sigma$. All",
            "symbols are given in @tbl:symbols. The contributions are as follows.",
        ),
        bullets(
            f"""**Master curve of dwell damage.**
            {paper.claim("master-curve", see=f"{n.name('master-curve')}, {n.name('worst-case')}")}
            {paper.claim("bound", see=n.name("shelves"))}""",
            f"""**Dependence of the conservative creep law on the ductility model.**
            {paper.claim("conservative-law", see=n.name("conservative-law"))}
            {paper.claim("one-cast")} The last case is therefore a property of a ductility that is
            assigned to strain rate and not a finding about the steel.""",
            f"""**Effect of a non-relaxing mean stress.**
            {paper.claim("mean-stress", see=n.name("constraint"))}""",
            f"""**Effect of the follow-up factor without strain hardening.**
            {paper.claim("follow-up", see=n.name("direction"))}
            {paper.claim("in-proportion", see=n.name("proportional"))}""",
            f"""**Effect of the follow-up factor with primary and secondary creep and strain
            hardening.** {paper.claim("strain-hardening", see=n.name("primary-hardening"))}
            {paper.claim("counterexample")}""",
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
