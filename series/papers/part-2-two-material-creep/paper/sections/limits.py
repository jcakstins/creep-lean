"""Section 5: the limitations of the results, as a list."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Limitations {#sec:limits}",
        bullets(
            "**Constant load.** In assessment the concern with carburisation is creep-fatigue: "
            "the loading is cyclic, and the strain range and the stress at the start of each "
            "dwell are determined by cyclic plasticity [@hughes2019]. None of the bounds applies "
            "to a cycle with plasticity. Bars under cyclic loading have been analysed for "
            "shakedown and ratchetting [@messner2018; @skamniotis2022], and those analyses are "
            "not extended here.",
            "**Plastic flow during the dwell.** A material that has been loaded plastically and "
            "whose stress increases by redistribution can yield again. The model excludes this. "
            "The additional plastic strain can be larger than the redistribution allowance "
            "(@sec:tests).",
            "**Laboratory carburisation.** The specimens were carburised in the laboratory before "
            "loading. Carburisation in service varies widely and differs from that of the "
            "pre-conditioned material that is tested [@hughes2019].",
            "**Idealised structure and creep laws.** The model consists of bars under uniaxial "
            "stress with a common total strain, and the creep laws depend on stress alone. "
            "Primary creep, tertiary creep and cracking of the layer are excluded, although "
            "cracking was reported in the published tests by 0.5 % creep strain "
            "[@eatonmckay2022]. In a component the layer lies on a curved surface under "
            "multiaxial stress, at a temperature that is not necessarily uniform, and beneath an "
            "oxide. The slices are a finite number of bars, and no result is given for a "
            f"continuous profile. {n.name('many-bars')} assumes that a steady state exists and "
            "does not show that it is approached.",
            "**Interpretation of the tests.** The creep strength ratio of @sec:tests depends on "
            "the depth assigned to the layer, refers to specimens that were not aged, takes a "
            "minimum creep rate as the steady state of an intact layer, and agrees with the "
            "hardness only under an assumption. All tests are from one published paper, and most "
            "conditions were tested once. The creep law, the tensile curve and the modulus of the "
            "layer are not among the values published with the tests: the exponent of the bulk is "
            "assumed, the "
            "tensile ratio is varied, and the ratio of the moduli is taken from [@cakstins2020], "
            "which did not test these casts.",
            "**Results that are not machine-checked.** These are Result 2 of Boyle and Spence, "
            "which is quoted from their book, the printed proofs, and every numerical value of "
            "@sec:tests, which is computed. The existence of a solution of the model is assumed.",
            "**Sources not consulted.** R5 and R6 were not consulted. Statements on assessment "
            "practice are based on [@hughes2019] and on the public newsletter [@r5r6news56], "
            "which reports analytical modelling of creep-fatigue tests on carburised specimens "
            "that was not found in the public domain. Of the literature on bounds for creeping "
            "structures, the following were not consulted, and any of them may contain the "
            "results of @sec:results: Leckie and Martin [@leckiemartin1967], Marriott "
            "[@marriott1968], Ponter [@ponter1974] and Edelstein and Reichel [@edelstein1980], "
            "all in the reading list of the chapter of [@boylespence1983] considered here; Penny "
            "and Marriott [@pennymarriott1971]; and a 1969 paper by Calladine on stress "
            "redistribution, for which no reference could be verified. The strongest claim made "
            "is therefore that a result was *not found in the sources consulted*. Two internal "
            "reports of EDF Energy from the author's doctoral work were consulted "
            "[@chevalier2014; @chevalier2018] and are cited where they are used.",
        ),
    ]
