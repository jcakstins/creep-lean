"""Section 6: the limits of the results, as a list."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Limits {#sec:limits}",
        bullets(
            "*Constant load only.* The concern with carburisation in assessment is "
            "creep-fatigue: the loading is cyclic, and the strain range and the stress at "
            "the start of each dwell are set by cyclic plasticity [@hughes2019]. None of "
            "the bounds covers a cycle with plasticity. Bars under cyclic load have been "
            "analysed for shakedown and ratchetting [@messner2018; @skamniotis2022]; those "
            "analyses are not extended here.",
            "*Laboratory layers.* The specimens were carburised in the laboratory before "
            "loading. Carburisation in service varies widely and differs from the "
            "pre-conditioned material that is tested [@hughes2019].",
            f"*The model.* Bars under uniaxial stress with one total strain, and creep laws "
            f"that depend on stress alone: no primary or tertiary creep, and no cracking "
            f"of the layer, which the published tests report by 0.5 % creep strain "
            f"[@eatonmckay2022]. A real layer is on a curved surface under multiaxial "
            f"stress, at a temperature that need not be uniform, and under an oxide. The "
            f"slices are a finite number of bars; nothing is stated for a continuous "
            f"profile. {n.name('many-bars')} assumes that a steady state exists and does "
            f"not show that it is approached.",
            "*The reading of the tests.* The creep strength ratio of @sec:tests depends on "
            "the depth called layer, compares with specimens that were not aged, takes a "
            "minimum creep rate as the steady state of an intact layer, and agrees with the "
            "hardness only under an assumption. Every test is from one published paper, most "
            "conditions were tested once, and the tensile curve and the modulus of the layer "
            "are not published and are varied as ratios.",
            f"*What is not machine-checked.* The time constant of {n.name('norton')} and one "
            f"part of {n.name('displacement')} (Appendix A), the comparison of @sec:prior, the "
            f"printed proofs, and every number of @sec:tests, which is computed.",
            "*Sources not read.* R5 and R6 were not read; what is said of assessment "
            "practice comes from [@hughes2019] and from the public newsletter "
            "[@r5r6news56], which reports analytical modelling of creep-fatigue tests on "
            "carburised specimens that was not found in public. Of the literature on bounds "
            "for creeping structures, the following were not read and any of them may hold "
            "the results of @sec:results: Leckie and Martin [@leckiemartin1967], Marriott "
            "[@marriott1968], Ponter [@ponter1974] and Edelstein and Reichel "
            "[@edelstein1980], all in the reading list of the chapter of "
            "[@boylespence1983] compared here; Penny and Marriott [@pennymarriott1971]; and "
            "a 1969 paper by Calladine on stress redistribution, for which no reference "
            "could be verified. *Not found in the sources read* is the strongest claim made. "
            "Two internal reports of EDF Energy from the author's doctoral work were read "
            "[@chevalier2014; @chevalier2018] and are cited where they are used.",
        ),
    ]
