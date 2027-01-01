"""Section 5: what the published crack depths show, and a ductility profile they do not support."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    count,
    text,
)

from facts import facts, span


def section(paper: Context) -> list:
    f = facts(paper)
    return [
        "## Interpretation of published crack depths {#sec:cracking}",
        text(
            "Eaton-Mckay and co-authors performed creep tests on pre-carburised Type 316H steel",
            "at 550 °C, interrupted the tests and sectioned the specimens [@eatonmckay2022].",
            f"Two inferences from the {f.tests} tests with crack depths (Appendix A) are examined.",
            "The data are consistent with the first, which is not new, and do not support the",
            "second.",
        ),
        "### Dependence on creep strain and creep rate",
        text(
            f"In the {count(f.pairs)} pairs of tests on one cast and treatment that were",
            "interrupted at the same creep strain, the average creep rates differ by factors of",
            f"{span(f.rate_ratios)} and the mean crack depths by factors of",
            f"{span(f.depth_ratios)} (@tbl:pairs). This is consistent with strain-controlled",
            "cavitation [@hales1994; @hesandstrom2016], and the authors reported that the depth",
            "increases with strain. The tests of a pair also differ in time at temperature and,",
            f"in {count(f.pairs_at_two_stresses)} of the {count(f.pairs)} pairs, in stress, so",
            "that they do not isolate the effect of the creep rate.",
        ),
        "### Ductility profile through the layer",
        text(
            "If the mean crack depth at a given creep strain is taken as the depth at which the",
            "ductility equals that strain, the tests give an effective",
            "ductility that increases from about zero at the surface to",
            f"{span([row['strain_at_carburised_depth'] for row in f.full], 3)} % at the",
            f"carburised depth in the {count(len(f.full))} treatments with six or more tests. The",
            "published depths do not support this profile, for the following reasons.",
        ),
        bullets(
            "**Mean and maximum crack depth.** The profile is derived from mean crack depths, "
            "whereas an assessment is concerned with the deepest crack. The internal analysis on "
            "which the assessment advice is based uses the maximum crack depth, finds cracks of "
            "about 200 µm by 0.75 % creep strain, and advises 0.75 % as a bounding creep ductility "
            "of the layer [@chevalier2018]. In the published tests the deepest crack had already "
            f"crossed the carburised depth by {span(f.deepest_through)} % creep strain in every "
            "treatment. The profile is therefore not conservative.",
            f"**Grain size.** The mean depths, {min(f.crack_depths):.0f} to "
            f"{max(f.crack_depths):.0f} µm, are of the order of one grain or less (the casts "
            "have mean grain sizes of 142 and 81 µm [@eatonmckay2022]) and are below the 200 µm "
            "of crack extension that is taken as initiation in creep crack growth testing "
            "[@nikbin2017]. A continuum gradient of ductility is not resolved at that scale.",
            "**Crack-dominated failure.** A ductility near zero at the surface does not represent "
            "ductility exhaustion in individual slices. Nikbin takes a ductility reduced to about "
            "a tenth of its uniaxial value or less as an indication of crack-dominated failure, "
            "for which fracture mechanics is the appropriate method [@nikbin2017]. That statement "
            "is for ductility reduced by constraint and is applied here by analogy. A crack that "
            "has initiated at the surface raises the stress ahead of its tip, which is not "
            "included in the present model.",
            "**Prior model.** The closest prior model, of carburisation with multiaxial creep "
            "damage [@biglari2015], was not read for this work.",
        ),
    ]
