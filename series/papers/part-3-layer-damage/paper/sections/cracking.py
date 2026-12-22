"""Section 5: what the published crack depths support, and the reading that is withdrawn."""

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
        "## What the published crack depths support {#sec:cracking}",
        text(
            "Eaton-Mckay and co-authors creep tested pre-carburised Type 316H at 550 °C,",
            "interrupted the tests and sectioned the specimens [@eatonmckay2022]. An earlier",
            f"draft of this part read two things from the {f.tests} tests with crack depths",
            "(Appendix A). The first stands and is not new; the second is withdrawn.",
        ),
        text(
            "**Consistent with strain control.** In the",
            f"{count(f.pairs)} pairs of tests on one cast and treatment that were",
            "interrupted at the same creep strain, the average creep rates differ by factors",
            f"of {span(f.rate_ratios)} and the mean crack depths by factors of",
            f"{span(f.depth_ratios)} (@tbl:pairs). That is what strain-controlled cavitation",
            "gives [@hales1994; @hesandstrom2016], and the authors reported depth growing",
            "with strain. The tests of a pair also differ in stress and in time at",
            "temperature, so they do not isolate the creep rate.",
        ),
        text(
            "**Withdrawn: a ductility profile through the layer.** The earlier draft read",
            "the mean crack depth at a given creep strain as the depth at which the",
            "ductility equals that strain, and so reported an effective ductility that rose",
            "from about zero at the surface to",
            f"{span([row['strain_at_carburised_depth'] for row in f.full], 3)} % at the",
            "carburised depth. The published depths do not support that as a finding.",
        ),
        bullets(
            "It was read from mean crack depths. An assessment is concerned with the "
            "deepest crack: the internal analysis behind the assessment advice works from "
            "the maximum crack depth, finds cracks of about 200 µm by 0.75 % creep strain, "
            "and advises 0.75 % as a bounding creep ductility of the layer "
            "[@chevalier2018]. In the published tests the deepest crack was already "
            f"through the carburised depth by {span(f.deepest_through)} % creep strain in "
            "every treatment. The profile is therefore not conservative.",
            f"The mean depths, {min(f.crack_depths):.0f} to {max(f.crack_depths):.0f} µm, are "
            "about one grain or less "
            "(the casts have mean grain sizes of 142 and 81 µm [@eatonmckay2022]) and are "
            "below the 200 µm of crack extension that creep crack growth testing takes as "
            "initiation [@nikbin2017]. A continuum gradient of ductility is not resolved at "
            "that scale.",
            "A ductility near zero at the surface is not ductility exhaustion slice by "
            "slice. Nikbin takes a ductility lowered to about a tenth of its uniaxial value "
            "or less as the mark of crack-dominated failure, for which fracture mechanics "
            "is the route [@nikbin2017]. His statement is for ductility lowered by "
            "constraint and is applied here by analogy. A crack that has started at the "
            "surface raises the stress ahead of itself, which this model leaves out.",
            "The closest prior model, of carburisation with multiaxial creep damage "
            "[@biglari2015], was not read for this work.",
        ),
    ]
