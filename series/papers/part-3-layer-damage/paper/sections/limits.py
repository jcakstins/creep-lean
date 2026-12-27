"""Section 6: the limits of the two claims, as a list."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    text,
)

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Limits {#sec:limits}",
        bullets(
            "**Constant load only.** The concern with carburisation in assessment is "
            "cyclic, and is driven by the strain range and by whether the higher stress of "
            "the layer outweighs its lower creep rate [@hughes2019]. Nothing here "
            "addresses a cycle.",
            "**Laboratory layers.** The data are from layers formed without load in "
            "thousands of hours. Plant layers form under load over years, are deeper, and "
            "vary widely in severity [@hughes2019].",
            "**The depth called the layer.** The layers here are "
            f"{min(f.carburised_depths):.0f} to {max(f.carburised_depths):.0f} µm deep where "
            "the hardness is 120 % of the bulk [@eatonmckay2022]. Plant layers are quoted "
            "as 0.25 to 1 mm deep where the hardness is 10 % above the bulk "
            "[@hughes2019], typically 300 to 500 µm [@chevalier2014], and an internal "
            "analysis of pre-carburised specimens takes 250 µm on that measure "
            "[@chevalier2018]. Depth enters the claims through the share of the section that "
            "the layer takes, and the author regards the mechanism as mattering more than "
            "the depth.",
            "**Conditions of the two claims,** stated with them. For the uniform layer "
            "(@sec:uniform): the steady state, Norton creep with one exponent, creep strength "
            "proportional to hardness, an assumed profile shape, and the ductility of another "
            f"cast. For {n.name('service')} (@sec:service): one modulus in layer and bulk, a "
            "section loaded while all of it is alike, a layer whose strength is the same through "
            "its depth at each instant and stays between that of the bulk and its final value, "
            "and Norton creep with one exponent. If the layer hardens from the face inwards, a "
            "slice that is still soft sheds stress as the bulk does and leads the section until "
            "it hardens.",
            "**No cracks in the model.** A cracked slice still carries its load, and the "
            "stress ahead of a crack is not raised. The model is uniaxial; pressurised "
            "cylinders are the subject of Part IV.",
            "**An inconsistency within the series.** The tests used here show cracking "
            "that is insensitive to creep rate. Part I [@cakstins2026] finds that the "
            "fastest creep law of a scatter band is not always the most damaging, and that "
            "result needs a ductility that rises with strain rate. With a ductility that "
            "does not depend on rate, Part I's own proposition makes the fastest law the "
            "worst case. If the ductility of the layer is rate-free, as these tests "
            "suggest, that result of Part I does not apply to the layer.",
            "**One laboratory, read by machine.** The crack depths are from one set of "
            "tests, read from the authors' accepted manuscript by the AI model and not "
            "checked against the journal by a person.",
        ),
        text(
            "**Sources not read.** The R5 and R6 procedures and the RCC-MR code, and the",
            "model of Biglari and Nikbin [@biglari2015]. What is said here of R5 comes from",
            "[@ainsworth2006] and [@hughes2019], which are public, and from two internal",
            "reports of EDF Energy from the author's doctoral work [@chevalier2014;",
            "@chevalier2018], which are cited where they are used.",
        ),
    ]
