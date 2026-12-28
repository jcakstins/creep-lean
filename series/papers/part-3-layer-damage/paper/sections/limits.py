"""Section 6: limitations."""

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
        "## Limitations {#sec:limits}",
        bullets(
            "**Constant load.** The concern with carburisation in assessment is cyclic loading, "
            "and is governed by the strain range and by whether the higher stress of the layer "
            "outweighs its lower creep rate [@hughes2019]. Cyclic loading is not addressed.",
            "**Laboratory layers.** The data are from layers formed without load in thousands of "
            "hours. Layers in plant form under load over years, are deeper, and vary widely in "
            "severity [@hughes2019].",
            "**Definition of the layer depth.** The layers considered are "
            f"{min(f.carburised_depths):.0f} to {max(f.carburised_depths):.0f} µm deep, measured "
            "to the position at which the hardness is 120 % of that of the bulk "
            "[@eatonmckay2022]. Layers in plant are quoted as 0.25 to 1 mm deep, measured to a "
            "hardness 10 % above that of the bulk [@hughes2019], typically 300 to 500 µm "
            "[@chevalier2014], and an internal analysis of pre-carburised specimens takes 250 µm "
            "on that measure [@chevalier2018]. The depth enters the results through the area "
            "fraction of the layer. In the judgement of the author the mechanism is of greater "
            "significance than the depth.",
            "**Conditions of the two contributions.** For the uniform-layer approximation "
            "(@sec:uniform) these are the steady state, Norton creep with one exponent, a creep "
            "strength proportional to hardness, an assumed profile shape, and the ductility of "
            f"another cast at every depth. For {n.name('service')} (@sec:service) they are one "
            "modulus in layer "
            "and bulk, a section that is homogeneous when it is loaded, a layer whose strength is "
            "uniform through its depth at each instant and stays between that of the bulk and its "
            "final value, and Norton creep with one exponent. The comparison with a "
            "pre-carburised layer further requires the same fully formed layer in an equal section "
            "under the same load, an initial stress at or above the steady-state stress, and equal "
            "section strain. A higher modulus of the layer is covered by the general theorem of "
            "[@cakstins2026h] if new stiffness forms free of stress. If the layer hardens from the "
            "surface inwards, a slice that has not yet hardened sheds stress as the bulk does, and "
            "its creep strain exceeds that of the section until it hardens.",
            "**Uniaxial model without cracks.** A cracked slice continues to carry its load, and "
            "the increase of stress ahead of a crack is not represented. The model is uniaxial. "
            "Pressurised cylinders are treated in [@cakstins2026d].",
            "**Rate dependence of the ductility.** The tests used here show cracking that is "
            "insensitive to creep rate. In [@cakstins2026] it was shown for a relaxation dwell "
            "that the fastest creep law of a scatter band is not in every case the most damaging. "
            "That result requires a ductility that increases with strain rate. For a ductility "
            "that does not depend on strain rate the same work shows that the fastest law is the "
            "most damaging. If the ductility of the layer is "
            "independent of rate, as these tests suggest, the former result does not apply to the "
            "layer.",
            "**Source of the crack depths.** The crack depths are from one set of tests in one "
            "laboratory. They were read from the authors' accepted manuscript by the AI model and "
            "were not checked against the journal by a person.",
        ),
        text(
            "**Sources not consulted.** The R5 and R6 procedures, the RCC-MR code, and the",
            "model of Biglari and Nikbin [@biglari2015] were not read. The statements on R5 are",
            "taken from [@ainsworth2006] and [@hughes2019], which are public, and from two",
            "internal reports of EDF Energy from the author's doctoral work [@chevalier2014;",
            "@chevalier2018], which are cited where they are used.",
        ),
    ]
