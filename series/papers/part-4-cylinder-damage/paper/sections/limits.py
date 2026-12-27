"""Section 5: the limits of the model and of the evidence."""

from __future__ import annotations

from paperkit import (
    Context,
    bullets,
    sig,
)

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Limits {#sec:limits}",
        bullets(
            "**Constant pressure, steady state.** The concern with carburisation in "
            "assessment is creep-fatigue: [@hughes2019] give the open question as the creep "
            "strain and the total strain range in the layer under cyclic loading. Nothing "
            "here treats a cycle.",
            "**Untested.** No creep test on a pressurised tube of carburised Type 316H was "
            "found in the public literature. The tubular specimens that [@hughes2019] "
            "mention are test bars bored along their axis; that paper does not describe them "
            "as pressurised. An internal report of 2018 records that there were no "
            "multiaxial data on carburised material and lists tests on carburised notched "
            "bars or pressurised tubes as work that could be considered [@chevalier2018].",
            "**Low triaxiality and compression.** Cavitation needs a tensile stress "
            "[@hales1994], and there are few data between a triaxiality of zero and one "
            "third [@wen2016]. The observations and the prediction use the factor at the "
            f"surface and in a thin layer, where the triaxiality is close to "
            f"$1 \\/ sqrt(3)$. The bound on the factors in {n.name('stress-state')} also covers "
            "a positive triaxiality below one third, as towards the bore of a thick tube, but "
            "the factors themselves should not be relied on there. In a thicker tube the "
            "triaxiality at the bore is negative. There the form of Cocks and Ashby and the "
            "first of Manjoine are negative, which has no meaning.",
            "**One Norton exponent.** The numbers use the exponent of the cast as received, "
            f"{sig(f.creep_exponent, 3)}, at every stress, and the solver runs a reference "
            f"stress of {f.reference_stress:.0f} MPa. Published exponents of the average "
            "creep rate of Type 316H at 550 °C fall from 7.5 to 2.3 below about the 0.2 % "
            f"proof stress [@quintero2016]. The stress state at the surface does not "
            "depend on the exponent. The weights of the rings and the stress in the layer do, "
            "and so do two forms of the factor.",
            "**The layer.** Creep strength is taken as proportional to hardness, with "
            "assumed shapes of the hardness profile, on illustrative tube sizes. The layer "
            "is on the outer surface with the pressure inside: at a pressurised surface the "
            "radial stress is not zero and the factor is not $F_0$. The wall has no cracks, "
            "loading is elastic, and thermal stress is left out.",
        ),
    ]
