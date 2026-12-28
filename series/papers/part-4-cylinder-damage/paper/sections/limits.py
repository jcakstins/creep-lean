"""Section 5: the limitations of the model and of the evidence."""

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
        "## Limitations {#sec:limits}",
        bullets(
            "**Constant pressure and steady state.** The concern with carburisation in "
            "assessment is creep-fatigue: [@hughes2019] identify the creep strain and the total "
            "strain range in the layer under cyclic loading as the open question. Cyclic loading "
            "is not considered here.",
            "**Absence of tube tests.** No creep test on a pressurised tube of carburised Type "
            "316H was identified in the public literature. The tubular specimens mentioned in "
            "[@hughes2019] are test bars bored along their axis, and that paper does not describe "
            "them as pressurised. An internal report of 2018 records that there were no "
            "multiaxial data on carburised material and lists tests on carburised notched "
            "bars or pressurised tubes as work that could be considered [@chevalier2018].",
            "**Low triaxiality and compression.** Cavitation requires a tensile stress "
            "[@hales1994], and there are few data between a triaxiality of zero and one "
            "third [@wen2016]. The observations and the prediction use the factor at the "
            "surface and in a thin layer, where the triaxiality is close to "
            f"$1 \\/ sqrt(3)$. The bound on the factors in {n.name('stress-state')} also covers "
            "a positive triaxiality below one third, as towards the bore of a thick tube, but "
            "the factors themselves should not be relied on there. In the steady state of a "
            f"uniform wall with the exponent used here, {sig(f.creep_exponent, 3)}, the "
            "triaxiality at the bore is negative above a ratio of the outer to the inner radius of "
            f"{sig(f.radius_ratio_without_tension, 2)}. The form of Cocks and Ashby and the "
            "first form of Manjoine are then negative, which has no physical meaning.",
            "**Single Norton exponent.** The numerical results use the exponent of the "
            f"as-received cast, {sig(f.creep_exponent, 3)}, at every stress, and the solver "
            f"applies a reference stress of {f.reference_stress:.0f} MPa. Published exponents "
            "of the average creep rate of Type 316H at 550 °C decrease from 7.5 to 2.3 below "
            "about the 0.2 % proof stress [@quintero2016]. The stress ratios at the surface in "
            "the steady state do not depend on the exponent. The weights of the rings, the "
            "stress in the layer and two forms of the factor do.",
            "**Layer and geometry.** Creep strength is assumed proportional to hardness, with "
            "assumed shapes of the hardness profile, on illustrative tube sizes. The wall "
            "contains no cracks, the loading is elastic, and thermal stress is omitted.",
            "**External pressure.** The layer is on the outer surface, and only the bore is under "
            "pressure. In a gas-cooled reactor the carburising gas is itself under pressure. For "
            "the same difference of pressure an external pressure superimposes a hydrostatic "
            "compression on the wall. The von Mises stress is unchanged, and the triaxiality at "
            "the outer surface is lower. The factor there is then not $F_0$, but by "
            f"{n.name('stress-state')} a factor that does not increase with the triaxiality is "
            "not lower than $F_0$. For the published forms this holds as long as the triaxiality "
            "is positive throughout the layer. At the surface this requires an external pressure "
            "below $1 \\/ sqrt(3)$ of the von Mises stress, and at the carburised depth a slightly "
            "lower one. The prediction with $F_0$ then does not exceed that with the actual "
            "factor.",
        ),
    ]
