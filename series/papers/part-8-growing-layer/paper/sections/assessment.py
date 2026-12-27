"""Section 7: what the results mean for an assessment, for earlier work and for tests."""

from __future__ import annotations

from paperkit import Context, steps, text

import tables
from facts import FORMED, STRAIGHT, facts, whole
from part7.carburised import BULK_YIELD
from part8.thin import STIFFER


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    under = f.face(120.0, STRAIGHT, FORMED)["stress of the face without load"]
    before = f.face(120.0, STRAIGHT, 0.0)["stress of the face without load"]
    off = next(
        row["load off"][0]
        for row in f.results["dwells"]
        if (row["formed"], row["dwells"]) == (FORMED, 10)
    )
    fraction = 0.25 / 3.0
    share = (1 - fraction) * (STIFFER - 1) / (fraction * STIFFER + 1 - fraction)
    return [
        "## What this means for an assessment {#sec:assessment}",
        "### The two usual methods",
        text(
            "The procedure R5 is used for the hot parts of the British gas-cooled reactors",
            "[@ainsworth2006]. We had no access to it. The author's thesis [@cakstins2020]",
            "describes two simplified ways to assess a carburised part under it:",
        ),
        steps(
            "Treat the part as one metal without a layer, and divide its creep strain by a "
            "ductility that is 3.5 times smaller.",
            "Treat it as two metals, with a layer that has its own stiffness, creep rate and the "
            "same small ductility.",
        ),
        text(
            f"The first is the right side of {n.name('usual')}. *For a layer that forms in service",
            "and changes all at once over its depth, in a straight section under a steady tension,",
            "it is proved to be safe*, as long as the layer creeps no faster than the metal does",
            "at the same stress, and the creep rate of the metal depends on its stress alone and",
            "does not fall with it. It needs no other data for the creep of the layer, and these",
            "data are the weakest: one test. The second is safe or not depending on what is put",
            "in. If the layer is there from the start of the calculation, the result is that of a",
            "bar that was carburised first. In our runs that was more damage than in service.",
        ),
        tables.use(n, f),
        "### The order in tests and in service",
        text(
            "Creep tests of carburised steel are made on bars that were carburised first. By",
            f"{n.name('before')} their layer never has less stress than one that forms in such a",
            "bar under the same load, if the carbon only ever slows the creep of the layer, no",
            "creep rate falls with stress, and the layer changes all at once over its depth. If",
            "the bar is loaded above the yield stress of the metal, its layer can also creep much",
            "more, because the metal flows (@tbl:bars). *So these tests are a hard case for the",
            "layer.* A part whose layer formed in service, and takes the same share of the section",
            "or lies on metal that creeps as little as in service, should not be expected to crack",
            "as they do at the same stress and time. It starts its life at the stress that the",
            "metal had, and climbs to that of a hard layer only as the metal below creeps. In 250",
            "000 hours at the stresses of @tbl:walls the metal creeps too little to bring it",
            "there.",
        ),
        text(
            "This does not make the layer harmless. A part in service that is loaded *higher* than",
            "ever before meets the added load with its layer in place. While the metal does not",
            "yield, the layer takes $E_L \\/ (phi E_L + (1 - phi) E_B)$ times the added stress.",
            f"This is {STIFFER / (fraction * STIFFER + 1 - fraction):.2f} times for the wall of",
            f"@sec:wall and {STIFFER:.2f} times for a thin layer. The metal has also become",
            "brittle, and that does not depend on the order.",
        ),
        "### The author's thesis",
        text(
            "The thesis followed layers that form during creep with a commercial finite element",
            "program, in which the modulus and the other properties depended on a field",
            "[@cakstins2020]. It found that such a layer creeps less than one that was there",
            "before the load, and proposed to load test bars before they are carburised.",
            f"{n.name('lag')} and {n.name('before')} support this for a layer that changes all at",
            "once over its depth, in a straight section under steady tension, if no creep rate",
            "falls with stress and the layer creeps no faster than the metal, but at least as fast",
            "as the finished layer: the later layer creeps no more than plain metal and never has",
            "more stress than the earlier one.",
        ),
        text(
            "It also found a short spike in the creep rate of the layer while the properties",
            "changed, and explained it by a redistribution of stress. A stress that jumps with the",
            "modulus is what the total form gives (@sec:growth). In the rate form there is no",
            "such jump. We think that the spike comes from the form of the elastic law and not",
            "from the metal. We have not repeated these runs, so this is not shown.",
        ),
        "### A test that can decide {#sec:test}",
        text(
            "Everything here rests on one assumption: that the new stiffness forms free of stress.",
            "We found no published test that compares a layer formed under load with one formed",
            "before, so this is a prediction and not yet a fact. It can be tested without a long",
            "creep run:",
        ),
        steps(
            "Take three bars of one cast. Carburise the first without load. Carburise the second "
            f"under a steady tension below its yield stress of {BULK_YIELD:.0f} MPa. Carburise the "
            "third without load and then hold it under the same tension for the same time.",
            "Take the load off and let the bars cool in the same way.",
            "Measure the stress along the bar in the layer, for example by X-ray diffraction.",
        ),
        text(
            "The first bar shows the stress that comes from swelling and from cooling. The third",
            "should show almost the same. The second should show *more compression*, by",
            f"@eq:left. For a layer that takes {fraction:.0%} of the area this is".replace(
                "%", " %"
            ),
            f"{share:.2f} times the tension, if the metal has crept little. Creep moves stress",
            "from the metal to the layer and so leaves less compression. For the wall at 120 MPa",
            f"@eq:left gives {whole(-120 * share)} MPa, and we computed {whole(off)} MPa after 25",
            f"000 hours and {whole(under)} MPa after 250 000 hours, against {whole(before)} MPa",
            "for a layer that was there before. If the total form were right, the second bar would",
            "look like the third.",
        ),
        text(
            "The result depends on the modulus of the layer, which should be measured on the same",
            "bars. If the test shows less compression than a calculation with the rate form, part",
            "of the new stiffness came under stress when it formed. If it shows more, the new",
            "phase took the place of metal that carried stress, and the layer is in a better state",
            "than we computed.",
        ),
    ]
