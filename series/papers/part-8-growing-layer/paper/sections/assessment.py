"""Section 7: implications for structural integrity assessment and for testing."""

from __future__ import annotations

from paperkit import Context, sig, steps, text

import tables
from facts import FORMED, STRAIGHT, facts, thousands, whole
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
        "## Implications for structural integrity assessment {#sec:assessment}",
        "### Simplified assessment methods",
        text(
            "The R5 procedure is used for the assessment of high-temperature components in the",
            "UK's gas-cooled reactors [@ainsworth2006]. The procedure itself was not available",
            "for the present work. Two simplified approaches to a carburised component within it",
            "are described in [@cakstins2020]:",
        ),
        steps(
            "The component is treated as homogeneous, and the creep strain is divided by a creep "
            "ductility that is reduced by a factor of 3.5.",
            "The component is treated as bi-metallic, with a layer that has its own elastic "
            "modulus and creep rate and the same reduced ductility.",
        ),
        text(
            f"The first approach corresponds to the right-hand side of {n.name('usual')}. For a",
            "layer that forms in service and changes simultaneously over its depth, in a",
            "straight section under steady tension, it is proved to be conservative, provided",
            "that the moduli do not decrease, that the creep rate of the layer does not exceed",
            "that of the bulk at equal stress and that the creep rate of the bulk depends on its",
            "stress alone and does not decrease with it. No further creep data for the layer are",
            "required, which is an advantage because these data are based on a single test. The",
            "degree of conservatism of the second approach depends on the input. If the layer is",
            "present from the start of the analysis, the result is that of a pre-carburised",
            "specimen. In the present analyses this gave more damage than a layer formed in",
            "service.",
        ),
        text(
            "The R5 and R6 Panels report that Appendix A16 of R5 Volume 2/3, introduced in 2021,",
            "contains a simple approach to carburisation, which is recognised as conservative",
            "because it does not take account of the changes in the other properties of the layer",
            "[@r5r6news56]. They also report that in cyclic creep-fatigue tests with load-",
            "controlled dwells the carburised specimens tolerated larger effective creep strains",
            "than this approach predicts, and attribute this to a lower creep strain in the",
            "layer. If this approach is the homogeneous assessment with reduced ductility, the",
            "corollary supports its conservatism for steady tension under the stated conditions.",
            "Cyclic loading is outside its scope, and the test data were not",
            "available.",
        ),
        tables.use(n, f),
        "### Transferability of tests on pre-carburised specimens",
        text(
            "Creep tests on carburised steel are generally performed on pre-carburised",
            f"specimens. By {n.name('before')} the stress of their layer is at no time lower",
            "than that of a layer formed in the same specimen under the same steady tension,",
            "provided that carburisation only reduces the creep rate of the layer and only",
            "increases its modulus, that the creep rate of the bulk depends on its stress alone,",
            "which excludes primary creep, that the creep rates do not decrease with stress, and",
            "that the properties of the layer change simultaneously over its depth. If the",
            "specimen is loaded above the yield stress of the bulk, the creep strain of its",
            "layer can also be considerably larger because of plastic flow of the bulk",
            "(@tbl:bars).",
        ),
        text(
            "The theorem orders the stresses and not the creep strains. If the layer forms over",
            "most of the duration of the test, its creep strain can be larger than that of a",
            "pre-carburised layer (@sec:before). Tests on pre-carburised specimens are therefore",
            "severe with respect to the stress of the layer under the stated conditions, and they",
            "are not shown to be conservative with respect to its creep damage. In the walls of",
            f"@tbl:walls the layer forms during the first {thousands(FORMED)} of 250 000 hours.",
            "Its damage is lower than that of a pre-carburised layer by a factor of",
            f"{sig(min(f.all_times_less), 2)} to {sig(max(f.all_times_less), 2)}. Its initial",
            "stress is that of the bulk, and it approaches the stress of a pre-carburised layer",
            "only as the bulk creeps. The creep strain accumulated in these walls is too small",
            "for this.",
        ),
        text(
            "This does not imply that the layer is benign. If a component in service is",
            "subsequently loaded above its previous maximum, the additional load is applied with",
            "the layer in place. In the absence of yielding of the bulk, the stress increment of",
            "the layer is $E_L \\/ (phi E_L + (1 - phi) E_B)$ times the applied increment. This",
            f"factor is {STIFFER / (fraction * STIFFER + 1 - fraction):.2f} for the wall of",
            f"@sec:wall and {STIFFER:.2f} for a thin layer. The reduction in ductility is",
            "independent of the sequence.",
        ),
        "### Comparison with previous finite element results",
        text(
            "Layers that form during creep were analysed in [@cakstins2020] with a commercial",
            "finite element program in which the modulus and the other properties depended on a",
            "field variable. The creep strain of such a layer was found to be lower than that of",
            "a pre-carburised layer, and it was recommended that test specimens be loaded before",
            f"carburisation. {n.name('lag')} and {n.name('before')} are consistent with this",
            "finding for a layer whose properties change simultaneously over its depth, in a",
            "straight section under steady tension, if the creep rate of the bulk depends on its",
            "stress alone, no creep rate decreases with stress, the creep rate of the layer lies",
            "between that of the fully formed layer and that of the bulk, and its modulus",
            "increases up to that of the fully formed layer. Under these conditions the creep",
            "strain of the layer does not exceed that of the uncarburised section, and its",
            "stress does not exceed that of the pre-carburised layer. It is not proved that its",
            "creep strain is lower than that of the pre-carburised layer at all times",
            "(@sec:before).",
        ),
        text(
            "A transient peak in the creep rate of the layer during the property change was also",
            "reported in [@cakstins2020] and was attributed to stress redistribution. A stress",
            "that changes with the modulus in the absence of creep and of any change of load is",
            "characteristic of the total form (@sec:growth) and does not occur in the rate form.",
            "The peak may therefore originate from the form of the elastic law and not from the",
            "material response. The analyses were not repeated, and this explanation remains to",
            "be confirmed.",
        ),
        "### Proposed experimental test {#sec:test}",
        text(
            "The results rest on the assumption that newly formed stiffness is initially free of",
            "stress. No published test was identified that compares a layer formed under load",
            "with one formed before loading. The following procedure would test the assumption",
            "without a long-term creep test:",
        ),
        steps(
            "Three bars of one cast are prepared. The first is carburised without load. The second "
            f"is carburised under a steady tension below its yield stress of {BULK_YIELD:.0f} MPa. "
            "The third is carburised without load and is then held under the same tension for the "
            "same time.",
            "The load is removed, and the bars are cooled under identical conditions.",
            "The axial stress in the layer is measured, for example by X-ray diffraction.",
        ),
        text(
            "The first bar provides the stress due to swelling and cooling, and the third is",
            "expected to give almost the same value. The second bar is expected to show a larger",
            "compressive",
            f"stress, by the amount given by @eq:left. For a layer with an area fraction of "
            f"{100 * fraction:.0f} %",
            f"this is {share:.2f} times the applied tension, if the creep strain of the bulk is",
            "small. Creep transfers stress from the bulk to the layer and thereby reduces the",
            f"residual compression. For the wall at 120 MPa @eq:left gives {whole(-120 * share)}",
            f"MPa, and the computed values are {whole(off)} MPa after 25 000 hours and",
            f"{whole(under)} MPa after 250 000 hours, against {whole(before)} MPa for a",
            "pre-carburised layer. According to the total form the second bar would give the",
            "same result as the third.",
        ),
        text(
            "The result depends on the elastic modulus of the layer, which should be measured on",
            "the same bars. A smaller compression than that computed with the rate form would",
            "indicate that part of the new stiffness was under stress when it formed. A larger",
            "compression would indicate that the new phase replaced material that carried",
            "stress, in which case the stress of the layer in service is lower than computed",
            "here.",
        ),
    ]
