"""Section 2: the governing equations and the preliminary results. These are known or follow in a
line or two, so each is given with its reason and without a proof."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    KIT,
    Context,
    bullets,
    sig,
    text,
)

import schematic
import tables
from facts import span, upper


def section(paper: Context) -> list:
    n = paper.numbered
    study = paper.results["sideways_stress"]
    cases = [case for row in study["rows"] for case in row["cases"].values()]
    hoop = [-case["surface_hoop_lowest"] for case in cases]
    hoop_at_end = max(abs(case["surface_hoop_at_end"]) for case in cases)
    damage = [d["surface"] for case in cases for d in case["damage_over_uniaxial"].values()]
    named = [item for row in study["rows"] for item in row["cases"].items()]
    little = [case for name, case in named if "stronger curve" in name]
    flowed = [case for name, case in named if "plastically" in name and case not in little]
    elastic = [case for case in cases if case not in flowed and case not in little]
    tension = max(case["surface_hoop_highest"] for case in cases)
    assert all(case["surface_hoop_highest"] < 2.0 for case in elastic + little)
    left = {
        name: [-case["surface_hoop_lowest"] for case in group]
        for name, group in (("elastic", elastic), ("much", flowed), ("little", little))
    }
    assert max(left["much"]) < min(left["little"]) < min(left["elastic"])
    assert min(left["elastic"]) < max(left["little"]) < max(left["elastic"])
    flow = {
        name: [100 * case["axis_plastic_strain"] for case in group]
        for name, group in (("much", flowed), ("little", little))
    }
    published = study["published_loading_strain"]
    assert all(study["thin_layer_ratio"] <= case["hoop_over_axial_carried"] <= 0 for case in cases)
    assert hoop_at_end < 0.02 * study["load"]
    return [
        "## Parallel-slice model of a carburised specimen {#sec:setting}",
        text(
            "@tbl:symbols lists the symbols. Those used within a single result or proof are",
            "defined there.",
        ),
        tables.symbols(n),
        "### Governing equations",
        text(
            "The cross-section is divided into slices that are joined at their ends (@fig:model).",
            "Slice $i$ has Young's modulus $E_i$, the area fraction $phi_i$, the stress $sigma_i$,",
            "a non-decreasing creep law $f_i$ and the creep strain $c_i$ accumulated since",
            "loading, which is continuous in time. The slices together carry the mean stress $P$",
            "and have a common total strain $epsilon$:",
        ),
        tb.equation(
            "sum_i phi_i sigma_i = P, quad sigma_i / E_i + c_i + m_i = epsilon, quad "
            "D^+ c_i = f_i (sigma_i), quad c_i (0) = 0",
            label="eq:model",
        ),
        text(
            "Here $D^+$ is the right derivative, and $m_i$ is the strain that slice $i$ carries",
            "in addition to elastic and creep strain at the start of the dwell, such as plastic",
            "strain from loading. A creep test records $epsilon (t) - epsilon (0)$. Creep damage",
            "is the ratio of the creep strain rate to the creep ductility, integrated over the",
            "dwell.",
        ),
        tb.figure(schematic.graded_bar(KIT), caption=schematic.GRADED_BAR, label="fig:model"),
        text(
            "In the steady state all slices creep at one rate $dot(epsilon)^*$ under the stresses",
            "$sigma_i^*$. For Norton creep $A_i sigma^n$, with the coefficient $A_i$ of slice $i$",
            "and one exponent $n$, these are proportional to the creep",
            "strength $kappa_i = A_i^(-1\\/n)$ [@hyde1996]. The deviation from the steady state is",
            "bounded by the elastic over-strains $q_i$ at the start of the dwell, through the",
            'spread $a$ between the largest, $q_"max"$, and the smallest, $q_"min"$',
            "[@cakstins2026b]:",
        ),
        tb.equation(
            'q_i = (sigma_i (0) - sigma_i^*) / E_i, quad a = q_"max" - q_"min", quad '
            "abs(sigma_i (t) - sigma_i^*) <= E_i a",
            label="eq:part2",
        ),
        "### Preliminary results",
        text(
            "Of the following five statements, the first three apply to this model, and the last",
            "two concern the radial and hoop stresses that it omits. Each is known or follows in a",
            "few lines, and no novelty is claimed. They are machine-checked (Appendix B), except",
            "for the last sentence of the second and of the third, which are explained with the",
            "derivations in Appendix C.",
        ),
        bullets(
            n.line(
                "slice-strain",
                "$c_i (t) = epsilon (t) - epsilon (0) - (sigma_i (t) - sigma_i (0)) \\/ E_i$:",
                "the strain accumulated by the specimen, plus the elastic strain released by the",
                "slice. This is the second relation of @eq:model at time $t$ less the same",
                "relation at the start.",
            ),
            n.line(
                "measured",
                "$abs(c_i (t) - (epsilon (t) - epsilon (0)) - q_i) <= a$, from",
                f"{n.name('slice-strain')} and @eq:part2. A creep test on a layered specimen",
                "records the creep strain of the layer to within $abs(q_i) + a$.",
            ),
            n.line(
                "order",
                "If the ductilities $d_i$ do not depend on stress or strain rate and",
                "$d_i + 2 a <= d_j$, slice $i$ reaches unit damage no later than slice $j$.",
                "The creep strengths enter only through $a$. Slices whose ductilities differ by",
                "less than $2 a$ can reach unit damage in the reverse order.",
            ),
            n.line(
                "bar-steady",
                "In a solid round bar that creeps at one axial rate without change of",
                "volume, the radial and hoop creep rates are equal. By the Levy-Mises flow rule,",
                "with a positive creep rate at every radius, and by equilibrium with a free",
                "surface, the radial and hoop stresses are therefore zero, for any variation of",
                "the creep law with depth, including a discontinuity at the edge of a layer.",
            ),
            n.line(
                "thin-layer",
                "Let a thin layer and its core have the same modulus $E$ and Poisson's ratio",
                "$nu$. Let the inelastic strain of each be accompanied by a lateral contraction",
                "of one half, as in uniaxial flow. A layer that carries the axial stress",
                "$sigma_z$ on a core at $sigma_B$ then has the hoop stress",
                "$- (1 - 2 nu) (sigma_z - sigma_B) \\/ (2 - nu)$, which in magnitude is",
                "$4 \\/ 17$ of the difference for $nu = 0.3$. This is the state after a loading in",
                "which the core yields and the layer remains elastic. A layer that yields or",
                "creeps under both stresses has a different lateral contraction, and the formula",
                "no longer holds.",
            ),
        ),
        "### Radial and hoop stresses in a round specimen",
        text(
            f"By {n.name('bar-steady')} the parallel-slice model is sufficient for a round",
            "specimen in the steady state. Before the steady state it omits a radial and a hoop",
            "stress. These were computed with a model of concentric rings that includes all",
            f"three stress components, for the four published layers at {study['load']:.0f} MPa,",
            "with a creep strength proportional to hardness, three assumed shapes of the hardness",
            f"profile, a Poisson's ratio of {study['poisson']:g} and a modulus that increases with",
            f"hardness to {sig(paper.results['modulus_ratio'], 3)} times that of the bulk at the",
            "surface [@cakstins2020].",
            f"The hoop compression at the surface has a maximum of {span(hoop)} MPa in the cases",
            f"computed, is below {upper(hoop_at_end)} MPa by {100 * study['dwell_strain']:g} %",
            "creep strain, and leaves the damage at the surface, evaluated with Spindler's",
            "multiaxial factor [@spindler2004] and a constant uniaxial ductility, at",
            f"{span(damage, 3)} times the uniaxial value.",
            "The finite element analyses of [@cakstins2020] also showed a minor influence on the",
            "ductility. No novelty is claimed for this result.",
        ),
        text(
            "The magnitude of the compression depends on the plastic strain on loading. It is",
            f"{span(left['elastic'])} MPa if the specimen is loaded elastically or the layer",
            "hardens after loading. If the specimen yields, core and layer flow together",
            "according to the von Mises flow rule, here along the tensile curve of the bulk in",
            "[@cakstins2020] scaled by the strength of each ring. The plastic strain of the bar",
            f"on loading is then {span(flow['much'])} %, and at most {upper(max(left['much']))}",
            f"MPa of compression remains. Some of the published tests at {study['load']:.0f} MPa",
            f"had a lower plastic strain on loading: the range is {span(published)} %. With a",
            f"tensile curve {study['stronger_curve']:g} times as high the plastic strain is",
            f"{span(flow['little'])} %, and the compression is {span(left['little'])} MPa, which",
            "is of the magnitude found after elastic loading. If the plastic strain on loading",
            "exceeds",
            "one per cent and the layer subsequently sheds load in the dwell, the hoop stress at",
            f"the surface can become tensile, here by at most {upper(tension)} MPa.",
        ),
    ]
