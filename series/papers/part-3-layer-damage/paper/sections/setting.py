"""Section 2: the model, and the statements of the setting that the two claims use. They are
known or follow in a line or two, so each is given with its reason and without a proof."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    KIT,
    Context,
    bullets,
    text,
)

import schematic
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
    assert max(left["little"]) > max(left["elastic"])
    flow = {
        name: [100 * case["axis_plastic_strain"] for case in group]
        for name, group in (("much", flowed), ("little", little))
    }
    published = study["published_loading_strain"]
    assert all(study["thin_layer_ratio"] <= case["hoop_over_axial_carried"] <= 0 for case in cases)
    assert hoop_at_end < 0.02 * study["load"]
    return [
        "## The model {#sec:setting}",
        text(
            "A section is cut into slices that are joined at their ends. Slice $i$ has",
            "Young's modulus $E_i$, a share $phi_i$ of the cross-section, stress $sigma_i$,",
            "a non-decreasing creep law $f_i$ and creep strain $c_i$ since loading, which is",
            "continuous in time. The slices carry the mean stress $P$ between them and have one",
            "total strain $epsilon$:",
        ),
        tb.figure(schematic.graded_bar(KIT), caption=schematic.GRADED_BAR, label="fig:model"),
        tb.equation(
            "sum_i phi_i sigma_i = P, quad sigma_i / E_i + c_i + m_i = epsilon, quad "
            "D^+ c_i = f_i (sigma_i), quad c_i (0) = 0",
            label="eq:model",
        ),
        text(
            "$D^+$ is the right derivative, and $m_i$ is whatever strain slice $i$ carries",
            "besides elastic and creep strain when the dwell starts, such as plastic strain",
            "from loading. A creep test records $epsilon (t) - epsilon (0)$. Creep damage is",
            "the creep strain rate over the creep ductility, integrated over the dwell. In",
            "the steady state every slice creeps at one rate $dot(epsilon)^*$ under a stress",
            "$sigma_i^*$, which for Norton creep $A_i sigma^n$ is proportional to the creep",
            "strength $kappa_i = A_i^(-1\\/n)$ [@hyde1996]. Part II [@cakstins2026b] bounds",
            "the approach to it by the elastic over-strains at the start of the dwell:",
        ),
        tb.equation(
            'q_i = (sigma_i (0) - sigma_i^*) / E_i, quad a = q_"max" - q_"min", quad '
            "abs(sigma_i (t) - sigma_i^*) <= E_i a",
            label="eq:part2",
        ),
        text(
            "The five statements below belong to this setting. Each is known or follows in a",
            "few lines, none is claimed as new, and each is machine-checked (Appendix B).",
            "Appendix C gives the steps.",
        ),
        bullets(
            n.line(
                "slice-strain",
                "$c_i (t) = epsilon (t) - epsilon (0) - (sigma_i (t) - sigma_i (0)) \\/ E_i$:",
                "the strain the specimen has gained, plus the elastic strain the slice has",
                "shed. It is the second relation of @eq:model at time $t$ less the same at",
                "the start.",
            ),
            n.line(
                "measured",
                "$abs(c_i (t) - (epsilon (t) - epsilon (0)) - q_i) <= a$, from the line above",
                "and @eq:part2. A creep test on a layered specimen records the creep strain",
                "of the layer to within $abs(q_i) + a$.",
            ),
            n.line(
                "order",
                "If the ductilities $d_i$ do not depend on stress or rate and",
                "$d_i + 2 a <= d_j$, slice $i$ reaches unit damage no later than slice $j$.",
                "The creep strengths enter only through $a$. Slices whose ductilities are closer",
                "than $2 a$ can crack in the other order.",
            ),
            n.line(
                "bar-steady",
                "In a solid round bar that creeps at one axial rate without change of",
                "volume, the radial and hoop creep rates are equal, so by the flow rule of",
                "Levy and Mises, with a positive creep rate at every radius, and by",
                "equilibrium with a free surface the radial and hoop stresses are zero, for",
                "any variation of the creep law with depth, a jump at the edge of a layer",
                "included.",
            ),
            n.line(
                "thin-layer",
                "Let a thin layer and its core have the same modulus $E$ and Poisson's ratio",
                "$nu$. Let the inelastic strain of each have come with a",
                "sideways contraction of one half, as strain from uniaxial flow does. A layer",
                "that carries the axial stress",
                "$sigma_z$ on a core at $sigma_B$ then has the hoop stress",
                "$- (1 - 2 nu) (sigma_z - sigma_B) \\/ (2 - nu)$, which is $4 \\/ 17$ of the",
                "difference for $nu = 0.3$. This is the state after a loading in which the core",
                "yields and the layer stays elastic. A layer that yields or creeps under both",
                "stresses contracts sideways by another amount, and the formula no longer",
                "holds.",
            ),
        ),
        text(
            f"{n.name('bar-steady')} says that in the steady state slices joined only at",
            "their ends are enough for a round test bar. Before it they leave out a radial and",
            "a hoop stress. Solved as rings with all three stresses for the four published",
            f"layers at {study['load']:.0f} MPa, the hoop compression at the surface peaks",
            f"at {span(hoop)} MPa, is below {upper(hoop_at_end)} MPa by",
            f"{100 * study['dwell_strain']:g} % creep strain, and leaves the damage counted",
            "at the surface with Spindler's multiaxial factor [@spindler2004] at",
            f"{span(damage, 3)} times the uniaxial count. The",
            "finite-element analyses of [@cakstins2020] also found little effect on the ductility.",
            "This is not a finding.",
        ),
        text(
            "How large the compression is depends on how much the specimen flows on loading. It is",
            f"{span(left['elastic'])} MPa where the specimen is loaded elastically or the layer",
            "hardens after loading. Where the specimen yields, core and layer flow together by the",
            "rule of von Mises, here along the tensile curve of the bulk in [@cakstins2020] scaled",
            f"by the strength of each ring. The bar then flows by {span(flow['much'])} % on",
            f"loading, and at most {upper(max(left['much']))} MPa of compression is left. Some of",
            f"the published tests at {study['load']:.0f} MPa flowed less: the range is",
            f"{span(published)} %. With a tensile curve {study['stronger_curve']:g} times as high",
            f"the bar flows by {span(flow['little'])} %, and the compression is",
            f"{span(left['little'])} MPa, about as much as after elastic loading. Where the bar",
            "has flowed by more than one per cent and the layer then sheds load in the dwell, the",
            f"hoop stress at the surface can turn to a tension, here of at most {upper(tension)}",
            "MPa.",
        ),
    ]
