"""Section 4: a uniform layer in place of a graded one, in the steady state."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    proof,
    sig,
    steps,
    text,
)

import tables
from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    results = paper.results
    f = facts(paper)
    exponent = results["uniform_layer_damage"]["stress_exponent"]
    assert exponent == results["stress_modified_ductility"]["stress_exponent"]
    return [
        "## Uniform-layer approximation of a graded layer {#sec:uniform}",
        "### Steady-state stress and damage rate",
        text(
            "The graded layer is replaced in the same section by a uniform layer whose creep",
            "strength is the mean of the creep strengths of its slices, weighted by their areas.",
            "For Norton creep with one exponent the steady-state creep rate of the section is",
            "unchanged [@cakstins2026b], but the stress distribution within the layer is not. If",
            "creep strength is proportional to hardness, the steady-state stress at the surface",
            f"of the published layers is {span(f.surface_stress_factors, 3)} times that of the",
            "uniform layer. With a ductility that decreases with stress as published for another",
            "cast, the steady-state damage rate at the surface is",
            f"{span(f.surface_factors)} times that of the uniform layer (@tbl:uniform). The ranges",
            "cover three assumed shapes of the hardness profile. Before the steady state the",
            "factors are different: after elastic loading of slices with one modulus, all slices",
            "start at the same stress. That the uniform layer is a simplification is stated in the",
            "literature [@hughes2019]; the magnitudes given here were not found in the sources",
            "consulted. In @eq:smde, $dot(D)_i$ is the damage rate of slice $i$, the subscript $U$",
            "denotes the uniform layer, $overline(kappa)$ is its creep strength, and $C$, $n_1$",
            "and $m_1$ are the constants of the ductility.",
        ),
        tb.equation(
            "sigma_i^* / sigma_U^* = kappa_i / overline(kappa), quad "
            "dot(D)_i = (dot(epsilon)^*)^(1 - n_1) (sigma_i^*)^(m_1) / C, quad "
            "dot(D)_i / dot(D)_U = (kappa_i / overline(kappa))^(m_1)",
            label="eq:smde",
        ),
        n.statement(
            "stress-modified",
            """Let every slice creep by Norton's law with one exponent. Compare a layer made
            of slices with a uniform layer that takes the place of the whole layer, in the same
            section under the same load. Let the slices and the uniform layer have one
            stress-modified ductility $C dot(epsilon)^(n_1) sigma^(-m_1)$ [@spindler2006]. In the
            steady state the ratios of the stress $sigma_i^*$ and the damage rate $dot(D)_i$ of
            slice $i$ to those of the uniform layer, denoted by a subscript $U$, are given by
            @eq:smde. The strength of the uniform layer
            $overline(kappa)$ is the mean of the $kappa_i$ of the layer, weighted by area. For
            $m_1 >= 0$ the ratio of the damage rates is at least one in the strongest slice.""",
        ),
        proof(
            "In the steady state every slice creeps at $dot(epsilon)^*$ under a stress",
            "proportional to $kappa_i$, and the uniform layer has the same creep rate",
            "[@cakstins2026b]. Division of this rate by the ductility gives the damage rates.",
            "A mean does not exceed its largest member.",
        ),
        tables.uniform(results),
        "### Assumptions of the computed factors",
        text(
            "The ratios of @eq:smde are proved in Lean for the steady state of a bulk that",
            "carries the layer. The magnitudes are computed and rest on four assumptions that",
            "are not established.",
        ),
        steps(
            "*Creep strength proportional to hardness.* This assumption has no direct support. "
            "Mehmanparast and co-authors pre-compressed Type 316H steel by 8 %, which increased "
            "its proof stress at 550 °C from 170 to about 257 MPa, that is by half "
            "[@mehmanparast2013]. Their creep curves at 300 MPa, read visually from their Figure "
            "1(b) for the present work, give a minimum creep rate lower than that of the "
            "as-received material by a factor of slightly more than two. For a stress exponent "
            "near ten this is an increase of less than a tenth in creep strength. Strain hardening "
            "is not equivalent to hardening by carbon, but the example shows that the "
            "proportionality cannot be presumed. A weaker dependence on hardness would lower both "
            "factors.",
            "*Shape of the hardness profile.* Only the peak hardness and the carburised depth are "
            "published for these layers. The ranges cover a linear, an exponential and an "
            "error-function shape between them.",
            f"*Stress exponent of the ductility.* The value $m_1 = {sig(exponent, 2)}$ was fitted "
            "by Spindler to another cast at 570 to 700 °C [@spindler2006]. The rate exponent $n_1$ "
            "cancels between slices that creep at one rate. If the ductility does not depend on "
            "stress, $m_1 = 0$, and the uniform layer gives an incorrect stress at the surface but "
            "the correct steady-state damage rate.",
            "*One ductility law at every depth.* The slices and the uniform layer have the same "
            "ductility constants. If the constant $C$ is lower at the surface than in the uniform "
            "layer, the factor on the damage rate is higher in proportion.",
        ),
    ]
