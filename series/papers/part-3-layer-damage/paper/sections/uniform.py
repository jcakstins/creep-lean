"""Section 4, the second claim: what a uniform layer misstates at the surface."""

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
        "## How much a uniform layer misstates the surface {#sec:uniform}",
        text(
            "**Finding.** Take a uniform layer in place of the graded one in the same section,",
            "with the mean creep strength of its slices, weighted by their areas. It gives",
            "the same steady creep rate (Part II) but not the same stress within the",
            "layer. If creep strength is proportional to hardness, the steady-state stress",
            "at the surface of the published layers is",
            f"{span(f.surface_stress_factors, 3)} times what the uniform layer gives. With a",
            "ductility that falls with stress as published for another cast, the steady damage",
            f"rate at the surface is {span(f.surface_factors)} times what it gives",
            "(@tbl:uniform). The ranges are over three assumed shapes of the hardness profile.",
            "Before the steady state the factors are others: after elastic loading of slices with",
            "one modulus all start at the same stress. That the uniform layer is a simplification",
            "is said publicly [@hughes2019]; these sizes were not found in the sources read.",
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
            steady state the stress $sigma_i^*$ and the damage rate $dot(D)_i$ of slice $i$
            stand to those of the uniform layer, written with a subscript $U$, as in @eq:smde.
            The strength of the uniform layer
            $overline(kappa)$ is the mean of the $kappa_i$ of the layer, weighted by area. For
            $m_1 >= 0$ the factor on the damage rate is at least one in the strongest slice.""",
        ),
        proof(
            "In the steady state every slice creeps at $dot(epsilon)^*$ under a stress",
            "proportional to $kappa_i$, and the uniform layer has the same creep rate",
            "(Part II). Divide the rate by the ductility. A mean cannot exceed its largest",
            "member.",
        ),
        tables.uniform(results),
        text(
            "**Evidence and conditions.** The ratios of @eq:smde are proved in Lean, for the",
            "steady state of a bulk that carries the layer. The sizes are computed, and they",
            "stand on three things that are not established.",
        ),
        steps(
            "*Creep strength proportional to hardness.* This has no direct support. "
            "Mehmanparast and co-authors pre-compressed Type 316H by 8 %, which raised its "
            "proof stress at 550 °C from 170 to about 257 MPa, that is by half "
            "[@mehmanparast2013]. Their creep curves at 300 MPa, read here by eye from "
            "their Figure 1(b), give a minimum creep rate a little over two times lower "
            "than as received, which for a stress exponent near ten is under a tenth in "
            "creep strength. Hardening by strain is not hardening by carbon, but the "
            "example shows that the proportion cannot be taken for granted. A weaker "
            "dependence on hardness would lower both factors.",
            "*The shape of the profile.* Only the peak hardness and the carburised depth "
            "are published for these layers. The ranges are over a linear, an exponential "
            "and an error-function shape between them.",
            f"*The stress exponent of the ductility,* $m_1 = {sig(exponent, 2)}$, which "
            "Spindler fitted to another cast at 570 to 700 °C [@spindler2006]. The rate "
            "exponent $n_1$ cancels between slices that creep at one rate. If the ductility "
            "does not depend on stress, $m_1 = 0$ and the uniform layer misstates the "
            "stress at the surface but not the steady damage rate.",
        ),
    ]
