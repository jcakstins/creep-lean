"""Section 4: application of the general results to a carburised layer."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, percent_more, proof, sig, text

import figures
from facts import facts, no_more, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    layer = f.layer
    used = layer["used_ductility_at_edge"]
    first, second = f.tests["spacings"]
    return [
        "## Application to a carburised layer {#sec:layer}",
        text(
            "A layer of depth $t_L$ has the ductility $epsilon_(f L)$ and, at equal stress, a",
            "creep rate that is lower than that of the bulk by the factor $k$, with the same",
            "exponent $n$. It is bonded to the bulk. Before the crack arrives, the two regions",
            "therefore have the same creep rate, and in steady-state creep the more",
            "creep-resistant layer carries the higher stress [@cakstins2026b]. The creep powers of",
            "the layer and of the bulk are $p_L$ and $p_B$. The numerical values are those of",
            "@tbl:inputs.",
        ),
        "### Creep power in the layer {#sec:which}",
        tb.equation(
            "(p_L) / (p_B) = k^(1 \\/ n) = M, quad quad "
            '(p_L) / (p " of the layer\'s law at the bulk stress") = k^(1 + 1 \\/ n)',
            label="eq:powers",
        ),
        n.statement(
            "powers",
            """Let layer and bulk creep by power laws with the same exponent $n > 0$, the creep
            rate of the layer being lower by the factor $k$ at the same stress. At a common creep
            rate above zero the ratio of the creep power of the layer to that of the bulk is
            $k^(1 \\/ n)$. The ratio of the creep power of the layer to that which results from the
            bulk stress in the creep law of the layer is $k^(1 + 1 \\/ n)$, as in @eq:powers.""",
        ),
        proof(
            "At the same creep rate the stresses are in the ratio $k^(1 \\/ n)$. At the bulk",
            "stress the creep law of the layer also gives a creep rate that is too low by the",
            "factor $k$.",
        ),
        text(
            "**Interpretation.** For a crack much shallower than the layer, the use of bulk",
            "properties throughout gives a $C^*$ that is too low by a factor of",
            f"{sig(layer['bulk_properties'], 3)}, and a growth rate that is too low by a factor of",
            f"{sig(layer['bulk_properties_growth'], 2)} if the ductility is that of the layer.",
            "This error is small. The bulk stress in combination with the creep law of the layer",
            f"gives a $C^*$ that is too low by a factor of {sig(layer['nominal_stress'], 2)}, and",
            "a growth rate that is too low by a factor of",
            f"{sig(layer['nominal_stress_growth'], 2)}. The creep law of the layer must not be",
            "used without the stress of the layer.",
        ),
        "### Growth from the layer into the bulk {#sec:through}",
        text(
            "The use of the creep power at the depth of the tip is exact for a crack much",
            "shallower than the layer. It underestimates $C^*$ as the tip approaches the",
            "interface, because the bulk ahead of the tip creeps faster and permits a larger crack",
            f"opening. $C^*$ is {percent_more(f.layered(0.5))} % higher at half the depth of the",
            f"layer and {percent_more(f.layered(0.95))} % higher at 0.95 of it. Beyond the",
            f"interface it is still {percent_more(f.layered(1.05))} % higher at 1.05 of the depth",
            f"of the layer and decreases to {percent_more(f.layered(4.0))} % at four layer depths",
            "(@fig:layer). For the growth rate this is a factor of at most",
            f"{no_more(f.layered(0.95) ** f.q, 3)} at the depths computed. The effect increases",
            "with $M$.",
        ),
        text(
            "At the interface the growth rate decreases by the ratio of the ductilities times",
            "$M^q$. With the ductilities of @tbl:inputs this is a factor of",
            f"{sig(layer['slowing'], 2)}. With a layer ductility equal to the bulk value divided",
            "by 3.5, the reduction advised in [@chevalier2018] for the lower-bound ductility, it",
            f"is {sig(layer['slowing_advised'], 2)}. By {n.name('arrest')} neither constitutes an",
            "arrest.",
        ),
        tb.figure(
            figures.layer(f),
            caption=(
                "C* of a single crack that grows through a more creep-resistant layer, relative "
                "to the value obtained from the creep power at the depth of its tip, for n = "
                f"{f.results['exponent']:g} and M = {sig(layer['stress_ratio'], 3)}."
            ),
            label="fig:layer",
        ),
        "### Layer penetration and ductility exhaustion {#sec:first}",
        tb.equation(
            "(epsilon^c) / epsilon_f = (dot(epsilon)^(1 - q)) / (D sigma^q) "
            "integral_(a_0)^b (dif x) / R(x)^q",
            label="eq:used",
        ),
        n.statement(
            "used",
            f"""Let a crack grow as in {n.name("separation")} from $a_0$ to $b$ at a steady
            stress and a steady creep rate, both above zero, in material of uniform ductility
            $epsilon_f$. Let the driving length be positive and continuous in the depth. When
            the crack reaches $b$, the ratio of the creep strain $epsilon^c$ since the start of
            its growth to the ductility is @eq:used, in which $epsilon_f$ does not appear on the
            right-hand side.""",
        ),
        proof(
            "By @eq:balance the time to reach $b$ is proportional to $epsilon_f$. So is the time",
            "to exhaust the ductility. The ratio is independent of $epsilon_f$.",
        ),
        text(
            "**Interpretation.** Halving the ductility of the layer halves both lives and does not",
            "change which ends first. For the stresses, creep rates and layers of the tests of",
            f"@sec:tests, with an initial crack of {f.results['first_depth']:g} mm, a crack",
            "penetrates the layer when the creep strain since the start of growth is",
            f"{sig(100 * min(u['least'] for u in used), 1)} to",
            f"{sig(100 * max(u['most'] for u in used), 1)} % of the ductility of the layer. Under",
            "these conditions a layer that contains a crack is penetrated long before it would",
            "fail by ductility exhaustion. The life of the layer is then the time to initiation of",
            "the first crack, which is not modelled here.",
        ),
        "### Crack array and single crack {#sec:row}",
        text(
            "Many cracks form in carburised specimens. At the spacings of the tests,",
            f"{sig(first, 2)} and {sig(second, 2)} mm, @eq:limits gives a single crack",
            f"{sig(0.2, 1)} mm deep a growth rate {span(f.isolated(0.2))} times that of a crack in",
            f"the array, and at 0.4 mm {span(f.isolated(0.4))} times. Growth measured on specimens",
            "with many cracks can therefore underestimate the growth of a single crack in a",
            "component.",
        ),
    ]
