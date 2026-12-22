"""Section 6: the general results applied to a carburised layer."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, percent_more, proof, sig, text

import figures
from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    layer, ductility = f.layer, f.results["ductility"]
    used = layer["used_ductility_at_edge"]
    first, second = f.tests["spacings"]
    return [
        "## Application to a carburised layer {#sec:layer}",
        text(
            "A layer of depth $t_L$ has the ductility $epsilon_(f L)$ and creeps $k$ times more",
            "slowly than the bulk at the same stress, with the same exponent $n$. Before the crack",
            "comes, layer and bulk share one creep rate, as in Part II [@cakstins2026b]. The",
            f"numbers are those of Part II, $k = 22$, and a layer ductility of "
            f"{100 * ductility['layer']:.0f} % [@cakstins2020]. For the bulk the measured "
            f"{100 * ductility['bulk']:.0f} % of as-received Type 316H at 550 °C is used "
            "[@zhou2020].",
        ),
        "### Which stress and which creep rate {#sec:which}",
        tb.equation(
            "(p_L) / (p_B) = k^(1 \\/ n) = M, quad quad "
            '(p_L) / (p " of the layer\'s law at the bulk stress") = k^(1 + 1 \\/ n)',
            label="eq:powers",
        ),
        n.statement(
            "powers",
            """At one creep rate the creep power of the layer over that of the bulk is
            $k^(1 \\/ n)$. Over the creep power found by putting the bulk stress into the creep law
            of the layer it is $k^(1 + 1 \\/ n)$, as in @eq:powers.""",
        ),
        proof(
            "At the same creep rate the stresses are in the ratio $k^(1 \\/ n)$. At the bulk",
            "stress the layer's law gives a creep rate $k$ times too low as well.",
        ),
        text(
            "**What it says.** For a crack in the layer, bulk properties throughout give a $C^*$",
            f"that is low by a factor of {sig(layer['bulk_properties'], 3)}, and the growth rate",
            f"with it by {sig(layer['bulk_properties_growth'], 2)}. This is a small error. The",
            "bulk stress with the creep law of the layer gives a $C^*$ that is low by a factor",
            f"of {sig(layer['nominal_stress'], 2)}, and the growth rate with it by",
            f"{sig(layer['nominal_stress_growth'], 2)}. The creep law of the layer must not be",
            "used without the stress of the layer.",
        ),
        "### Through the layer and into the bulk {#sec:through}",
        tb.figure(
            figures.layer(f),
            caption=(
                "C* of a single crack that grows through a stronger layer, over the value from the "
                "creep power at the depth of its tip, for "
                f"n = {f.results['exponent']:g} and M = {sig(layer['stress_ratio'], 3)}."
            ),
            label="fig:layer",
        ),
        text(
            "The rule *use the creep power at the depth of the tip* is exact for a crack much",
            "shallower than the layer. It becomes low as the tip nears the edge, because the",
            f"softer bulk ahead lets the crack open. $C^*$ is {percent_more(f.layered(0.5))} %",
            f"higher at half the depth of the layer and {percent_more(f.layered(0.95))} % higher",
            "just before the edge. Beyond the edge it is still",
            f"{percent_more(f.layered(1.05))} % higher and falls to",
            f"{percent_more(f.layered(4.0))} % at four layer depths (@fig:layer). For growth",
            f"this is a factor of at most {sig(f.layered(0.95) ** f.q, 2)}, over a short",
            "distance. The effect grows with $M$.",
        ),
        text(
            "At the edge the growth rate falls by the ratio of the ductilities times $M^q$. With",
            f"the ductilities above this is a factor of {sig(layer['slowing'], 2)}. With a layer",
            "ductility of the bulk value divided by 3.5, the reduction advised in",
            "[@chevalier2018] for the lower-bound ductility, it is",
            f"{sig(layer['slowing_advised'], 2)}. By {n.name('arrest')} neither is an arrest.",
        ),
        "### Does the crack or the used-up ductility come first? {#sec:first}",
        tb.equation(
            "(epsilon^c) / epsilon_f = (dot(epsilon)^(1 - q)) / (D sigma^q) "
            "integral_(a_0)^b (dif x) / R(x)^q",
            label="eq:used",
        ),
        n.statement(
            "used",
            """A crack grows from $a_0$ to $b$ at a steady stress and creep rate in material of
            uniform ductility $epsilon_f$. When it arrives, the creep strain over the ductility is
            @eq:used, in which $epsilon_f$ does not appear on the right.""",
        ),
        proof(
            "By @eq:balance the time to reach $b$ is in proportion to $epsilon_f$. So is the time",
            "to use up the ductility. The ratio is free of it.",
        ),
        text(
            "**What it says.** Halving the ductility of the layer halves both lives. It does not",
            "change which comes first. For the stresses, creep rates and layers of the tests of",
            f"@sec:tests, with a starting crack of {f.results['first_depth']:g} mm, a crack",
            "crosses the layer when the layer has used",
            f"{sig(100 * min(u['least'] for u in used), 1)} to",
            f"{sig(100 * max(u['most'] for u in used), 1)} % of its ductility. In this model a",
            "layer that holds a crack is crossed long before ductility exhaustion would fail",
            "it. The life of the layer is then the time to form the first crack, which is not",
            "modelled here.",
        ),
        "### Cracks in a row and a crack alone {#sec:row}",
        text(
            "Carburised test pieces form many cracks. The published tests averaged 48 for a test",
            "piece [@eatonmckay2022], which is a spacing of",
            f"{sig(first, 2)} to {sig(second, 2)} mm, depending on how they were counted. At these",
            f"spacings @eq:limits gives a single crack {sig(0.2, 1)} mm deep a growth rate",
            f"{span(f.isolated(0.2))} times that of a crack in the row, and at 0.4 mm",
            f"{span(f.isolated(0.4))} times. Growth measured on test pieces with many cracks can",
            "therefore understate the growth of one crack in a component.",
        ),
    ]
