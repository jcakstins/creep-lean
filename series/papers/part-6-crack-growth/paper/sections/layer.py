"""Section 4: the general results applied to a carburised layer."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, percent_more, proof, sig, text

import figures
from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    layer = f.layer
    used = layer["used_ductility_at_edge"]
    first, second = f.tests["spacings"]
    return [
        "## Application to a carburised layer {#sec:layer}",
        text(
            "A layer of depth $t_L$ has the ductility $epsilon_(f L)$ and creeps $k$ times more",
            "slowly than the bulk at the same stress, with the same exponent $n$. It is bonded to",
            "the bulk. Before the crack comes, the two therefore share one creep rate, and in",
            "steady creep the stronger layer carries the higher stress [@cakstins2026b]. The",
            "numbers are those of @tbl:inputs.",
        ),
        "### Which stress and which creep rate {#sec:which}",
        tb.equation(
            "(p_L) / (p_B) = k^(1 \\/ n) = M, quad quad "
            '(p_L) / (p " of the layer\'s law at the bulk stress") = k^(1 + 1 \\/ n)',
            label="eq:powers",
        ),
        n.statement(
            "powers",
            """Let layer and bulk creep by power laws with the same exponent $n > 0$, the layer
            $k$ times more slowly at the same stress. At one creep rate above zero the creep power
            of the layer over that of the bulk is $k^(1 \\/ n)$. Over the creep power found by
            putting the bulk stress into the creep law of the layer it is $k^(1 + 1 \\/ n)$, as in
            @eq:powers.""",
        ),
        proof(
            "At the same creep rate the stresses are in the ratio $k^(1 \\/ n)$. At the bulk",
            "stress the layer's law gives a creep rate $k$ times too low as well.",
        ),
        text(
            "**What it says.** For a crack much shallower than the layer, bulk properties",
            "throughout give a $C^*$",
            f"that is low by a factor of {sig(layer['bulk_properties'], 3)}, and the growth rate",
            f"with it by {sig(layer['bulk_properties_growth'], 2)} if the ductility is that of the",
            "layer. This is a small error. The bulk stress with the creep law of the layer gives a",
            "$C^*$ that is low by a factor",
            f"of {sig(layer['nominal_stress'], 2)}, and the growth rate with it by",
            f"{sig(layer['nominal_stress_growth'], 2)}. The creep law of the layer must not be",
            "used without the stress of the layer.",
        ),
        "### Through the layer and into the bulk {#sec:through}",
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
        tb.figure(
            figures.layer(f),
            caption=(
                "C* of a single crack that grows through a stronger layer, over the value from the "
                "creep power at the depth of its tip, for "
                f"n = {f.results['exponent']:g} and M = {sig(layer['stress_ratio'], 3)}."
            ),
            label="fig:layer",
        ),
        "### Does the crack or the used-up ductility come first? {#sec:first}",
        tb.equation(
            "(epsilon^c) / epsilon_f = (dot(epsilon)^(1 - q)) / (D sigma^q) "
            "integral_(a_0)^b (dif x) / R(x)^q",
            label="eq:used",
        ),
        n.statement(
            "used",
            f"""Let a crack grow as in {n.name("separation")} from $a_0$ to $b$ at a steady stress
            and a steady creep rate, both above zero, in material of uniform ductility
            $epsilon_f$. Let the driving length be positive and continuous in the depth. When the
            crack arrives at $b$, the creep strain $epsilon^c$ since the start of its growth, over
            the ductility, is @eq:used, in which $epsilon_f$ does not appear on the right.""",
        ),
        proof(
            "By @eq:balance the time to reach $b$ is in proportion to $epsilon_f$. So is the time",
            "to use up the ductility. The ratio is free of it.",
        ),
        text(
            "**What it says.** Halving the ductility of the layer halves both lives. It does not",
            "change which comes first. For the stresses, creep rates and layers of the tests of",
            f"@sec:tests, with a starting crack of {f.results['first_depth']:g} mm, a crack",
            "crosses the layer when the creep strain since the start of growth is",
            f"{sig(100 * min(u['least'] for u in used), 1)} to",
            f"{sig(100 * max(u['most'] for u in used), 1)} % of the ductility of the layer. For",
            "these conditions a layer that holds a crack is crossed long before ductility",
            "exhaustion would fail it. The life of the layer is then the time to form the first",
            "crack, which is not modelled here.",
        ),
        "### Cracks in a row and a crack alone {#sec:row}",
        text(
            "Carburised test pieces form many cracks. At the spacings of the tests,",
            f"{sig(first, 2)} and {sig(second, 2)} mm,",
            f"@eq:limits gives a single crack {sig(0.2, 1)} mm deep a growth rate",
            f"{span(f.isolated(0.2))} times that of a crack in the row, and at 0.4 mm",
            f"{span(f.isolated(0.4))} times. Growth measured on test pieces with many cracks can",
            "therefore understate the growth of one crack in a component.",
        ),
    ]
