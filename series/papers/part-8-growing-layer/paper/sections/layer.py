"""Section 4: what more can be proved for a layer in tension."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, closing, proof, sig, text

import figures
import schematic
from facts import facts
from part7.carburised import (
    BULK_MODULUS,
    BULK_YIELD,
    EXPONENT,
    LAYER_MODULUS,
    LAYER_SLOWER,
    LAYER_YIELD,
)
from part8.thin import STIFFER


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    steady = f.results["thin layer"]["steady stress"]
    left = 1e6 * (1 / BULK_MODULUS - 1 / LAYER_MODULUS)
    return [
        "## A layer in tension {#sec:layer}",
        text(
            "For a section in tension the change can be followed exactly, and the results are",
            "sharper than bounds by energy. We take the strip of @fig:problem and hold it",
            "straight.",
        ),
        "### Two metals side by side",
        text(
            "The layer takes the share $phi$ of the area and has the stress $sigma_L$. The metal",
            "takes the rest and has the stress $sigma_B$. Together they carry the steady mean",
            "stress $P$, and both have the strain $epsilon$ of the section:",
        ),
        tb.equation(
            "(1 - phi) sigma_B + phi thin sigma_L = P, quad quad dot(sigma)_B / E_B + r_B = "
            "dot(epsilon) = dot(sigma)_L / E_L + r_L .",
            label="eq:section",
        ),
        text(
            "$E_B$ and $E_L$ are the moduli of the instant and $r_B$ and $r_L$ the rates of the",
            "inelastic strains. The second equation is the rate form @eq:rate. The first gives",
            "$dot(sigma)_B = -phi thin dot(sigma)_L \\/ (1 - phi)$, and so",
        ),
        tb.equation(
            "dot(sigma)_L = (r_B - r_L) / K, quad quad K = 1/E_L + phi / ((1 - phi) E_B) .",
            label="eq:layer-stress",
        ),
        text(
            "*The layer gains stress when it creeps more slowly than the metal, and only then.*",
            "The growth of the modulus is not in this equation. If the layer forms after the load,",
            "the strip is all one metal when it is loaded, and the layer starts at $sigma_L = P$.",
            "If it is there before, it starts higher (@fig:stress), at $sigma_L = E_L P \\/ (phi",
            "E_L + (1 - phi) E_B)$.",
        ),
        tb.figure(
            schematic.section_stress(steady, STIFFER),
            caption=(
                "The stress across the section just after the load has come and at the end. (a) A "
                "stiff layer that is there before the load takes more of it at once. (b) If the "
                "layer forms under load, both start at $P$. In the end both layers carry the "
                f"stress $s$ of steady creep. For a thin layer of Type 316H steel $s = "
                f"{steady:.2f} P$, and the layer in (a) starts at ${STIFFER:.2f} P$. The layer is "
                "drawn thicker than it is."
            ),
            label="fig:stress",
        ),
        n.statement(
            "stress",
            """The layer is as the metal when the load comes, $sigma_L (0) = P$. The creep rate
            $f_B$ of the metal does not fall with stress. Below $P$ the layer strains no faster
            than the metal would, and above a stress $s >= P$ no more slowly than the metal does
            beside a layer at $s$. Then $P <= sigma_L <= s$ at all times, whatever the course of the
            modulus, the yield stress and the creep rate of the layer.""",
        ),
        proof(
            "If $sigma_L$ fell below $P$, the metal would be above $P$ and strain faster than the",
            "layer. By @eq:layer-stress $sigma_L$ would rise. If it rose above $s$, the metal",
            "would be below its stress beside a layer at $s$ and strain more slowly than the",
            "layer, and $sigma_L$ would fall. The comparison of Part I makes this exact",
            "[@cakstins2026].",
        ),
        text(
            "The stress $s$ is that of the finished layer in steady creep, or its yield stress if",
            "that is lower.",
        ),
        "### A layer that forms under load never leads {#sec:lag}",
        n.statement(
            "lag",
            """Let the conditions of the last result hold, and let the moduli grow on any course.
            Let $c_L$ be the inelastic strain of the layer and $epsilon - epsilon_0$ the strain
            that the section has gained since it was loaded. Then at all times""",
            """$display((sigma_L - P) / (E_L (t)) <= (epsilon - epsilon_0) - c_L <= (s - P) /
            (E_L (0)))$ $quad$ and $quad$ $display(c_L <= epsilon - epsilon_0 <= t thin f_B
            (P) .)$""",
        ),
        proof(
            "By @eq:section the section gains on the layer at the rate $dot(epsilon) - r_L =",
            "dot(sigma)_L \\/ E_L$. Write $kappa = 1 \\/ E_L$ and integrate by parts:",
            end=False,
        ),
        tb.equation(
            "integral_0^t kappa thin dot(sigma)_L dif t = kappa(t) (sigma_L - P) - integral_0^t "
            "(sigma_L - P) dot(kappa) dif t .",
        ),
        closing(
            f"Here $0 <= sigma_L - P <= s - P$ by {n.name('stress')}, and $dot(kappa) <= 0$. So",
            "the last term lies between 0 and $(s - P)(kappa(0) - kappa(t))$. That gives the first",
            "two inequalities. For the others, the metal carries $sigma_B <= P$, so it creeps at",
            "most at the rate $f_B (P)$, and the same integration by parts shows that it gains no",
            "elastic strain.",
        ),
        text(
            "$t thin f_B (P)$ is the creep strain of the same section *without* a layer. So the",
            "layer creeps less than the plain metal would have done, and the section does too. For",
            "one constant modulus this is in Part III [@cakstins2026c]. The author's thesis found",
            "in its finite element runs of a tube joint that the creep strain of a layer that",
            "forms in service never exceeds that of the plain tube [@cakstins2020]. In tension",
            "this is a theorem.",
        ),
        n.statement(
            "usual",
            """The creep rate of the layer is no more than its inelastic rate, and its ductility
            may change but stays at least $delta$. Then the creep damage of the layer is at most""",
            "$display((epsilon - epsilon_0) / delta <= (t thin f_B (P)) / delta .)$",
        ),
        text(
            "The right side is the usual assessment: the creep strain of the plain metal over the",
            "least ductility of the layer. *For a layer that forms under a steady tension it is",
            "safe*, and nothing about the layer but its ductility has to be known.",
        ),
        "### What it costs if the layer was there before the load {#sec:before}",
        n.statement(
            "before",
            """Two sections have the same metal and the same load. In the first the layer forms
            under load, as in the last results, and always strains at least as fast as the finished
            layer would. In the second the finished layer is there from the start and carries the
            stress $sigma'_L (0) >= P$ when the load has come. It creeps no faster than the metal
            beside it as long as its stress is below $s$. Then over the whole life""",
            """$display(sigma_L <= sigma'_L)$ $quad$ and $quad$ $display(c'_L - c_L <= K
            (sigma'_L (0) - P) + (1/E_B - 1/E_L) (s - P) ,)$""",
            """with $K$ and $E_L$ of the finished layer. From the time when the first layer is
            finished too, it also creeps less than the second, and from then on by at most $K
            (sigma'_L - sigma_L)$, with the two stresses at that time.""",
        ),
        proof(
            "Suppose that the first layer had more stress than the second. Then the second is",
            "below $s$ and still gains stress. The metal beside the first layer carries less and",
            "creeps more slowly, the first layer itself strains faster, and its $K$ is larger. By",
            "@eq:layer-stress it gains stress more slowly than the second, so it cannot have got",
            "ahead. For the strains, the metal beside the first layer carries more and creeps",
            "faster, so $dot(c)'_L + K dot(sigma)'_L = r'_B <= r_B$. Integrate, and use the lag of",
            f"{n.name('lag')} for the first section. For the last part both sections have the same",
            "laws from that time on, and the same argument applies.",
        ),
        text(
            "If the load of the second section stays elastic, $K (sigma'_L (0) - P) = P (1 \\/ E_B",
            "- 1 \\/ E_L)$ (Appendix B), and the right side is",
        ),
        tb.equation("s (1/E_B - 1/E_L) ,"),
        text(
            "the strain by which the two metals alone would differ under the stress $s$. For Type",
            f"316H steel this is {left:.2f} millionths for each MPa. *So being there before the",
            "load costs the layer a fixed strain at most, however long the service and however the",
            "layer forms.* This strain is large beside the creep strain in service, which is",
            "small, and small beside that of a long test.",
        ),
        text(
            "The theorem does not say that the later layer always creeps less. It creeps as plain",
            "metal until it has changed. If that takes most of the life, it can creep more than a",
            f"layer that was hard from the start. {n.name('lag')} still holds for it.",
        ),
        "### A thin layer, without units {#sec:thin}",
        text(
            "Let the layer be so thin that the metal keeps the stress $P$. Let both metals creep",
            "at a rate $sigma^n$ times a constant, and the layer $s_c$ times more slowly at one",
            'stress. Count time by the creep strain $c_"plain"$ that the plain section has then,',
            "over its elastic strain, and measure the stress of the layer by $P$:",
        ),
        tb.equation(
            'x = c_"plain" / (P \\/ E_B), quad y = sigma_L / P, quad quad (dif y) / (dif x) = E_L '
            "/ E_B (1 - y^n / s_c), quad quad c_L / (P \\/ E_B) = x - E_B / E_L (y - y(0)) .",
            label="eq:thin",
        ),
        text(
            "One curve holds for every load, wall and time. A layer that forms under load starts",
            "at $y(0) = 1$, one that was there before at $y(0) = E_L \\/ E_B$. @fig:thin shows",
            "both for the values of @tbl:properties. Two numbers say all:",
        ),
        bullets(
            "*At first*, while $x$ is small, the stresses have not moved. The two layers creep at "
            "rates whose ratio is $(E_L \\/ E_B)^n$. Here this is "
            f"${STIFFER:.3f}^{EXPONENT} = {sig(f.apart_at_first, 2)}$. A modulus that is "
            f"{100 * (STIFFER - 1):.0f} % higher does so much because the exponent is so high.",
            "*In the end*, when $x$ is large, both layers creep as fast as the metal, and their "
            "creep strains differ by $P (1 \\/ E_B - 1 \\/ E_L)$.",
        ),
        tb.figure(
            figures.thin_layer(f),
            caption=(
                "A thin layer in tension, for every load and time. $x$ is the creep strain of the "
                f"section without a layer over its elastic strain. Drawn for $n = {EXPONENT}$, a "
                f"layer that creeps {LAYER_SLOWER:.0f} times more slowly and a ratio of the moduli "
                f"of {STIFFER:.3f}. The dotted lines give the $x$ of plain Type 316H steel at "
                "550 °C after 250 000 hours at two stresses."
            ),
            label="fig:thin",
        ),
        text(
            "The layer that forms under load creeps less than half as much as the other as long as",
            f"$x$ is below {sig(f.least_ratio, 2)}. A boiler tube works far below that value.",
        ),
        text(
            "*In a creep test the gap can be much wider.* The stress of a test is usually above",
            f"the yield stress of the metal, which is {BULK_YIELD:.0f} MPa. Then the metal flows",
            "when the load comes, and a layer that is there before takes on stress up to its own",
            f"yield stress, {LAYER_YIELD:.0f} MPa. {n.name('before')} covers this: $sigma'_L (0)$",
            "is that stress. This may be why bars that were carburised first crack at small",
            "strains.",
        ),
        "### A layer that grows inwards {#sec:inwards}",
        text(
            "So far the whole layer changed at once. In truth it grows from the face into the",
            "metal. Let the section have any number of fibres $j$ with the shares $phi_j$, one",
            "modulus, and a creep law of its own in each, which changes with time.",
        ),
        n.statement(
            "inwards",
            """At every time and stress the fibre at the face creeps no faster than any other, and
            the metal at the core, whose law $f_0$ does not change, no more slowly. Then at all
            times the face carries at least $P$ and no less than any other fibre, the core carries
            at most $P$, and""",
            '$display(c_"face" <= epsilon - epsilon_0 <= t thin f_0 (P) .)$',
        ),
        proof(
            "With one modulus $E$, @eq:rate gives $sigma_j - sigma_l = E (c_l - c_j)$ for any two",
            "fibres: the one with less creep strain has more stress. If the face had crept more",
            "than another fibre, it would have less stress and a slower law, so it could not have",
            "come to that. In the same way no fibre creeps more than the core. The mean of all",
            "stresses is $P$, so the face is not below it and the core not above. Then $E (epsilon",
            "-",
            'epsilon_0 - c_"face") = sigma_"face" - P >= 0$, and the core gives the last',
            "inequality.",
        ),
        text(
            "So the layer may grow at any speed and with any profile of hardness. The face, where",
            "cracks start, never creeps more than the plain section.",
        ),
    ]
