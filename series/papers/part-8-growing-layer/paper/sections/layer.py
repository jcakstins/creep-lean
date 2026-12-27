"""Section 4: what more can be proved for a layer in tension."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, closing, proof, sig, text

import figures
import schematic
import tables
from facts import facts, thousands, whole
from part7.carburised import (
    BULK_MODULUS,
    BULK_YIELD,
    EXPONENT,
    LAYER_DUCTILITY,
    LAYER_MODULUS,
    LAYER_SLOWER,
    LAYER_YIELD,
)
from part8.thin import STIFFER


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    steady = f.results["thin layer"]["steady stress"]
    bars = f.results["bars above yield"]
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
            "takes the rest and has the stress $sigma_B$. Time counts from when the load has come,",
            "and from then on no stress and no strain jumps. Together they carry the steady mean",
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
            """The layer is as the metal when the load comes, $sigma_L (0) = P$. After that the
            metal only creeps, at the rate $f_B$, which depends on its stress alone and does not
            fall with it. Below the stress $P$ the inelastic rate $r_L$ of the layer is at
            most $f_B (P)$, and above a stress $s >= P$ it is at least the rate of the metal beside
            a layer at $s$. Then $P <= sigma_L <= s$ at all times, whatever the course of the
            modulus, the yield stress and the creep rate of the layer.""",
        ),
        proof(
            "If $sigma_L$ were below $P$, the metal would be above $P$ and $r_B$ at least $r_L$.",
            "By @eq:layer-stress $sigma_L$ would not fall any further. If it were above $s$, the",
            "metal would be below its stress beside a layer at $s$ and $r_B$ at most $r_L$, and",
            "$sigma_L$ would not rise any further. The comparison of Part I makes this exact",
            "[@cakstins2026].",
        ),
        text(
            "The stress $s$ is that of the finished layer in steady creep, where it creeps as fast",
            "as the metal beside it, or its yield stress if that is lower. If the creep rate of",
            "the finished layer does not fall with stress, the steady stress meets the condition:",
            "above it the finished layer creeps no more slowly than at $s$. A layer that has not",
            "changed yet creeps at least as fast.",
        ),
        "### A layer that forms under load never leads {#sec:lag}",
        n.statement(
            "lag",
            """Let the conditions of the last result hold, and let the moduli grow on any course.
            Let $c_L$ be the inelastic strain that the layer has gained since the load came, and
            $epsilon - epsilon_0$ the strain that the section has gained since then. Then at all
            times""",
            """$display((sigma_L - P) / (E_L (t)) <= (epsilon - epsilon_0) - c_L <= (s - P) /
            (E_L (0)) - (s - sigma_L) / (E_L (t)))$ $quad$ and $quad$ $display(c_L <= epsilon -
            epsilon_0 <= t thin f_B (P) .)$""",
            """So the layer lags the section by at most $(s - P) \\/ E_L (0)$.""",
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
            "the last term lies between 0 and $(s - P)(kappa(0) - kappa(t))$. A jump of $kappa$",
            "adds $(sigma_L - P) Delta kappa$ to the integral in the same way. That gives the",
            "first two inequalities. For the others, the metal carries $sigma_B <= P$, so it",
            "creeps at most at the rate $f_B (P)$, and the same integration by parts shows that it",
            "gains no elastic strain.",
        ),
        text(
            "$t thin f_B (P)$ is the creep strain of the same section *without* a layer. So the",
            "layer creeps no more than the plain metal would have done, and the section stretches",
            "no more. For one constant modulus this is in Part III [@cakstins2026c]. The author's",
            "thesis found in its finite element runs of a tube joint that the creep strain of a",
            "layer that forms in service never exceeds that of the plain tube [@cakstins2020]. For",
            "a straight section in steady tension this is a theorem, under the conditions above.",
        ),
        n.statement(
            "usual",
            """Let the conditions of the last theorem hold. The creep rate of the layer is not
            negative and no more than its inelastic rate, and its ductility may change but stays at
            least $delta > 0$. Then the creep damage of the layer is at most""",
            "$display((epsilon - epsilon_0) / delta <= (t thin f_B (P)) / delta .)$",
            """Two more cases have a bound of this kind. (a) The layer forms under load while the
            moduli grow, and may even creep faster than the metal beside it. If the inelastic rates
            of both are never above $F$, a law that does not fall with stress, each at its own
            stress, then $c_L <= t thin F(P)$. (b) The finished layer is there before the load and
            starts at a stress between $P$ and $s$. The metal creeps by $f_B$ as before. The moduli
            do not change, and the layer creeps no faster than the metal beside it as long as its
            stress is at most $s$. Then its stress never falls below the first one, and $c_L <=
            epsilon - epsilon_0 <= t thin f_B (P)$.""",
        ),
        proof(
            f"The damage is at most $c_L \\/ delta$, and {n.name('lag')} bounds $c_L$. (a) As long",
            "as $sigma_L <= P$, the rate $r_L$ is at most $F(P)$. When $sigma_L > P$, the metal",
            "has less than $P$, and by @eq:layer-stress the rate is $r_L = r_B - K dot(sigma)_L <=",
            "F(P) - K dot(sigma)_L$. As $K$ never grows, the sum of $c_L$",
            "and $K max(sigma_L - P, 0)$ grows at most at the rate $F(P)$. (b) If the stress of",
            "the layer fell below its first value, it would be below $s$, and the layer would",
            "creep no faster than the metal and lose no more stress. So its stress and its elastic",
            "strain never fall below the first ones, it creeps no more than the section stretches,",
            "and the metal carries at most $P$.",
        ),
        text(
            "The right side is the usual assessment: the creep strain of the plain metal over the",
            "least ductility of the layer. *For a layer that forms in a straight section under a",
            "steady tension it is safe.* Of the layer one has to know its ductility and that it",
            "creeps no faster than the metal at the same stress. If even that is open, take the",
            "fastest metal for both. By (b) the assessment is also safe for a stiffer layer that",
            "was there before a load that stays elastic, if this gives it no more than the stress",
            "$s$ and if up to $s$ it creeps no faster than the metal beside it.",
        ),
        "### What it costs if the layer was there before the load {#sec:before}",
        n.statement(
            "before",
            """Two sections have the same metal, whose modulus does not change, the same share
            $phi$ of layer and the same load.
            In the first the layer forms under load, as in @sec:lag. Its modulus grows and never
            passes that of the finished layer, and its inelastic rate is always at least that of the
            finished layer at the same stress. In the second the finished layer is there from the
            start and carries the stress $sigma'_L (0) >= P$ when the load has come. Its creep rate
            does not fall with stress, and up to the stress $s$ it creeps no faster than the metal
            beside it. After the load has come, both metals creep by the law $f_B$. Then over the
            whole life""",
            """$display(sigma_L <= sigma'_L)$ $quad$ and $quad$ $display(c'_L - c_L <= K
            (sigma'_L (0) - P) + (1/E_B - 1/E_L) (s - P) ,)$""",
            """with $K$ and $E_L$ of the finished layer. From the time when the first layer is
            finished too, it creeps no more than the second. From then on the second creeps at most
            $K (sigma'_L - sigma_L)$ more, with the two stresses at that time.""",
            """The metal of the second section may also flow on in tension after the load has come,
            if its yield stress rises with its plastic strain. Let $epsilon_p (sigma)$ be the
            plastic strain that a first load up to the stress $sigma$ leaves in the metal, and
            $sigma'_B (0)$ the stress of the metal in the second section when the load has come.
            Then the two inequalities hold with $epsilon_p (P) - epsilon_p (sigma'_B (0))$ added to
            the last right side.""",
        ),
        proof(
            "Suppose that the first layer had more stress than the second. Then the second is",
            "below $s$ and loses no stress. The metal beside the first layer carries less and",
            "creeps no faster, the first layer itself strains at least as fast, and its $K$ is at",
            "least as large. By @eq:layer-stress it gains stress no faster than the second, so it",
            "cannot have got ahead. For the strains, the metal beside the first layer carries at",
            "least as much and creeps at least as fast, so $dot(c)'_L + K dot(sigma)'_L = r'_B <=",
            f"r_B$. Integrate, and use the lag of {n.name('lag')} for the first section. From the",
            "time when both layers are finished, both sections have the same laws, and the same",
            "argument applies. If the metal of the second section flows at the rate $a >= 0$, then",
            "$r'_B <= r_B + a$. This metal never carries more than $P$, so it flows no further",
            "than the load $P$ alone would take it. The metal of the first section reaches $P$",
            "when the load comes and never has more stress again, so it does not flow any further.",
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
            "metal until it has changed, and a finished layer creeps no more than that (b in",
            f"{n.name('usual')}). So if the change takes most of the life, the later layer can",
            f"creep more than one that was hard from the start. {n.name('lag')} still holds for",
            "it.",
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
            "One curve holds for every load, wall and time. A layer that forms at once after the",
            "load starts at $y(0) = 1$, one that was there before at $y(0) = E_L \\/ E_B$.",
            "@fig:thin shows both for the values of @tbl:properties. Two numbers say all:",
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
                "A thin layer in tension, there before the load or formed at once after it, for "
                "every load and time. $x$ is the creep strain of the "
                f"section without a layer over its elastic strain. Drawn for $n = {EXPONENT}$, a "
                f"layer that creeps {LAYER_SLOWER:.0f} times more slowly and a ratio of the moduli "
                f"of {STIFFER:.3f}. The dotted lines give the $x$ of plain Type 316H steel at "
                "550 °C after 250 000 hours at two stresses."
            ),
            label="fig:thin",
        ),
        text(
            "The layer that forms under load creeps less than half as much as the other as long as",
            f"$x$ is below {sig(f.least_ratio, 2)}. The boiler tube of @sec:tube stays below that",
            f"value: the metal at its flank has {whole(f.tube_flank_stress)} MPa when the pressure",
            f"has come, which gives $x = {sig(f.tube_flank_creep, 1)}$ after 250 000 hours.",
        ),
        text(
            "*In a creep test the gap can be much wider.* The stress of a test is usually above",
            f"the yield stress of the metal, which is {BULK_YIELD:.0f} MPa. Then the metal flows",
            "when the load comes, and a layer that is there before takes on stress up to its own",
            f"yield stress, {LAYER_YIELD:.0f} MPa. While this layer relaxes, the metal beside it",
            "takes the load back and flows again, and the layer is strained with it.",
            f"{n.name('before')} bounds both effects. @tbl:bars shows them for a bar with a layer",
            f"that takes the share of the wall in @sec:wall, under {bars[0]['tension']:.0f} MPa.",
            "The layer that was there before the load starts at",
            f"{bars[0]['stress of the layer at the start']:.0f} MPa, with",
            f"{bars[0]['stress of the metal at the start']:.0f} MPa in the metal. The less the",
            f"metal hardens, the more it still has to flow. With {thousands(bars[0]['hardening'])}",
            f"MPa the layer creeps by {bars[0]['creeps more by, %']:.2f} % more than one that",
            "forms at once after the load, which is close to its ductility of",
            f"{100 * LAYER_DUCTILITY:.2f} %. This may be why bars that were carburised first crack",
            "at small strains.",
        ),
        tables.bars(f),
        "### A layer that grows inwards {#sec:inwards}",
        text(
            "So far the whole layer changed at once. In truth it grows from the face into the",
            "metal. Let the section have any number of fibres $j$ with the shares $phi_j$ and one",
            "modulus, which stays the same. Each fibre creeps along its stress and has a creep law",
            "of its own, which changes with time.",
        ),
        n.statement(
            "inwards",
            """When the load has come, all fibres carry the mean stress $P >= 0$. At every time and
            every stress in tension the fibre at the face creeps no faster than any other, and the
            metal at the core, whose law $f_0$ does not change, no more slowly. The laws of these
            two do not fall with stress. Then at all times no fibre is in compression, the face
            carries at least $P$ and no less than any other fibre, the core carries at most $P$,
            and""",
            '$display(c_"face" <= epsilon - epsilon_0 <= t thin f_0 (P) .)$',
        ),
        proof(
            "All fibres start at $P$, and none goes into compression. For if some were there,",
            "their own creep would shorten them and the creep of the others would lengthen the",
            "section. Both make the force of all fibres in compression together smaller, so it",
            "cannot grow from zero. With one modulus $E$, @eq:rate gives $sigma_j - sigma_l = E",
            "(c_l - c_j)$ for any two fibres: the one with less creep strain has more stress. If",
            "the face had crept more than another fibre, it would have less stress and a law that",
            "is no faster, so it could not have come to that. In the same way no fibre creeps more",
            "than the core. The mean of all stresses is $P$, so the face is not below it and the",
            "core not above. Then $E (epsilon -",
            'epsilon_0 - c_"face") = sigma_"face" - P >= 0$, and the core gives the last',
            "inequality.",
        ),
        text(
            "So the layer may grow at any speed, and with any profile in which the face creeps",
            "slowest and the core fastest, as long as the modulus stays the same. The face, where",
            "cracks start, then never creeps more than the plain section.",
        ),
    ]
