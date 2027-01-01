"""Section 4: exact results for a straight section under steady tension."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, closing, proof, sig, text

import figures
import schematic
import tables
from facts import facts, lower, thousands, whole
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
        "## Straight section under steady tension {#sec:layer}",
        text(
            "For a section under tension the evolution of the stresses can be followed exactly,",
            "and the results are sharper than the energy bounds. The strip of @fig:problem is",
            "considered, constrained to remain straight.",
        ),
        "### Governing equations",
        text(
            "The layer occupies the area fraction $phi$ and has the stress $sigma_L$. The bulk",
            "occupies the remainder and has the stress $sigma_B$. Time is measured from the",
            "instant after load application, from which all stresses and strains are continuous.",
            "The two regions carry the steady mean stress $P$ and share the strain $epsilon$ of",
            "the section:",
        ),
        tb.equation(
            "(1 - phi) sigma_B + phi thin sigma_L = P, quad quad dot(sigma)_B / E_B + r_B = "
            "dot(epsilon) = dot(sigma)_L / E_L + r_L .",
            label="eq:section",
        ),
        text(
            "$E_B$ and $E_L$ are the current moduli, and $r_B$ and $r_L$ are the inelastic strain",
            "rates. The second equation is the rate form @eq:rate. The first gives $dot(sigma)_B =",
            "-phi thin dot(sigma)_L \\/ (1 - phi)$, and hence",
        ),
        tb.equation(
            "dot(sigma)_L = (r_B - r_L) / K, quad quad K = 1/E_L + phi / ((1 - phi) E_B) .",
            label="eq:layer-stress",
        ),
        text(
            "The stress of the layer increases if and only if its inelastic strain rate is lower",
            "than that of the bulk. The rate of growth of the modulus does not appear in this",
            "equation. If the layer forms after load application, the strip is homogeneous when",
            "it is loaded, and the initial stress of the layer is $sigma_L = P$. In a",
            "pre-carburised strip that is loaded elastically the initial stress is higher",
            "(@fig:stress), $sigma_L = E_L P \\/ (phi E_L + (1 - phi) E_B)$.",
        ),
        tb.figure(
            schematic.section_stress(steady, STIFFER),
            caption=(
                "Stress distribution across the section immediately after load application "
                "(dashed) and at steady state (solid). (a) Pre-carburised layer: the higher "
                "modulus attracts a higher initial stress. (b) Layer formed under load: both "
                "regions start at $P$. Both layers approach the steady-state stress $s$. For a "
                f"thin layer of Type 316H steel $s = {steady:.2f} P$, and the initial stress in "
                f"(a) is ${STIFFER:.2f} P$. The layer thickness is exaggerated."
            ),
            label="fig:stress",
        ),
        n.statement(
            "stress",
            """At load application the layer has the properties of the bulk, $sigma_L (0) = P$.
            Thereafter the bulk deforms by creep only, at the rate $f_B$, which depends on its
            stress alone and does not decrease with it. Below the stress $P$ the inelastic rate
            $r_L$ of the layer is at most $f_B (P)$, and above a stress $s >= P$ it is at least the
            creep rate of the bulk adjacent to a layer at $s$. Then $P <= sigma_L <= s$ at all
            times, for any history of the modulus, the yield stress and the creep rate of the
            layer.""",
        ),
        proof(
            "If $sigma_L$ were below $P$, the stress of the bulk would be above $P$, and $r_B$",
            "would be at least $r_L$. By @eq:layer-stress $sigma_L$ would not decrease further.",
            "If $sigma_L$ were above $s$, the stress of the bulk would be below its value",
            "adjacent to a layer at $s$, $r_B$ would be at most $r_L$, and $sigma_L$ would not",
            "increase further. The comparison lemma of [@cakstins2026] makes this argument",
            "rigorous.",
        ),
        text(
            "The stress $s$ is that of the fully formed layer in steady-state creep, where its",
            "creep rate equals that of the adjacent bulk, or, for a layer that does not harden,",
            "its yield stress if that is lower. If the creep rate of the fully formed layer does",
            "not decrease with stress, the steady-state stress satisfies the condition, since",
            "above it the creep rate of the fully formed layer is not lower than at $s$. The",
            "condition must also hold while the layer forms. It does if the inelastic rate of",
            "the layer is at no time lower than that of the fully formed layer at the same",
            "stress.",
        ),
        "### Creep strain of a layer formed under load {#sec:lag}",
        n.statement(
            "lag",
            f"""Let the conditions of {n.name("stress")} hold, and let the moduli vary along any
            history without a decrease. Let $c_L$ be the inelastic strain accumulated in the layer
            since load application, and $epsilon - epsilon_0$ the strain accumulated in the section
            over the same period. Then at all times""",
            """$display((sigma_L - P) / (E_L (t)) <= (epsilon - epsilon_0) - c_L <= (s - P) /
            (E_L (0)) - (s - sigma_L) / (E_L (t)))$ $quad$ and $quad$ $display(c_L <= epsilon -
            epsilon_0 <= t thin f_B (P) .)$""",
            """The inelastic strain of the layer therefore lags the strain of the section by at most
            $(s - P) \\/ E_L (0)$.""",
        ),
        proof(
            "By @eq:section the difference $(epsilon - epsilon_0) - c_L$ increases at the rate",
            "$dot(epsilon) - r_L = dot(sigma)_L \\/ E_L$. With $kappa = 1 \\/ E_L$, integration",
            "by parts gives",
            end=False,
        ),
        tb.equation(
            "integral_0^t kappa thin dot(sigma)_L dif t = kappa(t) (sigma_L - P) - integral_0^t "
            "(sigma_L - P) dot(kappa) dif t .",
        ),
        closing(
            f"Here $0 <= sigma_L - P <= s - P$ by {n.name('stress')}, and $dot(kappa) <= 0$, so",
            "that the last term lies between 0 and $(s - P)(kappa(0) - kappa(t))$. A",
            "discontinuity of $kappa$ adds $(sigma_L - P) Delta kappa$ to the integral in the",
            "same way. This gives the first two inequalities. For the remaining two, the bulk",
            "carries $sigma_B <= P$ and therefore creeps at a rate of at most $f_B (P)$, and the",
            "same integration by parts shows that its elastic strain does not increase.",
        ),
        text(
            "The quantity $t thin f_B (P)$ is the creep strain of the same section without a",
            "layer. The inelastic strain of the layer and the strain accumulated in the section",
            "thus do not exceed the creep strain of the uncarburised section. For a single",
            "constant modulus the result was given in [@cakstins2026c]. The finite element",
            "analyses of a tube joint in [@cakstins2020] showed that the creep strain of a layer",
            "formed in service did not exceed that of the uncarburised joint. The theorem",
            "establishes this behaviour for a straight section under steady tension, subject to",
            "the stated conditions.",
        ),
        n.statement(
            "usual",
            f"""Let the conditions of {n.name("lag")} hold. The creep rate of the layer is not
            negative and does not exceed its inelastic rate, and its ductility may change but is not
            less than $delta > 0$. Then the creep damage of the layer is at most""",
            "$display((epsilon - epsilon_0) / delta <= (t thin f_B (P)) / delta .)$",
            """A bound of this kind holds in two further cases. (a) The layer forms under load
            while the moduli increase, and its creep rate may exceed that of the adjacent bulk. If
            the inelastic rates of both regions, each at its own stress, do not exceed $F$, a law
            that does not decrease with stress, then $c_L <= t thin F(P)$. (b) The layer is fully
            formed before load application and has an initial stress between $P$ and $s$. The bulk
            creeps according to $f_B$ as before. The moduli are constant, and the inelastic rate of
            the layer does not exceed the creep rate of the adjacent bulk while the stress of the
            layer is at most $s$. Then the stress of the layer does not fall below its initial
            value, and $c_L <= epsilon - epsilon_0 <= t thin f_B (P)$.""",
        ),
        proof(
            f"The damage is at most $c_L \\/ delta$, and {n.name('lag')} bounds $c_L$. (a) While",
            "$sigma_L <= P$, the rate $r_L$ is at most $F(P)$. When $sigma_L > P$, the stress of",
            "the bulk is below $P$, and by @eq:layer-stress the rate is $r_L = r_B - K",
            "dot(sigma)_L <= F(P) - K dot(sigma)_L$. Since $K$ does not increase, the sum of",
            "$c_L$ and $K max(sigma_L - P, 0)$ increases at a rate of at most $F(P)$. (b) If the",
            "stress of the layer fell below its initial value, it would be below $s$. The",
            "inelastic rate of the layer would not exceed the creep rate of the bulk, and the",
            "stress would not decrease further. The stress and the elastic strain of the layer",
            "therefore do not fall below their initial values, its inelastic strain does not",
            "exceed the strain of the section, and the bulk carries at most $P$.",
        ),
        text(
            "The right-hand side is the homogeneous assessment with reduced ductility: the creep",
            "strain of the uncarburised section divided by the minimum ductility of the layer.",
            "For a layer that forms in a straight section under steady tension this assessment",
            "is conservative under the conditions of the corollary. The information required",
            "about the layer is its ductility and the fact that its creep rate does not exceed",
            "that of the bulk at equal stress. If the latter is uncertain, the upper bound of",
            "the creep rate may be used for both regions. By case (b) the assessment is also",
            "conservative for a pre-carburised layer with a higher modulus under a load that",
            "remains elastic, provided that the resulting stress does not exceed $s$ and that up",
            "to $s$ the inelastic rate of the layer does not exceed the creep rate of the",
            "adjacent bulk.",
        ),
        "### Comparison with a pre-carburised layer {#sec:before}",
        n.statement(
            "before",
            """Two sections have the same bulk material, whose modulus is constant, the same area
            fraction $phi$ of the layer and the same load. In the first section the layer forms
            under load, as in @sec:lag. Its modulus increases and does not exceed that of the fully
            formed layer, and its inelastic rate is at all times at least that of the fully formed
            layer at the same stress. In the second section the fully formed layer is present from
            the start and carries the stress $sigma'_L (0) >= P$ immediately after load
            application. Its inelastic rate does not decrease with stress, and up to the stress $s$
            it does not exceed the creep rate of the adjacent bulk. Let $c'_L$ be the inelastic
            strain of this second layer since load application. After load application the bulk of
            both sections creeps according to the law $f_B$. Then at all times""",
            """$display(sigma_L <= sigma'_L)$ $quad$ and $quad$ $display(c'_L - c_L <= K
            (sigma'_L (0) - P) + (1/E_B - 1/E_L) (s - P) ,)$""",
            """with $K$ and $E_L$ of the fully formed layer. From the time at which the first layer
            is also fully formed, its further inelastic strain does not exceed that of the second.
            From that time the further inelastic strain of the second is larger by at most $K
            (sigma'_L - sigma_L)$, with the two stresses at that time.""",
            """The bulk of the second section may also continue to flow plastically in tension after
            load application, if its yield stress increases with its plastic strain. Let $epsilon_p
            (sigma)$ be the plastic strain produced in the bulk material by first loading to the
            stress $sigma$, and $sigma'_B (0)$ the stress of the bulk in the second section
            immediately after load application. Then the two inequalities hold with $epsilon_p (P) -
            epsilon_p (sigma'_B (0))$ added to the last right-hand side.""",
        ),
        proof(
            "Suppose that the stress of the first layer exceeded that of the second. The stress",
            "of the second layer would then be below $s$ and would not decrease. The bulk",
            "adjacent to the first layer would carry a lower stress and creep no faster, the",
            "inelastic rate of the first layer would be at least as high, and its $K$ would be",
            "at least as large. By @eq:layer-stress its stress would increase no faster than",
            "that of the second, so that it cannot have become the higher one. For the strains,",
            "the bulk adjacent to the first layer carries at least the same stress and creeps at",
            "least as fast, so that $dot(c)'_L + K dot(sigma)'_L = r'_B <= r_B$. The result",
            f"follows by integration and the lag of {n.name('lag')} for the first section. From",
            "the time at which both layers are fully formed, the two sections follow the same",
            "laws, and the same argument applies. If the bulk of the second section flows at the",
            "rate $a >= 0$, then $r'_B <= r_B + a$. The stress of this bulk does not exceed $P$,",
            "so that its plastic strain does not exceed that produced by the load $P$ alone. The",
            "bulk of the first section attains $P$ at load application and is not stressed more",
            "highly thereafter, so that it does not flow further.",
        ),
        text(
            "For a layer that deforms by creep only, the inelastic strain is the creep strain.",
            "If the loading of the second section is elastic, $K (sigma'_L (0) - P) = P (1 \\/",
            "E_B - 1 \\/ E_L)$ (Appendix B), and the right-hand side becomes",
        ),
        tb.equation("s (1/E_B - 1/E_L) ,"),
        text(
            "which is the difference between the elastic strains of the two materials at the",
            f"stress $s$. For Type 316H steel this is {left:.2f} microstrain per MPa. The excess",
            "creep strain of a pre-carburised layer is therefore bounded by a fixed strain that",
            "is independent of the duration of service and of the kinetics of the layer formed",
            "under load. This strain is large in comparison with the small creep strains in",
            "service, and small in comparison with those of long-term creep tests.",
        ),
        text(
            "The theorem does not imply that the creep strain of the layer formed under load is",
            "lower at all times. Before its properties change it creeps at the rate of the bulk,",
            f"which a fully formed layer does not exceed (case (b) of {n.name('usual')}). If the",
            "change extends over most of the life, the creep strain of the layer formed under",
            "load can therefore exceed that of a layer that was fully formed from the start.",
            f"{n.name('lag')} remains valid in this case.",
        ),
        "### Dimensionless solution for a thin layer {#sec:thin}",
        text(
            "Let the layer be sufficiently thin that the stress of the bulk remains $P$. Let",
            "both materials creep at a rate proportional to $sigma^n$, and let the creep rate of",
            "the layer be lower by a factor $s_c$ at equal stress. Time is expressed by the creep",
            'strain $c_"plain"$ of the uncarburised section at that time divided by its elastic',
            "strain, and the stress of the layer is normalised by $P$:",
        ),
        tb.equation(
            'x = c_"plain" / (P \\/ E_B), quad y = sigma_L / P, quad quad (dif y) / (dif x) = E_L '
            "/ E_B (1 - y^n / s_c), quad quad c_L / (P \\/ E_B) = x - E_B / E_L (y - y(0)) .",
            label="eq:thin",
        ),
        text(
            "With the steady creep rate $A P^n$ of the uncarburised section, $x$ is the time $t$",
            "divided by the *redistribution time*",
        ),
        tb.equation(
            't_"red" = P / (E_B thin A P^n), quad quad x = t / t_"red" ,', label="eq:redistribution"
        ),
        text(
            "in which the uncarburised section creeps by its elastic strain [@webster1994]. The",
            "normalised solution is independent of the load, the wall thickness and the time",
            "scale. The initial condition is $y(0) = 1$ for a layer that forms immediately after",
            "load application and $y(0) = E_L \\/ E_B$ for a pre-carburised layer. @fig:thin",
            "shows both solutions for the properties of @tbl:properties. Two limits characterise",
            "the behaviour:",
        ),
        bullets(
            "*Initial response.* While $x$ is small the stresses have not redistributed, and "
            "the ratio of the creep rates of the two layers is $(E_L \\/ E_B)^n$. For the "
            f"present properties this is ${STIFFER:.3f}^{EXPONENT} = "
            f"{sig(f.apart_at_first, 2)}$. The strong effect of a modulus that is higher by "
            f"{100 * (STIFFER - 1):.0f} % results from the high stress exponent.",
            "*Steady state.* When $x$ is large both layers creep at the rate of the bulk, and "
            "their creep strains differ by $P (1 \\/ E_B - 1 \\/ E_L)$.",
        ),
        tb.figure(
            figures.thin_layer(f),
            caption=(
                "Dimensionless solution for a thin layer under steady tension, pre-carburised "
                "or formed immediately after load application. (a) Stress of the layer. (b) "
                "Creep strain of the layer relative to that of the uncarburised section. The "
                "abscissa $x$ is the creep strain of the uncarburised section divided by its "
                "elastic strain, or the time divided by the redistribution time of "
                f"@eq:redistribution. Drawn for $n = {EXPONENT}$, a creep rate of the layer "
                f"that is lower by a factor of {LAYER_SLOWER:.0f} at equal stress, and a ratio "
                f"of the moduli of "
                f"{STIFFER:.3f}. The dotted lines mark the values of $x$ for uncarburised Type "
                "316H steel at 550 °C after 250 000 hours at two stresses."
            ),
            label="fig:thin",
        ),
        text(
            "The creep strain of the layer formed under load is less than half that of the",
            f"pre-carburised layer for $x$ below {lower(f.least_ratio)}. The boiler tube of",
            "@sec:tube remains below this value: the stress of the bulk at its flank is",
            f"{whole(f.tube_flank_stress)} MPa after pressurisation, which corresponds to $x =",
            f"{sig(f.tube_flank_creep, 1)}$ after 250 000 hours.",
        ),
        text(
            "The difference can be considerably larger in a creep test, since the applied stress",
            f"usually exceeds the yield stress of the bulk, which is {BULK_YIELD:.0f} MPa. The",
            "bulk then yields during loading, and the stress of a pre-carburised layer can rise",
            f"to its own yield stress of {LAYER_YIELD:.0f} MPa. As this layer relaxes, load is",
            "transferred back to the adjacent bulk, which flows again and imposes further strain",
            f"on the layer. {n.name('before')} bounds both effects. @tbl:bars gives results for",
            "a bar with the same area fraction of layer as the wall in @sec:wall, under",
            f"{bars[0]['tension']:.0f} MPa. The initial stress of the pre-carburised layer is",
            f"{bars[0]['stress of the layer at the start']:.0f} MPa, and that of the bulk",
            f"{bars[0]['stress of the metal at the start']:.0f} MPa. The lower the hardening of",
            "the bulk, the larger the plastic strain that remains to be accumulated. For a",
            f"hardening of {thousands(bars[0]['hardening'])} MPa the creep strain of the",
            "pre-carburised layer",
            "exceeds that of a layer formed immediately after loading by a strain of "
            f"{bars[0]['creeps more by, %']:.2f} %, which is close to the ductility of the "
            "layer of",
            f"{100 * LAYER_DUCTILITY:.2f} %. This is a possible explanation for the cracking of",
            "pre-carburised specimens at small strains.",
        ),
        tables.bars(f),
        "### Layer growing from the surface into the bulk {#sec:inwards}",
        text(
            "In the preceding results the properties change simultaneously over the depth of the",
            "layer. In practice the layer grows from the surface into the bulk. The section is",
            "therefore divided into any number of fibres $j$ with the area fractions $phi_j$ and",
            "a common modulus that is constant in time. Each fibre creeps in the direction of",
            "its stress and has its own creep law, which changes with time. Fibre $j$ has the",
            "stress $sigma_j$ and, since load application, the creep strain $c_j$. For the fibre",
            """at the surface these are $sigma_"face"$ and $c_"face"$. The strain of the section""",
            "immediately after load application is $epsilon_0$.",
        ),
        n.statement(
            "inwards",
            """Immediately after load application all fibres carry the mean stress $P >= 0$. At
            every time and every tensile stress the creep rate of the fibre at the surface does not
            exceed that of any other fibre, and the creep rate of the core, whose law $f_0$ does
            not change, is not lower than that of any other fibre. The laws of these two do not
            decrease with stress. Then at all times no fibre is in compression, the stress of the
            surface is at least $P$ and not less than that of any other fibre, the stress of the
            core is at most $P$, and""",
            '$display(c_"face" <= epsilon - epsilon_0 <= t thin f_0 (P) .)$',
        ),
        proof(
            "The initial stress of all fibres is $P$, and no fibre enters compression. If some",
            "fibres were in compression, their own creep would shorten them and the creep of the",
            "others would lengthen the section. Both reduce the total compressive force, which",
            "therefore cannot increase from zero. With a common modulus $E$, @eq:rate gives",
            "$sigma_j - sigma_l = E (c_l - c_j)$ for any two fibres, so that the fibre with the",
            "smaller creep strain has the higher stress. If the creep strain of the surface had",
            "exceeded that of another fibre, its stress would be lower and its creep rate no",
            "higher, so that this state cannot have been reached. By the same argument the creep",
            "strain of no fibre exceeds that of the core. The mean of all stresses is $P$, so",
            "that the surface is not below it and the core not above it. Then",
            """$E (epsilon - epsilon_0 - c_"face") = sigma_"face" - P >= 0$, and the core gives""",
            "the last inequality.",
        ),
        text(
            "The layer may thus grow at any rate and with any profile for which, at every",
            "tensile stress, the creep rate is lowest at the surface and highest in the core,",
            "provided that these two rates do not decrease with stress, that the creep law of",
            "the core does not change, and that the modulus is uniform and constant. Under these",
            "conditions the creep strain at the surface, where cracks initiate, does not exceed",
            "that of the uncarburised section.",
        ),
    ]
