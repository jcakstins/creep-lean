"""Section 4.5: fracture of a wall whose crack has penetrated a layer of higher strength."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, sig, text

import figures
from facts import facts, no_more, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    end = f.results["fracture"]
    strength, layer = end["strength_ratio"], end["layer_mm"]
    lowest = min(end["measured"], key=lambda row: row["j"])
    thinner = [r["wall"] - r["wall_with_layer"] for r in [*end["measured"], end["cautious"]]]
    shares = [r["share"] * r["depth_over_layer"] for r in end["layer_share"][2:]]
    along, free = (end["falling_stress_when_held"][name] for name in ("along", "free"))
    half = max(v for k, row in end["falling_stress"].items() if float(k) <= 0.5 for v in row)
    deep = max(end["falling_stress"]["0.8"])
    return [
        "### Fracture with a layer of higher strength {#sec:strong}",
        text(
            "In the SINTAP/FITNET procedure a difference in strength changes the limit load and",
            "not $K$ [@zerbst2007, Section 6.11]. This applies to the $K$ of the applied load.",
            "After creep or yielding, however, the layer carries $M$ times the stress of the bulk,",
            "and the additional stress also loads the crack. It is treated here as the procedure",
            "treats a residual stress: its stress intensity factor is multiplied by a factor $V$",
            "for the effect of plasticity and added [@zerbst2007, Section 6.6].",
        ),
        text(
            "**Stress intensity factor.** Let the stress at the location of the crack be $sigma +",
            "Delta sigma (x)$, where $sigma$ is the bulk stress and the additional stress $Delta",
            "sigma >= 0$ does not increase with depth. The layer may be graded. Let $Y$ be the",
            "geometry factor of the crack under $sigma$ alone, at its actual depth $a$.",
        ),
        tb.equation(
            "K <= Y sigma sqrt(pi a_e), quad a_e = (a + delta)^2 / a, quad "
            "delta = V / sigma integral_0^a Delta sigma dif x",
            label="eq:extra",
        ),
        n.statement(
            "extra",
            """Let the bulk stress $sigma > 0$ be uniform over the depth of the crack, let $V >= 0$
            and $Delta sigma >= 0$, and let $Delta sigma$ not increase with depth. Let the weight
            function, by which a force on the face of the crack
            contributes to $K$, be at most its mean from the mouth to some depth, and at least its
            mean from there to the tip. Then $K$ satisfies @eq:extra: it is at most that of the bulk
            stress alone on a crack of the depth $a_e$ with the geometry factor of the depth $a$.
            For a sharp layer that carries $M$ times the stress of the bulk and has been penetrated,
            $a >= t_L$, $delta = V (M - 1) t_L$.""",
        ),
        proof(
            "$K$ is the integral of $sigma + V Delta sigma$ times a weight $w(x)$. Let $w$ pass",
            "its mean $overline(w)$ at $x = c$. Then $(w - overline(w)) (Delta sigma - Delta sigma",
            "(c)) <= 0$ on both sides of $c$. Integration gives $integral_0^a w Delta sigma dif x",
            "<= overline(w) integral_0^a Delta sigma dif x$. So the additional stress adds at most",
            "the fraction $delta \\/ a$ to $K$, and $sqrt(a) (1 + delta \\/ a) = sqrt(a_e)$. In a",
            "sharp layer $Delta sigma$ is $(M - 1) sigma$ down to $t_L$ and zero below it.",
        ),
        text(
            "**Interpretation.** Only the additional force enters the bound, and not its",
            "distribution. The depth $a_e$ exceeds the actual depth by $2 delta + delta^2 \\/",
            "a$. This is slightly more than $2 delta$ for a crack much deeper than the layer,",
            "and up to $(M^2 - 1) t_L$ for one that has just penetrated it, with $V = 1$. The",
            "effect persists beyond the layer, and its contribution relative to the $K$ of the",
            "bulk stress decreases approximately as $t_L \\/ a$ (@fig:strong). Every weight",
            "function that does not decrease from the mouth to the tip meets the condition. The",
            "weight function of an elastic edge crack is approximately constant to a fifth of",
            "the depth and then increases. In an elastic edge crack at least 5 % deeper than the",
            f"layer, the exact effect is {sig(min(shares), 2)} to {sig(max(shares), 2)} of the",
            "bound on it. The tabulated solutions for tubes [@zerbst2007, Table 5.1] do not give",
            "the weight function. For three stresses that decrease with depth they give at most",
            f"{no_more(half)} of the bound to half the wall thickness. At 0.8 of the wall",
            f"thickness one exceeds it by {100 * (deep - 1):.0f} %, so that the condition can be",
            "violated for very deep cracks. It is violated at smaller depths where the wall can",
            "rotate, as at a long axial crack in a tube. For a strip that is restrained against",
            "rotation at the distance of @eq:held, the handbook factors for tension and bending",
            "[@tada2000] provide an estimate. An additional stress that decreases linearly to",
            f"zero at the tip gives {sig(along['0.3'], 2)}, {sig(along['0.5'], 3)} and",
            f"{sig(along['0.6'], 3)} of the bound at 0.3, 0.5 and 0.6 of the wall thickness for",
            "an axial crack along the tube of @tbl:toughness. In a wall that is free to rotate",
            f"it gives {sig(free['0.5'], 3)} at half of the wall thickness. The proof is for",
            "elastic stress. The finite element results remain below the same bound when both",
            "materials deform inelastically, and so does the $C^*$ of @fig:layer beyond the",
            "interface.",
        ),
        tb.figure(
            figures.strong(f),
            caption=(
                "K of a crack that has penetrated a layer of higher strength, relative to that of "
                "the bulk stress alone, with V = 1. The finite element results are the square "
                "root of J, relative to that of bulk material, when layer and bulk both flow with "
                f"the exponent {f.results['exponent']:g}."
            ),
            label="fig:strong",
        ),
        text(
            "**Limit load.** The limit load is the force that the ligament carries at yield. Let",
            "the proof stress of the layer be $M_y$ times that of the bulk. In a wall that is",
            "restrained against rotation at the crack, the limit load relative to that of bulk",
            "material is then",
        ),
        tb.equation(
            '(P_L) / (P_L^"bulk") = 1 + (M_y - 1) (max(t_L - a, 0)) / (T_w - a)', label="eq:lr"
        ),
        text(
            "The strength of the layer contributes only until the crack has penetrated it.",
        ),
        n.statement(
            "bulk",
            f"""Let the crack and the layer be as in {n.name("extra")}, with the tip in the
            bulk, in a wall that is restrained against rotation at the crack. Let the proof stress
            be nowhere in the ligament below that of the bulk. Let @eq:diagram be met under a load
            $P >= 0$ with the right-hand side of @eq:extra for $K$, the toughness of the bulk and
            the bulk limit load. Then it is met with the layer, for every assessment curve that
            does not increase.""",
        ),
        proof(
            f"By {n.name('extra')} the actual $K_r$ is no larger. In a wall that is restrained",
            "against rotation the limit load is the proof stress integrated over the ligament, so",
            "it is no smaller than that of the bulk, and the actual $L_r$ is no larger. There the",
            "curve is no lower.",
        ),
        text(
            "A wall that can rotate at the crack can have a lower limit load than the proof stress",
            "integrated over the ligament, and the theorem does not cover it.",
        ),
        text(
            "**Toughness of the layer.** The layer is brittle, and no measured toughness was",
            "available. Unstable growth of a crack within the layer may start at any time.",
            "According to the procedure the crack arrests where $f_d K < K_a$, with the arrest",
            "toughness $K_a$ and a dynamic factor $f_d = 1.5$ [@zerbst2007, Section 6.9.3].",
        ),
        n.statement(
            "run",
            """Let an unstable crack arrest at the first depth with $f_d K < K_a$. If the bulk
            meets this condition at the interface, a crack that becomes unstable in the layer
            arrests there or before, whatever the toughness of the layer. For a sharp layer, $V
            = 1$, a constant $Y >= 0$ and $M >= 2$ the bound @eq:extra is at most the $K$ at the
            interface from there to the depth $(M - 1)^2 t_L$.""",
        ),
        proof(
            "The interface meets the condition, so the first depth that does is no deeper. At the",
            "interface the whole crack is under $M sigma$. With $y = sqrt(a \\/ t_L)$ the bound is",
            "$y + (M - 1) \\/ y$ times $Y sigma sqrt(pi t_L)$. It is at most $M$ for $1 <= y <= M",
            "- 1$, because $(y - 1) (y - (M - 1)) <= 0$ there.",
        ),
        text(
            "**Interpretation.** The toughness of the layer is not required if the bulk can arrest",
            "a crack as deep as the layer. A crack in the layer is then taken to be as deep as the",
            f"layer, and the bulk is assessed. For a layer of {layer:g} mm under its own proof",
            f"stress of {end['proof_layer']:.0f} MPa, an arrest toughness of",
            f"{sig(end['arrest'], 2)} MPa√m is sufficient for a long shallow crack, with $Y =",
            f"1.12$. For the measured strength, $M = {sig(strength, 2)}$, the crack must then grow",
            f"by creep to {sig((strength - 1) ** 2, 2)} times the depth of the layer before $K$",
            "can be as high again, if $Y$ is constant and $V = 1$. In a tube $Y$ increases with",
            "depth, which reduces this depth.",
        ),
        text(
            "No published arrest toughness was identified for this steel. The value above is",
            f"{sig(100 * end['arrest'] / lowest['toughness'], 2)} % of the lowest toughness of",
            f"@tbl:toughness. For the tabulated crack the limit $T^*$ is {span(thinner)} mm lower",
            "with the penetrated layer, for every toughness of the table and for half of the",
            "lowest one. The layer therefore shortens the life through early cracking, and for",
            "this crack it has a minor influence on the final failure of the wall. The reduction",
            "is not negligible where $T^*$ is itself a few millimetres, as for an axial crack",
            "along the whole tube.",
        ),
    ]
