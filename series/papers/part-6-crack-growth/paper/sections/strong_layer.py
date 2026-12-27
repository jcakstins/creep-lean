"""Section 4.5: fracture of a wall whose crack has come through a stronger surface layer."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, sig, text

import figures
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    end = f.results["fracture"]
    strength, layer = end["strength_ratio"], end["layer_mm"]
    lowest = min(end["measured"], key=lambda row: row["j"])
    thinner = lowest["wall"] - lowest["wall_with_layer"]
    shares = [r["share"] * r["depth_over_layer"] for r in end["layer_share"][2:]]
    along, free = (end["falling_stress_when_held"][name] for name in ("along", "free"))
    half = max(v for k, row in end["falling_stress"].items() if float(k) <= 0.5 for v in row)
    deep = max(end["falling_stress"]["0.8"])
    return [
        "### Fracture with a stronger layer {#sec:strong}",
        text(
            "In the procedure, a difference in strength changes the limit load and not $K$",
            "[@zerbst2007, Section 6.11]. This holds for the $K$ of the applied load. After creep",
            "or yielding, however, the layer carries $M$ times the stress of the bulk. The",
            "extra stress pulls on the crack as well. It is treated here as the procedure treats",
            "a residual stress: its stress intensity factor is multiplied by a factor $V$ for the",
            "effect of plasticity and added [@zerbst2007, Section 6.6].",
        ),
        text(
            "**The stress intensity factor.** Let the stress at the place of the crack be",
            "$sigma + Delta sigma (x)$, where $sigma$ is the bulk stress and the extra stress",
            "$Delta sigma >= 0$ does not rise with depth. The layer may be graded. Let $Y$ be the",
            "geometry factor of the crack under $sigma$ alone, at its true depth $a$.",
        ),
        tb.equation(
            "K <= Y sigma sqrt(pi a_e), quad a_e = (a + delta)^2 / a, quad "
            "delta = V / sigma integral_0^a Delta sigma dif x",
            label="eq:extra",
        ),
        n.statement(
            "extra",
            """Let $sigma > 0$, $V >= 0$ and $Delta sigma >= 0$, and let $Delta sigma$ not rise
            with depth. Let the weight with which a force on the face of the crack counts in $K$
            be at most its mean from the mouth to some depth, and at least its mean from there to
            the tip. Then $K$ satisfies @eq:extra: it is at most that of the bulk stress alone on
            a crack of the depth $a_e$ with the geometry factor of the depth $a$. For a sharp
            layer with $M$ times the stress of the bulk that has been crossed, $a >= t_L$,
            $delta = V (M - 1) t_L$.""",
        ),
        proof(
            "$K$ is the integral of $sigma + V Delta sigma$ times a weight $w(x)$. Let $w$ pass",
            "its mean $overline(w)$ at $x = c$. Then $(w - overline(w)) (Delta sigma - Delta sigma",
            "(c)) <= 0$ on both sides of $c$. Integrate: $integral_0^a w Delta sigma dif x <=",
            "overline(w) integral_0^a Delta sigma dif x$. So the extra stress adds at most the",
            "share $delta \\/ a$ to $K$, and $sqrt(a) (1 + delta \\/ a) = sqrt(a_e)$. In a sharp",
            "layer $Delta sigma$ is $(M - 1) sigma$ down to $t_L$ and zero below it.",
        ),
        text(
            "**What it says.** Only the extra force enters the bound, and not how it is spread.",
            "The depth $a_e$ is $2 delta + delta^2 \\/ a$ more than the true one. This is a little",
            "more than $2 delta$ for a crack much deeper than the layer, and up to",
            "$(M^2 - 1) t_L$ for one that has just crossed it, with $V = 1$. The effect outlasts",
            "the layer, and its share of $K$ fades as $t_L \\/ a$ (@fig:strong). Every",
            "weight that does not fall from the mouth to the tip meets the condition. The weight",
            "of an elastic edge crack is flat to a fifth of the depth and then rises. In an",
            "elastic edge crack at least 5 % deeper than the layer, the exact effect is",
            f"{sig(min(shares), 2)} to {sig(max(shares), 2)} of the bound on it. The",
            "tabulated solutions for tubes [@zerbst2007, Table 5.1] do not give the weight.",
            f"For three falling stresses they give at most {sig(half, 2)} of the bound to half",
            f"the wall. At 0.8 of the wall one exceeds it by {100 * (deep - 1):.0f} %, so the",
            "condition can fail for very deep cracks. It fails sooner where the wall can rotate,",
            "as at a long crack along a tube. For a strip held straight at the distance of",
            "@eq:held, the handbook factors for tension and bending [@tada2000] give an estimate.",
            "An extra stress that falls in a straight line to zero at the tip gives",
            f"{sig(along['0.3'], 2)}, {sig(along['0.5'], 3)} and {sig(along['0.6'], 3)} of the",
            "bound at 0.3, 0.5 and 0.6 of the wall for a crack along the tube of @tbl:toughness.",
            "In",
            f"a wall that is free to rotate it gives {sig(free['0.5'], 3)} at half of the wall.",
            "The proof is for elastic stress. The finite elements stay below the same",
            "bound when both materials flow, and so does the $C^*$ of @fig:layer beyond the edge.",
        ),
        tb.figure(
            figures.strong(f),
            caption=(
                "K of a crack that has come through a strong layer, over that of the bulk stress "
                "alone, with V = 1. The finite elements give the square root of J when layer and "
                f"bulk both flow with the exponent {f.results['exponent']:g}."
            ),
            label="fig:strong",
        ),
        text(
            "**The assessment.** The limit load is the force that the ligament carries at",
            "yield. Let the layer have $M_y$ times the proof stress of the bulk. Compared with",
            "bulk material the limit load is then",
        ),
        tb.equation(
            '(P_L) / (P_L^"bulk") = 1 + (M_y - 1) (max(t_L - a, 0)) / (T_w - a)', label="eq:lr"
        ),
        text(
            "The strength of the layer helps only until the crack has crossed it.",
        ),
        n.statement(
            "bulk",
            f"""Let the crack and the layer be as in {n.name("extra")}, with the tip in the bulk.
            Let the proof stress be nowhere in the ligament below that of the bulk. Let @eq:diagram
            be met under a load $P >= 0$ with the right side of @eq:extra for $K$, the toughness of
            the bulk and the bulk limit load. Then it is met with the layer, for every assessment
            curve that does not rise.""",
        ),
        proof(
            f"By {n.name('extra')} the true $K_r$ is no larger. The limit load is the proof stress",
            "summed over the ligament, so it is no smaller than that of the bulk, and the true",
            "$L_r$ is no larger. There the curve is no lower.",
        ),
        text(
            "**The toughness of the layer.** The layer is brittle, and no measured toughness was",
            "available. A crack inside the layer may start to run at any moment. By the procedure",
            "it stops where $f_d K < K_a$, with the arrest toughness $K_a$ and a dynamic factor",
            "$f_d = 1.5$ [@zerbst2007, Section 6.9.3].",
        ),
        n.statement(
            "run",
            """Let a run stop at the first depth with $f_d K < K_a$. If the bulk meets this at the
            edge of the layer, a crack that starts to run in the layer stops there or before,
            whatever the toughness of the layer. For a sharp layer, $V = 1$, a constant $Y >= 0$ and
            $M >= 2$ the bound @eq:extra is at most the $K$ at the edge from there to the depth
            $(M - 1)^2 t_L$.""",
        ),
        proof(
            "The edge meets the condition, so the first depth that does is no deeper. At",
            "the edge the whole crack is under $M sigma$. With $y = sqrt(a \\/ t_L)$ the bound is",
            "$y + (M - 1) \\/ y$ times $Y sigma sqrt(pi t_L)$. It is at most $M$ for",
            "$1 <= y <= M - 1$, because $(y - 1) (y - (M - 1)) <= 0$ there.",
        ),
        text(
            "**What it says.** The toughness of the layer is not needed if the bulk can arrest a",
            "crack as deep as the layer. A crack in the layer is then taken to be as deep as the",
            "layer, and the bulk is assessed. For a layer of",
            f"{layer:g} mm under its own proof stress of {end['proof_layer']:.0f} MPa, an arrest",
            f"toughness of {sig(end['arrest'], 2)} MPa√m is enough for a long shallow crack, with",
            "$Y = 1.12$. For the measured strength,",
            f"$M = {sig(strength, 2)}$, the crack must then grow by creep to",
            f"{sig((strength - 1) ** 2, 2)} times the depth of the layer before $K$ can be as high",
            "again, if $Y$ is constant and $V = 1$. In a tube $Y$ rises with depth, which makes",
            "this depth smaller.",
        ),
        text(
            "No arrest toughness was found for this steel. The value above is",
            f"{sig(100 * end['arrest'] / lowest['toughness'], 2)} % of the lowest toughness of",
            "@tbl:toughness. For the tabulated crack the limit $T^*$ is",
            f"{sig(thinner, 2)} mm less with the layer, for every toughness of the",
            "table. The layer",
            "therefore shortens the life by cracking early and hardly changes how the wall",
            "fails in the end.",
        ),
    ]
