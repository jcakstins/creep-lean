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
            "does not rise with depth. The layer may be graded.",
        ),
        tb.equation(
            "K <= Y sigma sqrt(pi a_e), quad a_e = (a + delta)^2 / a, quad "
            "delta = V / sigma integral_0^a Delta sigma dif x",
            label="eq:extra",
        ),
        n.statement(
            "extra",
            """Let a force on the face of the crack count for less than the mean near the mouth and
            for more near the tip. Then $K$ is at most that of the bulk stress alone on a crack of
            the depth $a_e$ of @eq:extra. For a sharp layer that has been crossed,
            $delta = V (M - 1) t_L$.""",
        ),
        proof(
            "$K$ is the integral of the stress times a weight $w(x)$. Let $w$ pass its mean",
            "$overline(w)$ at $x = c$. Then $(w - overline(w)) (Delta sigma - Delta sigma (c))",
            "<= 0$ on both sides of $c$. Integrate: $integral_0^a w Delta sigma dif x <=",
            "overline(w) integral_0^a Delta sigma dif x$. So the extra stress adds at most the",
            "share $delta \\/ a$ to $K$, and $sqrt(a) (1 + delta \\/ a) = sqrt(a_e)$.",
        ),
        text(
            "**What it says.** Only the extra force in the layer matters, and not how it is",
            "spread. Its effect outlasts the layer and fades as $t_L \\/ a$ (@fig:strong). Every",
            "weight that does not fall from the mouth to the tip meets the condition. The weight",
            "of an elastic edge crack is flat to a fifth of the depth and then rises. In an",
            "elastic edge crack at least 5 % deeper than the layer, the exact effect is",
            f"{sig(min(shares), 2)} to {sig(max(shares), 2)} of the bound on it. The",
            "tabulated solutions for tubes [@zerbst2007, Table 5.1] meet the condition on the",
            f"weight to half the wall: three falling stresses give at most {sig(half, 2)} of the",
            f"bound. At 0.8 of the wall one exceeds it by {100 * (deep - 1):.0f} %. The proof is",
            "for elastic stress. The finite elements stay below the same bound when both",
            "materials flow, and so does the $C^*$ of @fig:layer beyond the edge.",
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
            f"""Let the crack and the layer be as in {n.name("extra")}. Let @eq:diagram be met
            with the $K$ of the bulk stress at the depth $a_e$ and with the bulk limit load. Then it
            is met with the layer, for every assessment curve that does not rise.""",
        ),
        proof(
            f"By {n.name('extra')} the true $K_r$ is no larger. By @eq:lr the true $L_r$ is no",
            "larger, and there the curve is no lower.",
        ),
        text(
            "**The toughness of the layer.** The layer is brittle, and no measured toughness was",
            "available. A crack inside the layer may start to run at any moment. By the procedure",
            "it stops where $f_d K < K_a$, with the arrest toughness $K_a$ and a dynamic factor",
            "$f_d = 1.5$ [@zerbst2007, Section 6.9.3].",
        ),
        n.statement(
            "run",
            """If the bulk meets $f_d K < K_a$ at the edge of the layer, a crack that runs through
            the layer stops there or before, whatever the toughness of the layer. For $V = 1$ the
            bound @eq:extra then stays at or below the $K$ at the edge until the depth is
            $(M - 1)^2 t_L$.""",
        ),
        proof(
            "The run stops at the first depth that meets the condition, and the edge is one. At",
            "the edge the whole crack is under $M sigma$. With $y = sqrt(a \\/ t_L)$ the bound is",
            "$y + (M - 1) \\/ y$ times $Y sigma sqrt(pi t_L)$. It is at most $M$ for",
            "$1 <= y <= M - 1$.",
        ),
        text(
            "**What it says.** The toughness of the layer is not needed. A crack in the layer is",
            "taken to be as deep as the layer, and the bulk is assessed. For a layer of",
            f"{layer:g} mm under its own proof stress of {end['proof_layer']:.0f} MPa, an arrest",
            f"toughness of {sig(end['arrest'], 2)} MPa√m is enough. For the measured strength,",
            f"$M = {sig(strength, 2)}$, the crack must then grow by creep to",
            f"{sig((strength - 1) ** 2, 2)} times the depth of the layer before $K$ can be as high",
            "again.",
        ),
        text(
            "No arrest toughness was found for this steel. The value above is",
            f"{sig(100 * end['arrest'] / lowest['toughness'], 2)} % of the lowest toughness of",
            "@tbl:toughness. For the tabulated crack the limit $T^*$ is",
            f"{sig(thinner, 2)} mm less with the layer, whatever the toughness. The layer",
            "therefore shortens the life by cracking early and hardly changes how the wall",
            "fails in the end.",
        ),
    ]
