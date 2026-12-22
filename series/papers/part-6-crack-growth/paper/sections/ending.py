"""Section 3.4: growth ends in fracture or collapse, and how much the end matters to the life."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, sig, text

import figures
import tables
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    end = f.results["fracture"]
    life = end["life"]
    lowest = min(end["measured"], key=lambda row: row["j"])
    cautious = end["cautious"]
    double, fourfold = end["lost"]["examples"]
    return [
        "### Fracture at the end of growth {#sec:fracture}",
        text(
            "Creep growth ends when the wall fractures or its ligament collapses. Both are judged",
            "here with the SINTAP/FITNET procedure [@zerbst2007], which has the same form as R6",
            "[@webster1994, Section 4.4]. It compares the stress intensity factor $K$ with the",
            "toughness $K_(m a t)$ and the load $P$ with the limit load $P_L$ of the cracked",
            "section. The wall is safe while",
        ),
        tb.equation(
            "K_r <= f(L_r), quad quad K_r = K / K_(m a t), quad L_r = P / P_L", label="eq:diagram"
        ),
        text(
            "where the assessment curve $f$ falls as $L_r$ rises. The *critical depth* is the",
            "depth at which @eq:diagram is no longer met. For numbers the standard curve is used",
            "(Option 1B [@zerbst2007, Section 6.4.3]). It is stopped at $L_r = 1$, where",
            f"$f = {sig(end['curve_at_yield'], 2)}$, so that no credit is taken for hardening.",
        ),
        text(
            "**How much the critical depth matters.** It is often uncertain, because the toughness",
            "is. The life is the growth load up to that depth.",
        ),
        tb.equation(
            "(ln(a_2 \\/ a_1)) / (ln(a_2 \\/ a_0)) <= "
            "(Lambda(a_1 -> a_2)) / (Lambda(a_0 -> a_2)) <= (a_2 - a_1) / (a_2 - a_0)",
            label="eq:share",
        ),
        n.statement(
            "share",
            """Let $g$ not fall with depth and rise no faster than in proportion to it. Then the
            share of the life that is spent between the depths $a_1$ and $a_2$ lies between the
            limits of @eq:share.""",
        ),
        proof(
            "By @eq:balance a step $dif a$ costs the growth load $dif a \\/ g$. This does not rise",
            "with depth, so the last part of the path costs no more than in proportion to its",
            "length. A step of $ln a$ costs $a \\/ g$, which does not fall. So the last part costs",
            "at least in proportion to its logarithm.",
        ),
        text(
            "**What it says.** A single shallow crack and a crack in a row both meet the",
            "conditions, for every $q <= 1$. The limits need no growth constant, no stress and no",
            f"spacing. Take a crack in a thick wall that grows from {sig(life['start'], 1)} mm",
            f"to a critical depth of {life['critical']:g} mm. If the critical depth is only half",
            f"of that, between {sig(100 * life['logarithms'], 2)} and",
            f"{sig(100 * life['lengths'], 2)} % of the life is lost. A single crack loses",
            f"{sig(100 * life['single'], 2)} %. Most of its life is spent while it is shallow.",
            "When the crack is deep against the wall, $R$ rises faster than the depth. Then",
            "only the upper limit holds.",
        ),
        text(
            "**Fracture or collapse.** Take a wall of thickness $T_w$ that cannot rotate, as in a",
            "tube. The ligament yields at $sigma = sigma_y (1 - a \\/ T_w)$, where $sigma_y$ is",
            "the proof stress. Write $K = Y sigma sqrt(pi a)$ with a geometry factor $Y$.",
        ),
        tb.equation(
            "T^* = 27 / (4 pi) ((f(1) K_(m a t)) / (Y sigma_y))^2, quad quad "
            "K_(m a t)^2 = (E J) / (1 - nu^2)",
            label="eq:wall",
        ),
        n.statement(
            "wall",
            """If $T_w <= T^*$ of @eq:wall, the ligament yields before the crack fractures, for
            every depth and every stress. In a thicker wall there is a depth and a stress for which
            fracture comes first.""",
        ),
        proof(
            "Put the stress at yield of the ligament into $K$. It is then in proportion to",
            "$(1 - x) sqrt(x)$ with $x = a \\/ T_w$, which is greatest at $x = 1 \\/ 3$. So",
            "$K <= 2 \\/ (3 sqrt(3)) Y sigma_y sqrt(pi T_w)$, with equality at that depth. This",
            "is at most $f(1) K_(m a t)$ exactly when $T_w <= T^*$. Before yield $f$ is no",
            "lower than $f(1)$.",
        ),
        text(
            "**What it says.** In walls thinner than $T^*$ the toughness has no part in the life.",
            "The limit is in proportion to the toughness when that is given as $J$. For Type",
            "316H at 550 °C and long surface cracks in tubes, with the factors $Y(a \\/ T_w)$ of",
            "[@zerbst2007, Table 5.1], it is",
            f"{sig(cautious['wall'] / cautious['j'], 2)} mm for each kJ/m².",
        ),
        text(
            "**Measured toughness.** No value for Type 316H at 550 °C was found in public sources.",
            "@tbl:toughness lists values for the same and for similar steels. Type 316 keeps a",
            "high toughness after long ageing, and weld metal loses more. The lowest value is",
            "for Type 316H whose crack had first grown by creep, so that creep damage lay at",
            "its tip. This is the state of a crack at the end of creep growth. Slow tests on",
            "Types 304 and 316, in which the crack grows by creep, also gave a much lower",
            f"toughness [@mills1986]. With the lowest value $T^*$ is {sig(lowest['wall'], 2)} mm.",
        ),
        text(
            "**A cautious estimate.** The lowest value was measured at room temperature. How",
            "far it falls up to 550 °C was not found. Half of it gives",
            f"{sig(cautious['wall'], 2)} mm. The limit also falls with the square of the proof",
            f"stress. If the bulk hardens in service to {end['hardened']['factor']:g} times the",
            "proof stress of new steel, half of the lowest toughness gives",
            f"{sig(end['hardened']['wall'], 2)} mm. A tube of a few millimetres still fails by",
            "collapse.",
        ),
        tables.toughness(f),
        text(
            "**Thicker walls.** @fig:ending shows what is lost beyond the limit. In a wall of",
            "twice $T^*$ at half the proof stress, the critical depth is",
            f"{sig(double['depths'][1], 2)} of the wall, where collapse alone would allow 0.5.",
            f"By @eq:share this costs at most {sig(100 * double['lengths'], 2)} % of the life.",
            f"In a wall of four times $T^*$ it costs at most {sig(100 * fourfold['lengths'], 2)}",
            "%. The toughness is therefore worth measuring for thick sections and not for thin",
            "tubes.",
        ),
        tb.figure(
            figures.ending(f),
            caption=(
                "Fracture before collapse in a thick wall. (a) Critical depth of a surface crack. "
                "(b) Life lost by fracture, as a share of the life up to collapse, at half the "
                f"proof stress for a crack that starts at {100 * end['lost']['start']:.0f} % of "
                "the wall."
                " The lower limit and the dashed line leave out the effect of the back of the "
                "wall, which makes them too high."
            ),
            label="fig:ending",
        ),
    ]
