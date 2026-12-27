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
            "is. The life is counted here as the growth load up to that depth.",
        ),
        tb.equation(
            "(ln(a_2 \\/ a_1)) / (ln(a_2 \\/ a_0)) <= "
            "(Lambda(a_1 -> a_2)) / (Lambda(a_0 -> a_2)) <= (a_2 - a_1) / (a_2 - a_0)",
            label="eq:share",
        ),
        n.statement(
            "share",
            f"""Let $0 < a_0 < a_1 < a_2$, and let $g$ be as in {n.name("separation")}. The share
            of the life from $a_0$ to $a_2$ that is spent beyond $a_1$ is at most the right side of
            @eq:share if $g$ does not fall with depth. It is at least the left side if $g \\/ a$
            does not rise with depth.""",
        ),
        proof(
            "By @eq:balance a step $dif a$ costs the growth load $dif a \\/ g$. If $g$ does not",
            "fall, this does not rise with depth, so the last part of the path costs no more than",
            "in proportion to its length. A step of $ln a$ costs $a \\/ g$. If this does not fall,",
            "the last part costs at least in proportion to its logarithm.",
        ),
        text(
            "**What it says.** In uniform material a crack with the driving length of @eq:limits",
            "meets both conditions, alone or in a row, for every $q$ from 0 to 1. The limits need",
            "no growth constant, no stress and no spacing. Take a crack that is shallow in its",
            f"wall and grows from {sig(life['start'], 1)} mm",
            f"to a critical depth of {life['critical']:g} mm. If the critical depth is only half",
            f"of that, between {sig(100 * life['logarithms'], 2)} and",
            f"{sig(100 * life['lengths'], 2)} % of the life is lost. A single crack loses",
            f"{sig(100 * life['single'], 2)} %. Most of its life is spent while it is shallow.",
            "When the crack is deep against the wall, $R$ rises faster than the depth. Once $R^q$",
            "does so too, the second condition fails, and only the upper limit is sure.",
        ),
        text(
            "**Fracture or collapse.** Take a wall of thickness $T_w$ that cannot rotate, as in a",
            "tube. The ligament yields at $sigma = sigma_y (1 - a \\/ T_w)$, where $sigma_y$ is",
            "the proof stress. Write $K = Y sigma sqrt(pi a)$ with a geometry factor $Y (x)$",
            "that depends on the depth over the wall, $x = a \\/ T_w$. Let $m > 0$ be the greatest",
            "value of $Y (x) (1 - x) sqrt(x)$ over the depths that are considered, reached at",
            "one of them.",
        ),
        tb.equation(
            "T^* = 1 / pi ((f(1) K_(m a t)) / (m sigma_y))^2, quad quad "
            "K_(m a t)^2 = (E J) / (1 - nu^2)",
            label="eq:wall",
        ),
        n.statement(
            "wall",
            """Take a wall that cannot rotate, with $Y (x) >= 0$ and $m$ as above. Let $f(1) > 0$
            and let $f$ be nowhere below $f(1)$ up to $L_r = 1$. If $T_w <= T^*$ of @eq:wall,
            @eq:diagram is met at every depth considered and every stress up to yield of the
            ligament, so fracture comes no earlier than yield. In a thicker wall there
            is a depth among them and a stress up to yield for which @eq:diagram is not met, so
            fracture comes no later than yield.""",
        ),
        proof(
            "Put the stress at yield of the ligament into $K$. This gives",
            "$K = Y (x) (1 - x) sqrt(x) sigma_y sqrt(pi T_w) <= m sigma_y sqrt(pi T_w)$, with",
            "equality at the worst depth. It is at most $f(1) K_(m a t)$ exactly when",
            "$T_w <= T^*$. Before yield $f$ is no lower than $f(1)$. For a constant $Y$ the worst",
            "depth is a third of the wall and $m = 2 Y \\/ (3 sqrt(3))$.",
        ),
        text(
            "**What it says.** In walls no thicker than $T^*$ the toughness has no part in the",
            "life.",
            "The limit is in proportion to the toughness when that is given as $J$. A published",
            "table [@zerbst2007, Table 5.1] gives $Y$ to 0.8 of the wall for a surface crack ten",
            "times as long as deep, in a tube with an inner radius of ten times the wall. It gives",
            f"$m = {sig(end['worst']['wall']['value'], 2)}$. For Type 316H at 550 °C the limit is",
            f"then {sig(cautious['wall'] / cautious['j'], 2)} mm for each kJ/m².",
        ),
        text(
            "**Longer cracks.** A longer crack opens more. The extreme is a crack that runs all",
            "the way round the tube or along the whole of it. Its section is a strip with an edge",
            "crack. The crack turns the wall beside it, and the tube holds the wall back. Let",
            "$r$ be the mean radius of the tube. The limit load is still taken as that of a wall",
            "that cannot rotate. Put",
        ),
        tb.equation(
            'ell_"round" = sqrt(r T_w) / [3 (1 - nu^2)]^(1 \\/ 4), quad quad '
            'ell_"along" = (pi r) / 3',
            label="eq:held",
        ),
        n.statement(
            "held",
            """Let a thin elastic tube have a crack all the way round it or along its whole
            length. The crack round it loads the wall with a moment and no shear, and the
            deflection of the wall, its slope, the moment and the shear die away from the crack.
            The crack along it loads the ring with a moment and with a hoop force that does no
            work. In both cases the wall turns at the crack by its curvature there times the length
            $ell$ of @eq:held, as a strip does that is held straight at this distance.""",
        ),
        proof(
            "In the strip the moment is the same all along, so the wall turns at the crack by its",
            "curvature times $ell$.",
            "*Round.* Let $z$ be the distance from the crack along the tube and $nu$ Poisson's",
            "ratio. A deflection $w (z)$ stretches the tube and is pushed back by the pressure",
            "$E T_w w \\/ r^2$. With the stiffness $E T_w^3 \\/ [12 (1 - nu^2)]$ of the wall, the",
            "fourth derivative of $w$ is $-4 beta^4 w$ with $beta^4 = 3 (1 - nu^2) \\/ (r T_w)^2$",
            "[@timoshenko1959]. Put $u = w''' + beta w'' - 2 beta^3 w$ and",
            "$v = beta w'' + 2 beta^2 w' + 2 beta^3 w$. The slope of $u^2 + v^2$ is $2 beta$ times",
            "$u^2 + v^2$ itself. It dies away, so it is zero everywhere. Without shear at the",
            "crack $w''' (0) = 0$, and $u + v = 0$ gives $w'' (0) = -beta w' (0)$. There is such a",
            "deflection: $w = w_0 e^(-beta z) (cos beta z - sin beta z)$.",
            "*Along.* The section is a ring. With the moment $M_0$ and the hoop force $N \\/ r$ at",
            "the crack, the moment at the angle $theta$ from it is",
            "$M_0 + N (1 - cos theta)$. The hoop force does no work when",
            "the crack only turns the wall, so $integral_0^pi [M_0 + N (1 - cos theta)]",
            "(1 - cos theta) dif theta = 0$ and $N = -2 M_0 \\/ 3$. The turn of half the ring is",
            "then $integral_0^pi [M_0 + N (1 - cos theta)] dif theta = pi M_0 \\/ 3$ times $r$",
            "over the stiffness.",
        ),
        text(
            "The strip was solved with the finite elements, for an elastic material. The factors",
            "agree within 1.5 % with an estimate from handbook solutions for a cracked strip in",
            "tension and in bending [@tada2000]. For the same tube and the same depths they give",
            f"$m = {sig(end['worst']['wall_round']['value'], 2)}$ for a crack round it and",
            f"{sig(end['worst']['wall_along']['value'], 2)} for a crack along it. The limit",
            f"falls to {sig(cautious['wall_round'] / cautious['j'], 2)} and",
            f"{sig(cautious['wall_along'] / cautious['j'], 2)} mm for each kJ/m². A tube of",
            "smaller radius holds its wall straighter, and its limit is higher.",
        ),
        text(
            "**Measured toughness.** No value for Type 316H at 550 °C was found in public sources.",
            "@tbl:toughness lists values for the same and for similar steels. Type 316 keeps a",
            "high toughness after long ageing, and weld metal loses more. The lowest value is",
            "for Type 316H whose crack had first grown by creep, so that creep damage lay at",
            "its tip. This is the state of a crack at the end of creep growth. Slow tests on",
            "Types 304 and 316, in which the crack grows by creep, also gave a much lower",
            f"toughness [@mills1986]. With the lowest value $T^*$ is {sig(lowest['wall'], 2)} mm",
            f"for the tabulated crack and {sig(lowest['wall_along'], 2)} mm for a crack along",
            "the tube.",
        ),
        text(
            "**A cautious estimate.** The lowest value was measured at room temperature. How",
            "far it falls up to 550 °C was not found. Half of it gives",
            f"{sig(cautious['wall'], 2)} and {sig(cautious['wall_along'], 2)} mm. The limit also",
            "falls with the square of the proof stress. If the bulk hardens in service to",
            f"{end['hardened']['factor']:g} times the proof stress of new steel, half of the",
            f"lowest toughness gives {sig(end['hardened']['wall'], 2)} and",
            f"{sig(end['hardened']['wall_along'], 2)} mm. A tube of a few millimetres then fails",
            "by collapse if the crack is no longer than ten times its depth. With a crack along",
            "the whole tube it may fracture first.",
        ),
        tables.toughness(f),
        text(
            "**Thicker walls.** @fig:ending shows what is lost beyond the limit, for the tabulated",
            "crack. In a wall of",
            "twice $T^*$ at half the proof stress, the critical depth is",
            f"{sig(double['depths'][1], 2)} of the wall, where collapse alone would allow 0.5.",
            "By @eq:share this costs a crack in uniform material that starts at 1 % of the wall at",
            "most",
            f"{sig(100 * double['lengths'], 2)} % of the life.",
            "In a wall of four times $T^*$ it costs the same crack, at the same stress, at most",
            f"{sig(100 * fourfold['lengths'], 2)} %. The toughness is therefore worth measuring",
            "for thick sections and for tubes that may hold long cracks.",
        ),
        tb.figure(
            figures.ending(f),
            caption=(
                "Fracture before collapse in a thick wall. (a) Critical depth of the tabulated "
                "crack. (b) Life lost by fracture, as a share of the life up to collapse, at "
                "half the proof stress for a crack that starts at "
                f"{100 * end['lost']['start']:.0f} % of the wall."
                " The lower limit and the dashed line leave out the effect of the back of the "
                "wall, which makes them too high."
            ),
            label="fig:ending",
        ),
    ]
