"""Section 3.4: fracture and plastic collapse, and their influence on the life."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, sig, text

import figures
import tables
from facts import facts, no_less, no_more


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    end = f.results["fracture"]
    life = end["life"]
    lowest = min(end["measured"], key=lambda row: row["j"])
    cautious = end["cautious"]
    double, fourfold = end["lost"]["examples"]
    return [
        "### Fracture and plastic collapse {#sec:fracture}",
        text(
            "Creep crack growth ends with fracture of the wall or plastic collapse of its",
            "ligament. Both are assessed here with the SINTAP/FITNET procedure [@zerbst2007],",
            "which has the same form as R6 [@webster1994, Section 4.4]. It compares the stress",
            "intensity factor $K$ with the toughness $K_(m a t)$ and the load $P$ with the limit",
            "load $P_L$ of the cracked section. The wall is acceptable while",
        ),
        tb.equation(
            "K_r <= f(L_r), quad quad K_r = K / K_(m a t), quad L_r = P / P_L", label="eq:diagram"
        ),
        text(
            "where the assessment curve $f$ decreases with $L_r$. The *critical depth* is the",
            "depth at which @eq:diagram is no longer met. In the numerical work the standard curve",
            "is used (Option 1B [@zerbst2007, Section 6.4.3]). It is terminated at $L_r = 1$,",
            f"where $f = {sig(end['curve_at_yield'], 2)}$, so that no credit is taken for",
            "hardening.",
        ),
        text(
            "**Influence of the critical depth.** The critical depth is often uncertain because",
            "the toughness is uncertain. The life is expressed here as the growth load up to this",
            "depth. The initial depth is $a_0$, the critical depth is $a_2$, and $Lambda (a_1 ->",
            "a_2)$ is the growth load that takes the crack from a depth $a_1$ to the depth $a_2$.",
        ),
        tb.equation(
            "(ln(a_2 \\/ a_1)) / (ln(a_2 \\/ a_0)) <= "
            "(Lambda(a_1 -> a_2)) / (Lambda(a_0 -> a_2)) <= (a_2 - a_1) / (a_2 - a_0)",
            label="eq:share",
        ),
        n.statement(
            "share",
            f"""Let $0 < a_0 < a_1 < a_2$, and let $g$ be as in {n.name("separation")}. The
            fraction of the life from $a_0$ to $a_2$ that is spent beyond $a_1$ is at most the
            right-hand side of @eq:share if $g$ does not decrease with depth. It is at least the
            left-hand side if $g \\/ a$ does not increase with depth.""",
        ),
        proof(
            "By @eq:balance an increment $dif a$ requires the growth load $dif a \\/ g$. If $g$",
            "does not decrease, this does not increase with depth, so the last part of the path",
            "requires no more than in proportion to its length. An increment of $ln a$ requires $a",
            "\\/ g$. If this does not decrease, the last part requires at least in proportion to",
            "its logarithm.",
        ),
        text(
            "**Interpretation.** In uniform material a crack with the driving length of @eq:limits",
            "meets both conditions, as a single crack or in an array, for every $q$ from 0 to 1.",
            "The limits require no growth constant, no stress and no spacing. As an example, a",
            f"crack that is shallow relative to its wall grows from {sig(life['start'], 1)} mm to",
            f"a critical depth of {life['critical']:g} mm. If the critical depth is only half of",
            f"this value, between {no_less(100 * life['logarithms'])} and",
            f"{no_more(100 * life['lengths'])} % of the life is lost. A single crack loses",
            f"{sig(100 * life['single'], 2)} %. Most of its life is spent while it is shallow.",
            "When the crack is deep relative to the wall, $R$ increases faster than the depth.",
            "Once $R^q$ does so too, the second condition is violated, and only the upper limit is",
            "certain.",
        ),
        text(
            "**Fracture or collapse.** A wall of thickness $T_w$ is considered that is restrained",
            "against rotation, as in a tube. The ligament yields at $sigma = sigma_y (1 - a \\/",
            "T_w)$, where $sigma_y$ is the proof stress. Let $K = Y sigma sqrt(pi a)$ with a",
            "geometry factor $Y (x)$ that depends on the relative depth $x = a \\/ T_w$. Let $m >",
            "0$ be the greatest value of $Y (x) (1 - x) sqrt(x)$ over the depths that are",
            "considered, reached at one of them. The toughness is also given as the energy $J$",
            "per unit area of crack growth, which is related to $K_(m a t)$ by the elastic modulus",
            "$E$ and Poisson's ratio $nu$.",
        ),
        tb.equation(
            "T^* = 1 / pi ((f(1) K_(m a t)) / (m sigma_y))^2, quad quad "
            "K_(m a t)^2 = (E J) / (1 - nu^2)",
            label="eq:wall",
        ),
        n.statement(
            "wall",
            """Consider a wall that is restrained against rotation, with $Y (x) >= 0$ and $m$ as
            above. Let $f(1) > 0$ and let $f$ be nowhere below $f(1)$ up to $L_r = 1$. If $T_w
            <= T^*$ of @eq:wall, @eq:diagram is met at every depth considered and every stress
            up to yield of the ligament, so fracture occurs no earlier than yield. In a thicker
            wall there is a depth among them and a stress up to yield for which @eq:diagram is
            not met, so fracture at this depth occurs no later than yield.""",
        ),
        proof(
            "Substitution of the stress at yield of the ligament into $K$ gives $K = Y (x) (1 - x)",
            "sqrt(x) sigma_y sqrt(pi T_w) <= m sigma_y sqrt(pi T_w)$, with equality at the most",
            "severe depth. It is at most $f(1) K_(m a t)$ exactly when $T_w <= T^*$. Before yield",
            "$K$ is no greater, since $Y (x) >= 0$, and $f$ is no lower than $f(1)$. For a",
            "constant $Y$, and if all depths are considered, the most severe depth is a third of",
            "the wall and $m = 2 Y \\/ (3 sqrt(3))$.",
        ),
        text(
            "**Interpretation.** For growth within the depths considered, the toughness has no",
            "influence on the life in walls no thicker than $T^*$. The stress $sigma$ is that of",
            "the load, and the wall is homogeneous. A tensile residual or thermal stress",
            "increases $K$ without a contribution to $L_r$ and lowers the limit. The limit is",
            "proportional to the toughness when this is expressed as $J$. A published table",
            "[@zerbst2007, Table 5.1] gives $Y$ to 0.8 of the wall thickness for a surface crack",
            "ten times as long as deep, in a tube with an inner radius of ten times the wall",
            f"thickness. It gives $m = {sig(end['worst']['wall']['value'], 2)}$. For Type 316H",
            "steel at 550 °C with the modulus and the proof stress of @tbl:inputs the limit is",
            f"then {no_less(cautious['wall'] / cautious['j'])} mm per kJ/m².",
        ),
        text(
            "**Long cracks.** The opening of a crack increases with its length. The limiting cases",
            "are a crack over the full circumference of the tube and an axial crack along its",
            "whole length. The section is then a strip with an edge crack. The crack causes a",
            "rotation of the adjacent wall, which the tube restrains. Let $r$ be the mean radius",
            "of the tube. The limit load is still taken as that of a wall that is restrained",
            "against rotation. The following lengths are defined for the circumferential crack",
            "(*round*) and for the axial crack (*along*):",
        ),
        tb.equation(
            'ell_"round" = sqrt(r T_w) / [3 (1 - nu^2)]^(1 \\/ 4), quad quad '
            'ell_"along" = (pi r) / 3',
            label="eq:held",
        ),
        n.statement(
            "held",
            """Let a thin elastic tube have a crack over its full circumference or an axial crack
            along its whole length. The circumferential crack loads the wall with a moment and no
            shear, and the deflection of the wall, its slope, the moment and the shear decay to
            zero with distance from the crack. The axial crack loads the cross-section, a ring,
            with a moment and with a hoop force that does no work. In both cases the rotation of
            the wall at the crack is its curvature there times the length $ell$ of @eq:held, as in
            a strip whose rotation is prevented at this distance.""",
        ),
        proof(
            "In the strip the moment is constant along the length, so the rotation of the wall at",
            "the crack is its curvature times $ell$. *Circumferential crack.* Let $z$ be the",
            "distance from the crack along the tube and $nu$ Poisson's ratio. A deflection $w (z)$",
            "stretches the tube and is opposed by the pressure $E T_w w \\/ r^2$. With the",
            "stiffness $E T_w^3 \\/ [12 (1 - nu^2)]$ of the wall, the fourth derivative of $w$ is",
            "$-4 beta^4 w$ with $beta^4 = 3 (1 - nu^2) \\/ (r T_w)^2$ [@timoshenko1959]. Let $u =",
            "w''' + beta w'' - 2 beta^3 w$ and $v = beta w'' + 2 beta^2 w' + 2 beta^3 w$. The",
            "slope of $u^2 + v^2$ is $2 beta$ times $u^2 + v^2$ itself. Since $u^2 + v^2$ decays",
            "to zero, it is zero everywhere. Without shear at the crack $w''' (0) = 0$, and $u + v",
            "= 0$ gives $w'' (0) = -beta w' (0)$. Such a deflection exists: $w = w_0 e^(-beta z)",
            "(cos beta z - sin beta z)$. *Axial crack.* The section is a ring. With the moment",
            "$M_0$ and the hoop force $N \\/ r$ at the crack, the moment at the angle $theta$ from",
            "it is $M_0 + N (1 - cos theta)$. The hoop force does no work when the crack only",
            "rotates the wall, so $integral_0^pi [M_0 + N (1 - cos theta)] (1 - cos theta) dif",
            "theta = 0$ and $N = -2 M_0 \\/ 3$. The rotation of half the ring is then",
            "$integral_0^pi [M_0 + N (1 - cos theta)] dif theta = pi M_0 \\/ 3$ times $r$ over the",
            "stiffness.",
        ),
        text(
            "The strip was analysed with the finite element program for an elastic material. The",
            "factors agree within 1.5 % with an estimate from handbook solutions for a cracked",
            "strip in tension and in bending [@tada2000]. For the same tube and the same depths",
            f"they give $m = {sig(end['worst']['wall_round']['value'], 2)}$ for the",
            f"circumferential crack and {sig(end['worst']['wall_along']['value'], 2)} for the",
            "axial crack. The limit decreases to",
            f"{no_less(cautious['wall_round'] / cautious['j'])} and",
            f"{no_less(cautious['wall_along'] / cautious['j'])} mm per kJ/m². A tube of smaller",
            "radius provides more restraint against rotation, and its limit is higher.",
        ),
        text(
            "**Measured toughness.** No public source with a value for Type 316H steel at 550 °C",
            "was identified. @tbl:toughness lists values for the same and for similar steels. Type",
            "316 steel retains a high toughness after long-term ageing, and the reduction is",
            "larger for weld metal. The lowest value is for Type 316H steel in which the crack had",
            "first grown by creep, so that creep damage was present at its tip. This is the state",
            "of a crack at the end of creep growth. Slow tests on Types 304 and 316, in which the",
            "crack grows by creep, also gave a much lower toughness [@mills1986]. With the lowest",
            f"value $T^*$ is {no_less(lowest['wall'])} mm for the tabulated crack and",
            f"{no_less(lowest['wall_along'])} mm for an axial crack along the tube.",
        ),
        text(
            "**Estimate with reduced toughness.** The lowest value was measured at room",
            "temperature. Its reduction up to 550 °C was not found in the sources consulted.",
            f"Half of the value gives {no_less(cautious['wall'])} and",
            f"{no_less(cautious['wall_along'])} mm. The limit is also approximately inversely",
            "proportional to the square of the proof stress. If the bulk hardens in service to",
            f"{end['hardened']['factor']:g} times the proof stress of new steel, half of the",
            f"lowest toughness gives {no_less(end['hardened']['wall'])} and",
            f"{no_less(end['hardened']['wall_along'])} mm. A homogeneous tube with a wall of a",
            "few millimetres and without residual or thermal stress then collapses before it",
            "fractures if its inner radius is ten times the wall thickness and the crack is ten",
            "times as long as deep and no deeper than 0.8 of the wall thickness. With an axial",
            "crack along the whole tube fracture may occur first.",
        ),
        tables.toughness(f),
        text(
            "**Thicker walls.** @fig:ending shows the reduction of the critical depth and of the",
            "life beyond the limit, for the tabulated crack. In a wall of twice $T^*$ at half the",
            f"proof stress, the critical depth is {sig(double['depths'][1], 2)} of the wall",
            "thickness, whereas collapse alone would allow 0.5. By @eq:share a crack in uniform",
            "material that starts at 1 % of the wall thickness thereby loses at most",
            f"{no_more(100 * double['lengths'])} % of its life. In a wall of four times $T^*$",
            "the same crack loses, at the same stress, at most",
            f"{no_more(100 * fourfold['lengths'])} %. Measurement of the toughness is therefore of",
            "value for thick sections and for tubes that may contain long cracks.",
        ),
        tb.figure(
            figures.ending(f),
            caption=(
                "Fracture before collapse in a thick wall. (a) Critical depth of the tabulated "
                "crack. (b) Life lost by fracture as a fraction of the life up to collapse, at "
                "half the proof stress, for a crack that starts at "
                f"{100 * end['lost']['start']:.0f} % of the wall thickness. The lower limit and "
                "the dashed line neglect the influence of the back face of the wall and are "
                "therefore too high."
            ),
            label="fig:ending",
        ),
    ]
