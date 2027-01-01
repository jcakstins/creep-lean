"""Section 3, first part: results for any load history and any material."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## General results {#sec:results}",
        "### Arbitrary load history and material {#sec:general}",
        text(
            "Substitution of @eq:cstar into @eq:law gives a rate that is the product of a function",
            "of depth and a function of time:",
        ),
        tb.equation(
            "dot(a) = g(a) p(t)^q, quad g(a) = D R(a)^q / (epsilon_f (a))", label="eq:growth"
        ),
        text(
            "The *growth function* $g$ contains the geometry and the material. The load history",
            "enters through a single scalar, termed the *growth load* here:",
        ),
        tb.equation("Lambda (t) = integral_0^t p(tau)^q dif tau", label="eq:load"),
        tb.equation("integral_(a_0)^(a(t)) (dif x) / g(x) = Lambda (t)", label="eq:balance"),
        text(
            "The left-hand side of @eq:balance is termed the *resistance* from $a_0$ to $a$. The",
            "*life of a crack* is expressed in the present work as growth load, counted from the",
            "start of growth to a given depth. Under a steady stress and a steady creep rate it is",
            "proportional to time.",
        ),
        n.statement(
            "separation",
            """Let $q > 0$, and let the growth function be positive and continuous but for
            steps, as at the interface between a layer and the bulk. At a step it has the value
            of the material ahead. Let the depth of the crack be continuous in time and grow by
            @eq:growth at every instant after the start, under any history of creep power $p >=
            0$ with a finite growth load. At a step or a jump the rate of growth is the one from
            that instant on. Then the depth satisfies @eq:balance at every instant. For a given
            initial depth it is one function of the growth load for all histories. Of two cracks
            with the same initial depth in the same material, one is no deeper than the other
            exactly when its growth load is no larger. For every history that is continuous but
            for jumps, and has the later value at a jump, such a crack exists for as long as the
            growth load is below the left-hand side of @eq:balance at the greatest depth
            considered.""",
        ),
        proof(
            "Divide @eq:growth by $g(a)$ and integrate over time. On the left-hand side change the",
            "variable from time to depth, on each side of a step in turn. The left-hand side of",
            "@eq:balance increases with $a$, so depths are in the order of the growth loads. For",
            "the same reason @eq:balance can be solved for $a$. The depth found in this way grows",
            "by @eq:growth, at a jump or a step with the values ahead of it.",
        ),
        text(
            "**Interpretation.** Growth loads are additive. The growth over a service life with",
            "many types of dwell requires a single sum, and the depth is obtained from one",
            "evaluation of the resistance. The sequence of the dwells has no influence, as long as",
            "neither the crack nor the preceding dwells change their growth loads. With strain",
            "hardening a dwell changes the creep rate of the next one.",
        ),
        n.statement(
            "materials",
            f"""Let two cracks grow as in {n.name("separation")} from the same depth. If
            $g_1 (x) <= g_2 (x)$ at every depth and the growth load of the first crack is at most
            that of the second, the first crack is not the deeper one.""",
        ),
        proof(
            "At equal depth the left-hand side of @eq:balance is at least as large for the first",
            "material, so it needs at least as much growth load to reach that depth.",
        ),
        text(
            "The crack depth in a graded material is therefore bounded by the depths in two",
            "uniform materials, and any upper estimate of $R$ gives an upper estimate of the",
            "depth. This is used in @sec:driving.",
        ),
        n.statement(
            "ductility",
            f"""Let $D > 0$ and $q > 0$, and let the driving length and the ductility be
            positive and continuous in depth but for steps between positive values. (i) The
            growth load that takes a crack from $a_0$ to $b$ is @eq:ductility. It is that of
            uniform material with the mean ductility $overline(epsilon)_f$, which lies between
            the least and the greatest ductility over this range of depth. (ii) Let instead the
            ductility at the tip vary with depth, stress, creep rate and time in any way, and
            never be below a positive profile $e(a)$ that is continuous but for steps. Let the
            depth be continuous in time and grow by @eq:law. Then the crack is at no time deeper
            than a crack that grows as in {n.name("separation")} in material of the ductility
            $e(a)$, from the same depth and under the same creep power.""",
        ),
        tb.equation(
            "Lambda(a_0 -> b) = 1 / D integral_(a_0)^b (epsilon_f (x)) / R(x)^q dif x "
            "= overline(epsilon)_f / D integral_(a_0)^b (dif x) / R(x)^q",
            label="eq:ductility",
        ),
        proof(
            "(i) By @eq:growth $1 \\/ g = epsilon_f \\/ (D R^q)$, so the first form is",
            "@eq:balance. The mean takes $epsilon_f$ with the weight $1 \\/ R^q$. (ii) The crack",
            "passes the resistance of the profile $e$ at the rate $p^q e(a) \\/ epsilon_f$, which",
            "is at most $p^q$. So the resistance passed is at most the growth load. For the crack",
            "in material of the ductility $e(a)$ the resistance passed equals the growth load.",
        ),
        text(
            "**Interpretation.** The theory does not require a value for the ductility. The growth",
            "load to a given depth is proportional to it: half the ductility at every depth",
            "corresponds to half the growth load. An assumed value is conservative if it is a",
            "lower bound, irrespective of the variables on which the ductility depends.",
            "Conversely, for a crack of known depth, driving length and growth load @eq:ductility",
            "provides a",
            "measurement of $overline(epsilon)_f \\/ D$. This is applied in @sec:implied.",
        ),
        n.statement(
            "shape",
            f"""Consider the depth from a given start as a function of the growth load, as in
            {n.name("separation")}. The growth function may have steps. If $g$ does not decrease
            with depth, the curve is convex: equal increments of growth load give increments of
            depth that do not become smaller. If $g$ does not increase with depth, the curve is
            concave.""",
        ),
        proof(
            "Take three points on the curve with the depths $a_1 < a_2 < a_3$. By @eq:balance the",
            "slope of the line between two of them is their difference in depth over the integral",
            "of $1 \\/ g$. If $g$ does not decrease, $g$ is at most $g(a_2)$ up to the middle",
            "point and at least $g(a_2)$ beyond it. So the first slope is at most $g(a_2)$ and the",
            "second at least $g(a_2)$. If $g$ does not increase, the two inequalities are",
            "reversed.",
        ),
        text(
            "**Interpretation.** The result provides a test that requires only the exponent $q$ of",
            "the growth law, and neither $D$ nor the driving length nor the ductility. A single",
            "crack in uniform material has a driving length that increases with depth, so that its",
            "curve is convex. It then lies below the straight line from its start to any later",
            "point. If the ductility of this material does not depend on the creep rate, measured",
            "depths well above this line exclude such a crack. If it does, an increase of the",
            "stress during the test can also give a depth above the line.",
        ),
        n.statement(
            "arrest",
            f"""Let a crack grow as in {n.name("separation")}, and let $b > a_0$. If $g >= m >
            0$ from $a_0$ to $b$, the crack is past $b$ once $Lambda > (b - a_0) \\/ m$. If
            instead $g(x) <= beta (b - x)$ at every depth $x < b$, with $beta >= 0$, the crack
            never reaches $b$, however large its growth load, and @eq:arrest holds. In this case
            $g$ need be positive only at depths less than $b$.""",
        ),
        tb.equation("a <= b - (b - a_0) e^(-beta Lambda)", label="eq:arrest"),
        proof(
            "In the first case the left-hand side of @eq:balance up to $b$ is at most $(b - a_0)",
            "\\/ m$. In the second the remaining distance, $u = b - a$, satisfies $dot(u) >= -beta",
            "u p^q$ while it is positive. So $u e^(beta Lambda)$ does not decrease, and $u >= (b -",
            "a_0) e^(-beta Lambda)$. This is above zero, so $u$ cannot reach zero.",
        ),
        text(
            "**Interpretation.** More ductile material below a layer divides the growth rate by a",
            "finite number. The crack grows more slowly but does not arrest. Arrest requires that",
            "the growth rate falls to zero, for example because a stress that is compressive at",
            "depth closes the crack at its tip, or because the growth law has a threshold. It is",
            "not sufficient that the stress of the uncracked wall is zero at the depth of the tip,",
            "because the stress nearer to the surface still opens the crack. A step in ductility",
            "does not reduce the rate to zero.",
        ),
    ]
