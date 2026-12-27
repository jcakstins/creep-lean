"""Section 3, first part: what holds for any load history and any material."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## General results {#sec:results}",
        "### Any load history and any material {#sec:general}",
        text(
            "Put @eq:cstar into @eq:law. The rate is a function of depth times a function of time:"
        ),
        tb.equation(
            "dot(a) = g(a) p(t)^q, quad g(a) = D R(a)^q / (epsilon_f (a))", label="eq:growth"
        ),
        text(
            "The *growth function* $g$ holds the geometry and the material. The history enters",
            "through one number, called the *growth load* here:",
        ),
        tb.equation("Lambda (t) = integral_0^t p(tau)^q dif tau", label="eq:load"),
        tb.equation("integral_(a_0)^(a(t)) (dif x) / g(x) = Lambda (t)", label="eq:balance"),
        text(
            "The left side of @eq:balance is called the *resistance* from $a_0$ to $a$. The *life",
            "of a crack* in this paper is growth load, counted from the start of the crack to a",
            "given depth. Under a steady stress and a steady creep rate it is in proportion to",
            "time.",
        ),
        n.statement(
            "separation",
            """Let $q > 0$, and let the growth function be positive and continuous but for steps,
            as at the edge of a layer. At a step it has the value of the material ahead. Let the
            depth of the crack be continuous in time and grow by @eq:growth at every instant after
            the start, under any history of creep power $p >= 0$ with a finite growth load. At a
            step or a jump the rate of growth is the one from that instant on. Then the depth
            satisfies @eq:balance at every instant. For a given start it is one function of the
            growth load for all histories. Of two cracks that start equal in the same material,
            one is no deeper than the other exactly when its growth load is no larger. Every
            history that is continuous but for jumps, and has the later value at a jump, has such
            a crack, for as long as the growth load is below the left side of @eq:balance at the
            greatest depth considered.""",
        ),
        proof(
            "Divide @eq:growth by $g(a)$ and integrate over time. On the left change the variable",
            "from time to depth, on each side of a step in turn. The left side of @eq:balance",
            "rises with $a$, so depths are in the order of the growth loads. For the same reason",
            "@eq:balance can be solved for $a$. The depth found in this way grows by @eq:growth,",
            "at a jump or a step with the values ahead of it.",
        ),
        text(
            "**Use.** Growth loads add. The growth over a service life with many kinds of dwell",
            "needs one sum, and the depth is read from the material side once. The order of the",
            "dwells does not matter, as long as the crack does not change them.",
        ),
        n.statement(
            "materials",
            f"""Let two cracks grow as in {n.name("separation")} from the same depth. If
            $g_1 (x) <= g_2 (x)$ at every depth and the growth load of the first crack is at most
            that of the second, the first crack is not the deeper one.""",
        ),
        proof(
            "At equal depth the left side of @eq:balance is at least as large for the first",
            "material, so it needs at least as much growth load to reach that depth.",
        ),
        text(
            "A graded material is therefore bracketed by two uniform ones, and any upper estimate",
            "of $R$ gives an upper estimate of the depth. @sec:driving uses this.",
        ),
        n.statement(
            "ductility",
            f"""Let $D > 0$ and $q > 0$, and let the driving length and the ductility be positive
            and continuous in depth but for steps between positive values. (i) The growth load that
            takes a crack from $a_0$ to $b$ is @eq:ductility. It is that of uniform material with
            the mean ductility $overline(epsilon)_f$, which lies between the least and the greatest
            ductility on the way. (ii) Let instead the ductility at the tip vary with depth,
            stress, creep rate and time in any way, and never be below a positive profile $e(a)$
            that is continuous but for steps. Let the depth be continuous in time and grow by
            @eq:law. Then the crack is at no time deeper than a crack that grows as in
            {n.name("separation")} in material of the ductility $e(a)$, from the same depth and
            under the same creep power.""",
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
            "is at most $p^q$. So the resistance passed is at most the growth load. The crack in",
            "the profile has passed all of it.",
        ),
        text(
            "**Use.** The theory does not need a value for the ductility. The growth load to a",
            "given depth is in proportion to it: half the ductility everywhere means half the",
            "growth load. An assumed value is safe if it is a lower bound, whatever the ductility",
            "depends on. Read backwards, @eq:ductility turns a crack of known depth and growth",
            "load into a measurement of $overline(epsilon)_f \\/ D$. @sec:implied does this.",
        ),
        n.statement(
            "shape",
            f"""Take the depth from a given start as a function of the growth load, as in
            {n.name("separation")}. The growth function may have steps. If $g$ does not fall with
            depth, the curve is convex: equal steps of growth load give steps of growth that do
            not get smaller. If $g$ does not rise with depth, the curve is concave.""",
        ),
        proof(
            "Take three points on the curve with the depths $a_1 < a_2 < a_3$. By @eq:balance the",
            "slope of the line between two of them is their difference in depth over the integral",
            "of $1 \\/ g$. If $g$ does not fall, $g$ is at most $g(a_2)$ up to the middle point",
            "and at least $g(a_2)$ beyond it. So the first slope is at most $g(a_2)$ and the",
            "second at least $g(a_2)$. If $g$ does not rise, the two change places.",
        ),
        text(
            "**Use.** This gives a test that needs only the exponent $q$ of the growth law, and",
            "neither $D$ nor the driving length nor the ductility. A single crack",
            "in uniform material has a driving length that rises with depth, so its curve must be",
            "convex. It then lies below the straight line from its start to any later point.",
            "Measured depths well above that line exclude it.",
        ),
        n.statement(
            "arrest",
            f"""Let a crack grow as in {n.name("separation")}, and let $b > a_0$. If
            $g >= m > 0$ from $a_0$ to $b$, the crack is past $b$ once
            $Lambda > (b - a_0) \\/ m$. If instead $g(x) <= beta (b - x)$ at every depth $x < b$,
            with $beta >= 0$, the crack never reaches $b$, however large its growth load, and
            @eq:arrest holds. In this case $g$ need be positive only at depths less than $b$.""",
        ),
        tb.equation("a <= b - (b - a_0) e^(-beta Lambda)", label="eq:arrest"),
        proof(
            "In the first case the left side of @eq:balance up to $b$ is at most",
            "$(b - a_0) \\/ m$. In the second the distance left, $u = b - a$, satisfies",
            "$dot(u) >= -beta u p^q$ while it is positive. So $u e^(beta Lambda)$ does not fall,",
            "and $u >= (b - a_0) e^(-beta Lambda)$. This is above zero, so $u$ cannot reach zero.",
        ),
        text(
            "**Use.** More ductile material below a layer divides the growth rate by a finite",
            "number. The crack is slower and still goes on. It stops only if the growth rate falls",
            "to zero, for instance because the stress does so at depth or because the growth",
            "law has a threshold. A step in ductility does neither.",
        ),
    ]
