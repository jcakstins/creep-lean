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
        n.statement(
            "separation",
            """Let the growth function be positive and continuous but for steps, as at the edge of
            a layer. At a step it has the value of the material ahead. Then for any history of
            creep power the depth satisfies @eq:balance at every instant. Of two cracks that start
            equal in the same material, one is no deeper than the other exactly when its growth
            load is no larger.""",
        ),
        proof(
            "Divide @eq:growth by $g(a)$ and integrate over time. On the left change the variable",
            "from time to depth, on each side of a step in turn. The left side of @eq:balance",
            "rises with $a$, so depths are in the order of the growth loads.",
        ),
        text(
            "**Use.** Growth loads add. The growth over a service life with many kinds of dwell",
            "needs one sum, and the depth is read from the material side once. The order of the",
            "dwells does not matter, as long as the crack does not change them.",
        ),
        n.statement(
            "materials",
            """If $g_1 (x) <= g_2 (x)$ at every depth and the first crack has no more growth load,
            the first crack is not the deeper one.""",
        ),
        proof(
            "At equal depth the first material has the larger left side in @eq:balance, so it",
            "needs more growth load to reach that depth.",
        ),
        text(
            "A graded material is therefore bracketed by two uniform ones, and any upper estimate",
            "of $R$ gives an upper estimate of the depth. @sec:driving uses this.",
        ),
        n.statement(
            "ductility",
            """Let the driving length and the ductility be positive. (i) The growth load that takes
            a crack from $a_0$ to $b$ is @eq:ductility. It is that of uniform material with the
            mean ductility $overline(epsilon)_f$, which lies between the least and the greatest
            ductility on the way. (ii) Let the ductility at the tip vary with depth, stress, creep
            rate and time in any way, and never be below a profile $e(a)$. Then the crack is at no
            time deeper than a crack in material of the ductility $e(a)$.""",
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
            "**Use.** The theory does not need a value for the ductility. The life is in",
            "proportion to it: half the ductility everywhere means half the growth load to every",
            "depth. An assumed value is safe if it is a lower bound, whatever the ductility",
            "depends on. Read backwards, @eq:ductility turns a crack of known depth and growth",
            "load into a measurement of $overline(epsilon)_f \\/ D$. @sec:implied does this.",
        ),
        n.statement(
            "shape",
            """Take the depth as a function of the growth load. If $g$ does not fall with depth,
            the curve is convex: equal steps of growth load give steps of growth that do not get
            smaller. If $g$ does not rise with depth, the curve is concave.""",
        ),
        proof(
            "The slope of the curve is $dif a \\/ dif Lambda = g(a)$, and $a$ does not fall as",
            "$Lambda$ rises. So the slope rises or falls along the curve as $g$ does with depth.",
        ),
        text(
            "**Use.** This gives a test that needs no constant of the growth law. A single crack",
            "in uniform material has a driving length that rises with depth, so its curve must be",
            "convex. It then lies below the straight line from its start to any later point.",
            "Measured depths well above that line exclude it.",
        ),
        n.statement(
            "arrest",
            """Let $b > a_0$. If $g >= m > 0$ from $a_0$ to $b$, the crack is past $b$ once
            $Lambda > (b - a_0) \\/ m$. If instead $g(x) <= beta (b - x)$ up to $b$, the crack never
            reaches $b$, for any growth load, and @eq:arrest holds.""",
        ),
        tb.equation("a <= b - (b - a_0) e^(-beta Lambda)", label="eq:arrest"),
        proof(
            "In the first case the left side of @eq:balance up to $b$ is at most",
            "$(b - a_0) \\/ m$. In the second the distance left, $u = b - a$, satisfies",
            "$dot(u) >= -beta u p^q$, so $u >= (b - a_0) e^(-beta Lambda)$.",
        ),
        text(
            "**Use.** More ductile material below a layer divides the growth rate by a finite",
            "number. The crack is slower and still goes on. It stops only if the growth rate falls",
            "to zero, for instance because the stress does so at depth or because the growth",
            "law has a threshold. A step in ductility does neither.",
        ),
    ]
