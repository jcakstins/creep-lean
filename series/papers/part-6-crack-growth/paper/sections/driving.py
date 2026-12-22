"""Section 3, third part: the driving length, by finite elements where no closed form is at hand."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, percent_less, percent_more, proof, sig, text

import figures
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    top = f.results["exponent"]
    reference = f.cracks["reference_factor"]
    low = f.single(top) / reference
    return [
        "### The driving length {#sec:driving}",
        text(
            "The growth function needs the driving length $R(a)$. @fig:driving gives it for one",
            "crack and for a row of equal cracks.",
        ),
        text(
            "**One shallow crack.** The driving length is in proportion to the depth, and the",
            f"factor rises with the creep exponent (@fig:driving a). For $n = {top:g}$ it is",
            f"{sig(f.single(top), 3)}, which is {sig(low, 2)} times the elastic value",
            "$(K \\/ sigma)^2 \\/ a$ that the reference stress estimate uses with the remote",
            f"stress. The growth rate is then {sig(low**f.q, 2)} times higher.",
        ),
        text(
            "**A row of equal cracks.** Close cracks unload the material between them. Let every",
            "crack of a row at spacing $s$ grow by $dif a$. A strip of volume $s dif a$ per unit",
            "thickness passes from the full stress to none. The energy it gives up is",
            "$n \\/ (n + 1)$ times $sigma dot(epsilon)$ per unit volume for power-law creep. This",
            "is the energy argument for a cracked strip of [@rice1968]. So the driving length of",
            "deep cracks is a fraction of the spacing and does not depend on the depth:",
        ),
        tb.equation(
            "R approx min(3.95 n^0.46 a, quad n / (n + 1) s)",
            label="eq:limits",
        ),
        text(
            "The first term is a fit to the finite elements, within 1 % for $n$ from 1 to 12. For",
            f"$n = {top:g}$ the second agrees with them to 0.3 % when $s <= 2 a$, and the spacing",
            "sets $C^*$ once $s$ is less than about $8 a$. Between the two limits @eq:limits is",
            f"too high by at most {percent_more(f.largest_miss())} % (@fig:driving b), which is",
            f"on the safe side by {n.name('materials')}.",
        ),
        tb.figure(
            figures.driving(f),
            caption=(
                "Driving length of surface cracks in uniform material. (a) A single shallow crack "
                "against the creep exponent. (b) A row of equal cracks against their spacing. The "
                "two limits are @eq:limits."
            ),
            label="fig:driving",
        ),
        n.statement(
            "error",
            """If an estimate of the driving length is within the factor $c$ of the true one at
            every depth, the growth load to reach a given depth is within the factor $c^q$.""",
        ),
        proof("By @eq:growth $1 \\/ g$ is in proportion to $R^(-q)$. Use this in @eq:balance."),
        text(
            "**What it says.** This limits what the errors of the finite elements and of",
            "@eq:limits can do. An error of 1 % in $R$ changes the life by about",
            f"{sig(1.01**f.q * 100 - 100, 1)} % at a steady load. Between its two limits",
            "@eq:limits gives a life that is too short by a factor of at most",
            f"{sig(f.largest_miss() ** f.q, 3)}.",
        ),
        tb.equation(
            "a^(1 - q) = a_0^(1 - q) + (1 - q) c Lambda quad (R prop a), quad quad "
            'a = a_0 + c Lambda quad (R " constant")',
            label="eq:depths",
        ),
        n.statement(
            "closed",
            """In uniform material with $q < 1$ the depth is the first form of @eq:depths while
            $R$ is in proportion to $a$, where $g = c a^q$, and the second form while $R$ is
            constant, where $g = c$. The energy of the strip between deep equal cracks makes the
            second case, with $R = n s \\/ (n + 1)$.""",
        ),
        proof(
            "Do the integral on the left of @eq:balance. For the strip,",
            "$integral_0^dot(epsilon) sigma (r) dif r = n \\/ (n + 1) sigma dot(epsilon)$ when",
            "the stress goes as the rate to the power $1 \\/ n$.",
        ),
        text(
            f"**What it says.** The two limits behave differently. With $q = {f.q:g}$ the depth",
            f"of a single crack rises in the end as the power {sig(1 / (1 - f.q), 2)} of the",
            "growth load. It creeps along and then runs away. A crack in a row grows in a",
            "straight line. The spacing of cracks therefore decides whether growth accelerates.",
        ),
        text(
            "**Unequal cracks.** Cracks that fall behind stop shielding. With cracks of two depths",
            "in turn, a neighbour half as deep lowers the $C^*$ of the deeper crack by at most",
            f"{percent_less(f.shielding(0.5))} %, and one three quarters as deep by at most",
            f"{percent_less(f.shielding(0.75))} %. The spacing that counts is close to the spacing",
            "of the deep cracks.",
        ),
    ]
