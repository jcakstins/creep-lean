"""Appendix B: derivations that the text gives in a line."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. Derivations {#app:derivations}",
        text(
            "The derivations of formulas here are also checked by computer algebra, in the folder",
            "`numerics/symbolic` of the paper. The file `links.md` of the paper names the check",
            "for each equation.",
        ),
        "### The energy of the loop",
        text(
            f"For {n.name('loop')} and @fig:forms. The bar is strained to $x$ with the modulus",
            "$E$, which takes the work $E x^2 \\/ 2$. *Total form:* the stress is then $E' x$, and",
            "it falls with the slope $E'$ to zero at no strain. The bar gives back $E' x^2 \\/ 2$,",
            "so the sum is $-(E' - E) x^2 \\/ 2$. *Rate form:* the stress stays at $E x$ and falls",
            "with the slope $E'$. It is zero at the strain $f = x - E x \\/ E'$. The bar gives",
            "back $(E x)^2 \\/ (2 E')$, and the sum is $1\\/2 thin E x^2 (1 - E \\/ E') > 0$.",
        ),
        "### The stress rate of the layer",
        text(
            "For @eq:layer-stress. The balance of forces gives $dot(sigma)_B = -phi thin",
            "dot(sigma)_L \\/ (1 - phi)$. Put this into $dot(sigma)_B \\/ E_B + r_B =",
            "dot(sigma)_L \\/ E_L + r_L$:",
        ),
        tb.equation("r_B - r_L = dot(sigma)_L (1/E_L + phi / ((1 - phi) E_B)) = K dot(sigma)_L ."),
        "### The start of a layer that is there before the load",
        text(
            "Both metals take the elastic strain $e$, so $P = (phi E_L + (1 - phi) E_B) e$ and",
            "$sigma'_L (0) = E_L e$. Then, with $sigma_L (0) = P$ for the layer that forms under",
            "load,",
        ),
        tb.equation(
            "K (sigma'_L (0) - P) = (phi / ((1 - phi) E_B) + 1/E_L) thin ((1 - phi)(E_L - E_B)) / "
            "(phi E_L + (1 - phi) E_B) thin P = P (1/E_B - 1/E_L),"
        ),
        text(
            f"which is the value given with {n.name('before')}. Its other term, $(1 \\/ E_B - 1",
            "\\/ E_L)(s - P)$, brings the sum to $s (1 \\/ E_B - 1 \\/ E_L)$. When the load is",
            "taken off, the layer loses $E_L e$. One that carried $P$ is left with $P - E_L e$,",
            "which is @eq:left.",
        ),
        "### The thin layer",
        text(
            "For @eq:thin. For small $phi$ the metal keeps the stress $P$, so $r_B = A P^n$, and",
            "$K = 1 \\/ E_L$. With $r_L = A sigma_L^n \\/ s_c$, $y = sigma_L \\/ P$ and $dif x \\/",
            "dif t = A P^n E_B \\/ P$,",
        ),
        tb.equation(
            "(dif y) / (dif x) = (E_L (A P^n - A (y P)^n \\/ s_c)) / (P dot (A P^n E_B \\/ P)) = "
            "E_L / E_B (1 - y^n / s_c) ."
        ),
        text(
            "The creep strain of the layer is that of the section less the elastic strain that the",
            "layer has gained, which in units of $P \\/ E_B$ is $(y - y(0)) E_B \\/ E_L$. In",
            "steady creep $y^n = s_c$, so both layers end at $y = s_c^(1\\/n)$, and their creep",
            "strains differ by $(E_L \\/ E_B - 1) E_B \\/ E_L$ of these units, which is $P (1 \\/",
            "E_B - 1 \\/ E_L)$.",
        ),
        "### One steady state is exact for a bar",
        text(
            f"For {n.name('every-course')}. A bar under a dead load has the stress $P > 0$,",
            "whatever its modulus. A metal of the band creeps at the stress $s$ at any rate $y$ up",
            "to $A abs(s)^n$, along the stress. The trial has the stress $P$ and the strain rate",
            "$dot(w) = 0$, so its creep rate is zero, and $k = P delta \\/ n$. For $s > 0$ the",
            "bracket of @eq:gap is",
        ),
        tb.equation("(P - s) y + (k y) / delta = y (P + P/n - s) .", label="eq:bar-bracket"),
        text(
            "For $s < 0$ it is not positive, since $n >= 1$. For $s < P + P \\/ n$ it is largest",
            "at the fastest rate, $y = A s^n$, and above that at $y = 0$, where it is zero. On the",
            "fast edge its slope is",
        ),
        tb.equation(
            "dif / (dif s) [A s^n (P + P/n - s)] = (n + 1) A s^(n - 1) (P - s) .",
            label="eq:bar-slope",
        ),
        text(
            "The slope changes its sign only at $s = P$, so the largest value of all is there. It",
            "is $k A P^n \\/ delta$. The trial starts at the stress of the bar, so $cal(W)_0 = 0$,",
            "and the bound is $T A P^n \\/ delta$: the damage of the fastest metal itself.",
        ),
        "### How the numbers are computed",
        text(
            "*The run.* Over each time step the compliance, the yield stress, the creep rate and",
            "the ductility stay the same. They are those of the time at which the layer has",
            "reached the middle between its depths at the two ends of the step. The first step has",
            "those of the time when the load comes. In a step the creep strains follow ordinary",
            "differential equations, which are solved by a Runge–Kutta method of order four. Its",
            "steps are at most the time in which the most stressed point would lose its stress.",
            "Where the metal yields, the plastic strain follows from the flow rule of von Mises by",
            "the backward Euler method. *The total form* adds the jump of the stress at the start",
            "of each step and lets the body settle elastically.",
        ),
        text(
            "*The bound.* The first trial is a run with the usual creep rates plus $k$ times a",
            "backward run, which gives the effect on the damage of a little creep at each place",
            "and time. The best $k$ is taken. For the walls a quasi-Newton search then lowers the",
            "bound. Here it is not written for a metal that yields, so the tube keeps its first",
            "trial. The bound holds for every trial: a poor one costs only sharpness.",
        ),
    ]
