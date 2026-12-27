"""Appendix B: derivations that the text gives in a line."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. Derivations {#app:derivations}",
        text(
            "Each derivation here is also checked by computer algebra, in the folder",
            "`numerics/symbolic` of the paper.",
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
            f"For {n.name('every-course')}. A bar under a dead load has the stress $P$, whatever",
            "its modulus. Let the fastest metal of the band creep at $A sigma^n$. The trial has",
            "the stress $P$ and the creep rate $r$. On the fast edge the bracket of @eq:gap is",
            "$(P - s)(A s^n - r) + k A s^n \\/ delta$. Its slope at $s = P$ is zero if",
        ),
        tb.equation("r = A P^n - (k thin n A P^(n - 1)) / delta ."),
        text(
            "This is a largest value as long as $k < 2 P delta \\/ (n - 1)$, and the value there",
            "is $k A P^n \\/ delta$. If it is the largest of all, which holds for a small $k$, the",
            "bound is $T A P^n \\/ delta$: the damage of the fastest metal itself.",
        ),
        "### How the numbers are computed",
        text(
            "*The run.* Over each time step the compliance, the yield stress, the creep rate and",
            "the ductility are those at the end of the step. In a step the creep strains follow",
            "ordinary differential equations, which are solved by a Runge–Kutta method of order",
            "four with steps that are shortened until the stresses settle. Where the metal yields,",
            "the plastic strain follows from the flow rule of von Mises by the backward Euler",
            "method. *The total form* adds the jump of the stress at the start of each step and",
            "lets the body settle elastically.",
        ),
        text(
            "*The bound* uses a trial that creeps at a constant rate over each step. The first",
            "trial is a run with the usual creep rates plus $k$ times a backward run. That one",
            "goes from the end to the start and gives the effect on the damage of a little creep",
            "at each place and time. The best $k$ is taken. For the walls a quasi-Newton search",
            "then changes all rates to lower the bound. This search is not written for a metal",
            "that yields, so for the tube the first trial is kept and its bound is looser. A bound",
            "holds for every trial, so an incomplete search costs only sharpness.",
        ),
    ]
