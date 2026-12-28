"""Appendix B: derivations and numerical methods."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. Derivations and numerical methods {#app:derivations}",
        text(
            "The derivations below were also verified by computer algebra, in the folder",
            "`numerics/symbolic` of the paper. The file `links.md` identifies the verification of",
            "each equation.",
        ),
        "### Energy balance of the loading cycle in the rate form",
        text(
            "This derivation refers to @fig:forms b. Loading of the bar to the strain $x$ with",
            "the modulus $E$ requires the work $E x^2 \\/ 2$. The stress remains at $E x$ while",
            "the modulus grows. On unloading it decreases with the slope $E'$ and is zero at the",
            "strain $f = x - E x \\/ E'$. The bar returns $(E x)^2 \\/ (2 E')$, and the net work",
            "is $1\\/2 thin E x^2 (1 - E \\/ E') > 0$.",
        ),
        "### Stress rate of the layer",
        text(
            "For @eq:layer-stress the balance of forces gives $dot(sigma)_B = -phi thin",
            "dot(sigma)_L \\/ (1 - phi)$. Substitution into $dot(sigma)_B \\/ E_B + r_B =",
            "dot(sigma)_L \\/ E_L + r_L$ gives",
        ),
        tb.equation("r_B - r_L = dot(sigma)_L (1/E_L + phi / ((1 - phi) E_B)) = K dot(sigma)_L ."),
        "### Initial stress of a pre-carburised layer",
        text(
            "Both materials undergo the elastic strain $e$, so that $P = (phi E_L + (1 - phi)",
            "E_B) e$ and $sigma'_L (0) = E_L e$. With $sigma_L (0) = P$ for the layer formed",
            "under load,",
        ),
        tb.equation(
            "K (sigma'_L (0) - P) = (phi / ((1 - phi) E_B) + 1/E_L) thin ((1 - phi)(E_L - E_B)) / "
            "(phi E_L + (1 - phi) E_B) thin P = P (1/E_B - 1/E_L),"
        ),
        text(
            f"which is the value used with {n.name('before')}. Its other term, $(1 \\/ E_B - 1",
            "\\/ E_L)(s - P)$, gives the sum $s (1 \\/ E_B - 1 \\/ E_L)$. On unloading the",
            "stress of the layer decreases by $E_L e$. A layer that carried $P$ retains the",
            "stress $P - E_L e$, which is @eq:left.",
        ),
        "### Thin layer",
        text(
            "For @eq:thin and small $phi$ the stress of the bulk remains $P$, so that $r_B = A",
            "P^n$, and $K = 1 \\/ E_L$. With $r_L = A sigma_L^n \\/ s_c$, $y = sigma_L \\/ P$",
            "and $dif x \\/ dif t = A P^n E_B \\/ P$,",
        ),
        tb.equation(
            "(dif y) / (dif x) = (E_L (A P^n - A (y P)^n \\/ s_c)) / (P dot (A P^n E_B \\/ P)) = "
            "E_L / E_B (1 - y^n / s_c) ."
        ),
        text(
            "The creep strain of the layer is that of the section less the increase of the",
            "elastic strain of the layer, which in units of $P \\/ E_B$ is $(y - y(0)) E_B \\/",
            "E_L$. In steady-state creep $y^n = s_c$, so that both layers approach $y =",
            "s_c^(1\\/n)$, and their creep strains differ by $(E_L \\/ E_B - 1) E_B \\/ E_L$ in",
            "these units, which is $P (1 \\/ E_B - 1 \\/ E_L)$.",
        ),
        "### Exactness of the steady-state bound for a bar",
        text(
            f"This derivation refers to {n.name('every-course')}. A bar under a dead load has",
            "the stress $P > 0$ irrespective of its modulus. A material of the band creeps at",
            "the stress $s$ at any rate $y$ up to $A abs(s)^n$, in the direction of the stress.",
            "The trial field has the stress $P$ and the strain rate $epsilon(dot(hat(u))) = 0$, so",
            "that its creep rate is zero, and $k = P delta \\/ n$. For $s > 0$ the bracket of",
            "@eq:gap is",
        ),
        tb.equation("(P - s) y + (k y) / delta = y (P + P/n - s) .", label="eq:bar-bracket"),
        text(
            "For $s < 0$ it is not positive, since $n >= 1$. For $s < P + P \\/ n$ its maximum",
            "is at the highest rate, $y = A s^n$, and for larger $s$ at $y = 0$, where it is",
            "zero. Along the upper limit of the band its derivative is",
        ),
        tb.equation(
            "dif / (dif s) [A s^n (P + P/n - s)] = (n + 1) A s^(n - 1) (P - s) .",
            label="eq:bar-slope",
        ),
        text(
            "The derivative changes sign only at $s = P$, where the maximum is attained. Its",
            "value is $k A P^n \\/ delta$. The initial stress of the trial field equals that of",
            "the bar, so that $cal(W)_0 = 0$, and the bound is $T A P^n \\/ delta$, which is the",
            "damage of the fastest-creeping material in the band.",
        ),
        "### Numerical methods",
        text(
            "*Time integration.* Within each time step the compliance, the yield stress, the",
            "creep rate and the ductility are constant, with the values at the time at which the",
            "layer has reached the mean of its depths at the two ends of the step. The first",
            "step uses the values at load application. Within a step the creep strains satisfy",
            "ordinary differential equations, which are integrated by a fourth-order Runge–Kutta",
            "method with a step that does not exceed the relaxation time of the most highly",
            "stressed point. Where the material yields, the plastic strain follows from the von",
            "Mises flow rule by the backward Euler method. In the total form the discontinuous",
            "change of the stress is added at the start of each step, and the body is brought",
            "into elastic equilibrium.",
        ),
        text(
            "*Evaluation of the bound.* The initial trial solution is the solution for the",
            "reference creep rates plus $k$ times an adjoint solution, which gives the",
            "sensitivity of the damage to a small creep strain at each position and time. The",
            "optimal $k$ is used. For the walls the bound is then reduced by a quasi-Newton",
            "search. This search is not implemented here for a yielding material, so that the",
            "initial trial solution is retained for the tube. The bound holds for every trial",
            "solution, and an unfavourable choice affects only its sharpness.",
        ),
    ]
