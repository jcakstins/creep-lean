"""Appendix B: derivations that the text gives in a line."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text

from tube import LOADING


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. Derivations {#app:derivations}",
        text(
            "Each derivation here is also checked by computer algebra, in the folder",
            "`numerics/symbolic` of the paper.",
        ),
        "### A load that does not jump gives one history",
        text(
            f"*{n.name('history')}, a history exists.* Solve @eq:balance and @eq:fit for the",
            f"stress ({n.name('mesh')}). It is the elastic stress $z_i (t)$, which is continuous,",
            "plus a linear function $x_i$ of all creep strains. So the creep strains obey an",
            "ordinary differential equation, $dot(c)_i = f_i (z_i + x_i, t)$. Cut the law off at a",
            "high stress $C$: where the stress is larger, take the rate at the stress of size $C$",
            "in the same direction. The new right side is bounded and Lipschitz, so by the theorem",
            "of Picard and Lindelöf it has a solution for the whole time. It remains to choose $C$",
            "so high that the stress never reaches it. The stresses $x$ balance no load. So",
            "@eq:balance and @eq:fit give for their energy $cal(U) = 1\\/2 sum_i phi_i thin x_i :",
            "S_i x_i$",
        ),
        tb.equation(
            "dot(cal(U)) = - sum_i phi_i thin x_i : dot(c)_i <= sum_i phi_i M_i norm(x_i),",
            label="eq:existence",
        ),
        text(
            "where $M_i$ is the largest size of $f_i$ at stresses no larger than the largest",
            "elastic stress. The second step holds because the rate is $f_i (a (z_i + x_i), t)$",
            "with a factor $0 < a <= 1$. More stress never means less creep, so $(f_i (a (z_i +",
            "x_i), t) - f_i (a z_i, t)) : a x_i >= 0$, and $x_i : dot(c)_i >= x_i : f_i (a z_i, t)",
            ">= - M_i norm(x_i)$. Each $norm(x_i)$ is at most a multiple of $sqrt(cal(U))$. So by",
            "@eq:existence $sqrt(cal(U))$ grows at most at a constant rate, which does not depend",
            "on $C$. This limits the stress for the time in question, and $C$ is chosen above the",
            "limit.",
        ),
        text(
            f"*{n.name('history')}, it is the only one.* Let $x_i$ be the difference of the",
            "stresses of two histories, $sigma'_i$ and $sigma_i$, with the same law, load and",
            "given strains. It balances no load, and its energy does not grow, because",
            "$dot(cal(U)) = - sum_i phi_i thin x_i : (f_i (sigma'_i, t) - f_i (sigma_i, t)) <= 0$.",
            "It is zero at the start. So the stresses are the same at all times, hence the creep",
            "rates and the creep strains. For Norton's law let $z$ be the angle between the",
            "deviators of two stresses, of the sizes $p$ and $q$. The rates have the sizes $A p^n$",
            "and $A q^n$ in the same directions, so",
        ),
        tb.equation(
            "(f(x) - f(y)) : (x - y) = A (p^n - q^n)(p - q) + A (p^n q + q^n p)(1 - cos z) >= 0.",
            label="eq:norton",
        ),
        text(
            "For $n >= 1$ the law has a bounded slope on every bounded set of stresses, so it is",
            "Lipschitz there.",
        ),
        "### The steady state of three fibres",
        text(
            f"*{n.name('fibres')}.* Stresses $1 + x$, $1 - 2 x$, $1 + x$ at the",
            "depths $1, 0, -1$ have the mean 1 and no moment. A plane section needs a middle rate",
            "that is the mean of the outer two, $2 (1 - 2 x)^n = (1 + x)^n + k (1 + x)^n$. The",
            "root of order $n$ gives $1 + x = q (1 - 2 x)$ with $q = (2 \\/ (1 + k))^(1\\/n)$, so",
            "$x = (q - 1) \\/ (1 + 2 q)$. For $k < 1$ we have $q > 1$ and $x > 0$. For $n = 1$",
            "this is $x = (1 - k) \\/ (5 + k)$ and $1 + x = 6 \\/ (5 + k)$.",
        ),
        text(
            "The way to it for $n = 1$: from the start on the stresses have the same form with a",
            "function $x(t)$, and the section stays plane if the rate of the middle fibre, elastic",
            "and creep, is the mean of the outer two. In units with $E = 1$ and $A sigma_N = 1$",
            "this reads $6 dot(x) = (1 - k) - (5 + k) x$ with $x(0) = 0$. So $x (t) = x_oo (1 -",
            "e^(-(5 + k) t \\/ 6))$ with the steady value $x_oo = (1 - k) \\/ (5 + k)$, and $x (t)",
            "> 0$ for $t > 0$. The creep strain of fibre 1 is $integral_0^t (1 + x) dif t > t$.",
        ),
        "### Cases in which the bound is exact",
        text(
            "*One bar, displacement.* Take a bar with modulus 1 under the stress $q$ and the band",
            "$x \\/ F <= y <= F x$ (times a constant rate, left out). The largest strain at the",
            "time $T$ is $q + F q T$. As the trial take the constant creep rate $r = F (q - k)$",
            "under the stress $q + k$. On the fast edge the bracket of @eq:gap is $(q + k - x)(F x",
            "- r)$. It is largest at $x = q$ and has the value $F k^2$ there. With $f = 1$,",
            f"{n.name('one-run')} gives",
        ),
        tb.equation(
            "P(u) <= (q + k + r T) - k + 1/k thin F k^2 T = q + F (q - k) T + F k T = q + F q T,"
        ),
        text(
            "which is the largest strain itself. On the slow edge the bracket is $(q + k - x)(x",
            "\\/ F - r)$. Its largest value is at most $F k^2$ if $q (F - 1) \\/ (F + 1) <= k <=",
            "q$. Inside the band the bracket is linear in $y$, so its largest value is on an edge.",
            "Such a $k$ makes the bound exact for the whole band.",
        ),
        text(
            "*One bar, damage.* With the ductility $D$ the harm is $g = y \\/ D$, and the damage",
            "of the fastest material is $F q T \\/ D$. For the trial rate $r = F (q - k \\/ D)$",
            "under the stress $q$ the bracket of @eq:harm-gap on the fast edge is $(q - x)(F x -",
            "r) + k F x \\/ D$. It is largest at $x = q$, with the value $k F q \\/ D$, and",
            f"{n.name('damage')} gives $F q T \\/ D$. On the slow edge the bracket is no larger",
            "under the same condition with $k \\/ D$ in place of $k$.",
        ),
        text(
            "*Any structure, one linear law.* Let the material be known and creep as $dot(c)_i =",
            "H_i sigma_i$. For the trial $hat(c) = c + k b$ with the backward run of @eq:backward",
            "the difference of trial and truth is $x = k a$ in stress and $k b$ in creep strain,",
            "so the gap is $(H hat(sigma) - hat(r))^2 \\/ (4 H) = k^2 H a^2$. In @eq:rate the work",
            "is $- x_i dot(e)_i = k a_i thin H_i thin k a_i$, which is the same. At the end $b (T)",
            f"= 0$, so $x = k sigma_P$, and step 2 of the proof of {n.name('one-run')} has no loss",
            "either. All its steps are then equations, and the bound equals $P(u)$.",
        ),
        "### The weak form in components {#app:weak}",
        text(
            f"*{n.name('weak-form')}, in components.* With a sum over repeated indices, the",
            "product rule and the symmetry of $sigma$ give",
        ),
        tb.equation(
            "partial_i (sigma_(i j) v_j) = (partial_i sigma_(i j)) v_j + sigma_(i j) partial_i v_j "
            "= - f_j v_j + sigma_(i j) thin 1/2 (partial_i v_j + partial_j v_i) = - f dot v + "
            "sigma : epsilon(v)."
        ),
        text(
            "The integral of the left side over the body is that of $n_i sigma_(i j) v_j =",
            "macron(t) dot v$ over its surface. Where a layer ends, the integrals are taken over",
            "layer and metal apart. On the face between them only the components $n_i sigma_(i j)$",
            "do work. They are the same on both sides, and $n$ is opposite, so their work cancels.",
        ),
        "### A wall with a thin layer {#app:layer}",
        text(
            f"*{n.name('layer')} (c).* Let the depth $z$ run from the face of the layer, 0, to",
            "the far face, 1. The creep rate is $1 + phi (a + b z)$ to first order, over that of",
            "the metal alone. The metal then has the stress $1 + phi (a + b z) \\/ n$, and the",
            "layer $m$ at $z = 0$. Force and moment have the values 1 and $1\\/2$ of the mean",
            "stress if",
        ),
        tb.equation("1/n (a + b/2) + (m - 1) = 0, quad quad 1/n (a/2 + b/3) = 0,"),
        text(
            "so $a = -4 n (m - 1)$ and $b = 6 n (m - 1)$. This gives $a$ at the layer, $a + b = 2",
            "n (m - 1)$ at the far face, and $a + 11 b \\/ 12 = 3\\/2 thin n (m - 1)$ for the mean",
            "of the last sixth.",
        ),
        "### Slices with different moduli",
        text(
            "The layer of @sec:wall is stiffer than the metal. A slice with the modulus $m E$ and",
            "the creep law $B sigma^n$ is treated with the stress $z = sigma \\/ sqrt(m)$ and the",
            "strain $sqrt(m) thin epsilon$. In these variables its modulus is $E$, its law is $B",
            "m^((n + 1)\\/2) z^n$, and the work $sigma epsilon$ is unchanged. So the theorems",
            "apply as they stand.",
        ),
        "### The stresses in a tube",
        text(
            "For @fig:tube. In steady creep the difference $sigma_theta - sigma_r$ falls with",
            f"$r^(-2\\/n)$ (proof of {n.name('tube')}). Equilibrium with $sigma_r = -p$ at the",
            "bore and $sigma_r = 0$ outside then gives",
        ),
        tb.equation(
            "sigma_r = -p thin ((b\\/r)^(2\\/n) - 1) / (beta^(2\\/n) - 1), quad "
            "sigma_theta = p thin (1 - (1 - 2\\/n) (b\\/r)^(2\\/n)) / (beta^(2\\/n) - 1), quad "
            "sigma_z = (sigma_r + sigma_theta) / 2."
        ),
        text(
            "For $n = 1$ these are the stresses at the first loading. The slope of the hoop stress",
            "has the sign of $1 - 2 \\/ n$. So for $n < 2$ the hoop stress is largest at the bore,",
            "and for $n > 2$ it is largest outside.",
        ),
        "### The elastic pipe",
        text(
            "For @sec:mesh. A closed tube with the radii $a < b$ under the pressure $p$ has the",
            "axial stress $K = p a^2 \\/ (b^2 - a^2)$, the hoop stress $K (1 + b^2 \\/ r^2)$ and",
            "the radial stress $K (1 - b^2 \\/ r^2)$. The hoop strain is $K (1 - 2 nu + (1 + nu)",
            "b^2 \\/ r^2) \\/ E$. The mean of $1 \\/ r^2$ over the wall is $2 ln(b \\/ a) \\/ (b^2",
            "- a^2)$, which gives the value in the text.",
        ),
        "### How the numbers are computed",
        text(
            "*Runs.* The creep strains obey ordinary differential equations. They are solved by a",
            "Runge–Kutta method of order four with steps that are shortened until the stresses",
            "move by a small part of the time in which they settle. *The trial* creeps at a",
            "constant rate over each step of a time grid, and its stresses follow from the elastic",
            "stiffness. So the trial obeys @eq:balance and @eq:fit to rounding error, whatever its",
            "creep strains are, and the bound holds for it. *The gap* is computed at the ends of",
            f"each step by a search over $p$ in {n.name('gap')} on a grid, refined at the best",
            "point. *The backward run* uses the slopes of the forward run at the same times. *The",
            "search* for a better trial changes the creep rates of all points and steps with a",
            "quasi-Newton method. *The plastic strain* of @sec:boiler follows from the flow rule",
            f"of von Mises while the load comes on in {LOADING} equal steps, each by the backward",
            "Euler method.",
        ),
    ]
