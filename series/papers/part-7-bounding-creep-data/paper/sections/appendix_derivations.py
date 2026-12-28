"""Appendix B: derivations and numerical methods."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text

from tube import LOADING


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix B. Derivations and numerical methods {#app:derivations}",
        text(
            "The derivations below were also verified by computer algebra, in the folder",
            "`numerics/symbolic` of the paper.",
        ),
        "### Existence and uniqueness of the history",
        text(
            f"*Existence ({n.name('history')}).* @eq:balance and @eq:fit are solved for the stress",
            f"({n.name('mesh')}). It is the elastic stress $z_i (t)$, which is continuous, plus a",
            "linear function $x_i$ of all creep strains. So the creep strains satisfy an ordinary",
            "differential equation, $dot(c)_i = f_i (z_i + x_i, t)$. The law is truncated at a",
            "high stress $C$: where the stress is larger, the rate at the stress of magnitude $C$",
            "in the same direction is used. The new right side is bounded and Lipschitz, so by the",
            "theorem of Picard and Lindelöf it has a solution for the whole time. It remains to",
            "choose $C$ so high that the stress never reaches it. The stresses $x$ are in",
            "equilibrium with zero load. So @eq:balance and @eq:fit give for their energy $cal(U)",
            "= 1\\/2 sum_i phi_i thin x_i : S_i x_i$",
        ),
        tb.equation(
            "dot(cal(U)) = - sum_i phi_i thin x_i : dot(c)_i <= sum_i phi_i M_i norm(x_i),",
            label="eq:existence",
        ),
        text(
            "where $M_i$ is the largest magnitude of $f_i$ at stresses no larger than the largest",
            "elastic stress. The second step holds because the rate is $f_i (a (z_i + x_i), t)$",
            "with a factor $0 < a <= 1$. The creep law is monotone, so $(f_i (a (z_i + x_i), t) -",
            "f_i (a z_i, t)) : a x_i >= 0$, and $x_i : dot(c)_i >= x_i : f_i (a z_i, t) >= - M_i",
            "norm(x_i)$. Each $norm(x_i)$ is at most a multiple of $sqrt(cal(U))$. So by",
            "@eq:existence $sqrt(cal(U))$ increases at most at a constant rate, which does not",
            "depend on $C$. This limits the stress for the time considered, and $C$ is chosen",
            "above the limit.",
        ),
        text(
            f"*Uniqueness ({n.name('history')}).* Let $x_i$ be the difference of the stresses of",
            "two histories, $sigma'_i$ and $sigma_i$, with the same law, load and prescribed",
            "strains. It is in equilibrium with zero load, and its energy does not increase,",
            "because $dot(cal(U)) = - sum_i phi_i thin x_i : (f_i (sigma'_i, t) - f_i (sigma_i,",
            "t)) <= 0$. It is zero initially. So the stresses are the same at all times, hence the",
            "creep rates and the creep strains. For Norton's law let $z$ be the angle between the",
            "deviators of two stresses, of the magnitudes $p$ and $q$. The rates have the",
            "magnitudes $A p^n$ and $A q^n$ in the same directions, so",
        ),
        tb.equation(
            "(f(x) - f(y)) : (x - y) = A (p^n - q^n)(p - q) + A (p^n q + q^n p)(1 - cos z) >= 0.",
            label="eq:norton",
        ),
        text(
            "For $n >= 1$ the law has a bounded slope on every bounded set of stresses, so it is",
            "Lipschitz there.",
        ),
        "### Steady state of the three-fibre section",
        text(
            f"*Steady state ({n.name('fibres')}).* Stresses $1 + x$, $1 - 2 x$, $1 + x$ at the",
            "depths $1, 0, -1$ have the mean 1 and no moment. A plane section requires a middle",
            "rate that is the mean of the outer two, $2 (1 - 2 x)^n = (1 + x)^n + k (1 + x)^n$.",
            "The root of order $n$ gives $1 + x = q (1 - 2 x)$ with $q = (2 \\/ (1 +",
            "k))^(1\\/n)$, so $x = (q - 1) \\/ (1 + 2 q)$. For $k < 1$, $q > 1$ and $x > 0$. For",
            "$n = 1$ this is $x = (1 - k) \\/ (5 + k)$ and $1 + x = 6 \\/ (5 + k)$.",
        ),
        text(
            "*Transient for $n = 1$.* From the initial state on the stresses have the same form",
            "with a function $x(t)$, and the section remains plane if the rate of the middle",
            "fibre, elastic and creep, is the mean of the outer two. In units with $E = 1$ and $A",
            "sigma_N = 1$ this reads $6 dot(x) = (1 - k) - (5 + k) x$ with $x(0) = 0$. So $x (t) =",
            "x_oo (1 - e^(-(5 + k) t \\/ 6))$ with the steady value $x_oo = (1 - k) \\/ (5 + k)$,",
            "and $x (t) > 0$ for $t > 0$. The creep strain of fibre 1 is $integral_0^t (1 + x) dif",
            "t > t$.",
        ),
        "### Cases in which the bound is exact",
        text(
            "*Single bar, displacement.* A bar with modulus 1 under the stress $q$ is considered,",
            "with the band $x \\/ F <= y <= F x$ (times a constant rate, omitted). The largest",
            "strain at the time $T$ is $q + F q T$. The trial solution has the constant creep rate",
            "$r = F (q - k)$ under the stress $q + k$. On the upper limit of the band the bracket",
            "of @eq:gap is $(q + k - x)(F x - r)$. It is largest at $x = q$ and has the value $F",
            f"k^2$ there. With $f = 1$, {n.name('one-run')} gives",
        ),
        tb.equation(
            "P(u) <= (q + k + r T) - k + 1/k thin F k^2 T = q + F (q - k) T + F k T = q + F q T,"
        ),
        text(
            "which is the largest strain itself. On the lower limit the bracket is $(q + k - x)(x",
            "\\/ F - r)$. Its largest value is at most $F k^2$ if $q (F - 1) \\/ (F + 1) <= k <=",
            "q$. Inside the band the bracket is linear in $y$, so its largest value is on a limit.",
            "Such a $k$ makes the bound exact for the whole band.",
        ),
        text(
            "*Single bar, damage.* With the ductility $D$ the damage measure is $g = y \\/ D$,",
            "and the damage of the material with the highest creep rate is $F q T \\/ D$. For",
            "the trial rate $r = F (q - k \\/ D)$ under the stress $q$ the bracket of",
            "@eq:harm-gap on the upper limit is $(q - x)(F x - r) + k F x \\/ D$. It is largest",
            f"at $x = q$, with the value $k F q \\/ D$, and {n.name('damage')} gives $F q T \\/",
            "D$. On the lower limit the bracket is no larger under the same condition with $k",
            "\\/ D$ in place of $k$.",
        ),
        text(
            "*Any structure, one linear law.* Let the material be known and creep as $dot(c)_i =",
            "H_i sigma_i$. For the trial solution $hat(c) = c + k b$ with the adjoint solution of",
            "@eq:backward the difference of the trial solution and the actual solution is $x = k",
            "a$ in stress and $k b$ in creep strain, so the gap is $(H hat(sigma) - hat(r))^2 \\/",
            "(4 H) = k^2 H a^2$. In @eq:rate the work is $- x_i dot(e)_i = k a_i thin H_i thin k",
            "a_i$, which is the same. At the end $b (T) = 0$, so $x = k sigma_P$, and step 2 of",
            f"the proof of {n.name('one-run')} holds with equality as well. All its steps are then",
            "equations, and the bound equals $P(u)$.",
        ),
        "### Weak form of equilibrium in components {#app:weak}",
        text("The derivative with respect to the coordinate $i$ is written $partial_i$."),
        text(
            f"*Single block ({n.name('weak-form')}).* With a sum over repeated indices, the",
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
            "the layer and the bulk separately. On the face between them only the components $n_i",
            "sigma_(i j)$ do work. They are the same on both sides, and $n$ is opposite, so their",
            "work cancels.",
        ),
        "### Wall with a thin layer {#app:layer}",
        text(
            f"*First-order solution ({n.name('layer')} (c)).* Let the depth $z$ run from the face",
            "of the layer, 0, to the opposite face, 1. The creep rate, normalised by that of the",
            "bulk material alone, is $1 + phi (a + b z)$ to first order. The bulk then has the",
            "stress $1 + phi (a + b z) \\/ n$, and the layer $m$ at $z = 0$. Force and moment have",
            "the values 1 and $1\\/2$ of the mean stress if",
        ),
        tb.equation("1/n (a + b/2) + (m - 1) = 0, quad quad 1/n (a/2 + b/3) = 0,"),
        text(
            "so $a = -4 n (m - 1)$ and $b = 6 n (m - 1)$. This gives $a$ at the layer, $a + b = 2",
            "n (m - 1)$ at the opposite face, and $a + 11 b \\/ 12 = 3\\/2 thin n (m - 1)$ for the",
            "mean of the last sixth.",
        ),
        "### Slices with different moduli",
        text(
            "The layer of @sec:wall is stiffer than the bulk. A slice with the modulus $m E$ and",
            "the creep law $B sigma^n$ is described by the stress $z = sigma \\/ sqrt(m)$ and the",
            "strain $sqrt(m) thin epsilon$. In these variables its modulus is $E$, its law is $B",
            "m^((n + 1)\\/2) z^n$, and the work $sigma epsilon$ is unchanged. The theorems",
            "therefore apply without modification.",
        ),
        "### Stresses in a thick-walled tube",
        text(
            "These are the stresses of @fig:tube. In steady-state creep the difference",
            f"$sigma_theta - sigma_r$ is proportional to $r^(-2\\/n)$ (proof of {n.name('tube')}).",
            "Equilibrium with $sigma_r = -p$ at the bore and $sigma_r = 0$ at the outer surface",
            "then gives",
        ),
        tb.equation(
            "sigma_r = -p thin ((b\\/r)^(2\\/n) - 1) / (beta^(2\\/n) - 1), quad "
            "sigma_theta = p thin (1 - (1 - 2\\/n) (b\\/r)^(2\\/n)) / (beta^(2\\/n) - 1), quad "
            "sigma_z = (sigma_r + sigma_theta) / 2."
        ),
        text(
            "For $n = 1$ these are the stresses at first loading. The slope of the hoop stress has",
            "the sign of $1 - 2 \\/ n$. So for $n < 2$ the hoop stress is largest at the bore, and",
            "for $n > 2$ it is largest at the outer surface.",
        ),
        "### Elastic solution for the pipe",
        text(
            "This solution is used in @sec:mesh. A closed tube with the radii $a < b$ under the",
            "pressure $p$ has the axial stress $K = p a^2 \\/ (b^2 - a^2)$, the hoop stress $K (1",
            "+ b^2 \\/ r^2)$ and the radial stress $K (1 - b^2 \\/ r^2)$. The hoop strain is $K (1",
            "- 2 nu + (1 + nu) b^2 \\/ r^2) \\/ E$. The mean of $1 \\/ r^2$ over the wall is $2",
            "ln(b \\/ a) \\/ (b^2 - a^2)$, which gives the value in the text.",
        ),
        "### Numerical methods",
        text(
            "*Time integration.* The creep strains satisfy ordinary differential equations. They",
            "are integrated by a fourth-order Runge–Kutta method, with steps that are reduced",
            "until they are a small fraction of the relaxation time of the stresses. *Trial",
            "solution.* The trial solution has a constant creep rate over each step of a time",
            "grid, and its stresses follow from the elastic stiffness. It therefore satisfies",
            "@eq:balance and @eq:fit to rounding error, whatever its creep strains are, and the",
            "bound holds for it. *Gap.* The gap is evaluated at the ends of each step by a search",
            f"over $p$ in {n.name('gap')} on a grid, refined at the best point. *Adjoint",
            "solution.* The slopes of the forward solution at the same times are used.",
            "*Optimisation.* The creep rates of the trial solution at all points and steps are",
            "varied by a quasi-Newton method. *Plastic strain.* The plastic strain of @sec:boiler",
            f"follows from the von Mises flow rule. The load is applied in {LOADING} equal steps,",
            "each integrated by the backward Euler method.",
        ),
    ]
