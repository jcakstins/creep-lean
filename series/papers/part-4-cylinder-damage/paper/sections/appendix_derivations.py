"""Appendix C: the steps behind the results that the text states with a source or in a line."""

from __future__ import annotations

from paperkit import (
    Context,
    text,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix C. Derivations {#app:derivations}",
        text(
            "The results of @sec:model are known for a wall of one or two materials. The",
            "steps for a graded wall are below, with those of @sec:results and",
            "@sec:prediction that the text leaves out. All of it is also proved in Lean",
            "(Appendix B).",
        ),
        text(
            f"*{n.name('closed-ends')}.* With no axial creep the axial deviatoric stress is",
            "zero by the flow rule, so $sigma_z = (sigma_r + sigma_theta) \\/ 2$.",
            "Equilibrium gives $sigma_theta = sigma_r + r sigma_r'$, so",
            "$2 r sigma_z = 2 r sigma_r + r^2 sigma_r' = (r^2 sigma_r)'$. The axial force is",
            "$integral_a^b 2 pi r sigma_z dif r = pi [b^2 sigma_r (b) - a^2 sigma_r (a)] =",
            "pi a^2 P$, with $sigma_r (a) = -P$ and $sigma_r (b) = 0$. No creep law enters.",
        ),
        text(
            f"*@eq:record ({n.name('surface-strain')}).* The radial and hoop creep rates",
            "are $dot(u)'$ and $dot(u) \\/ r$. With no axial creep and no change of volume",
            "they sum to zero, so $(r dot(u))' = 0$ and $r dot(u) = b dot(u)(b)$. Hence",
            "$dot(epsilon)_theta (r) = (b \\/ r)^2 dot(epsilon)_theta (b)$ and",
            "$dot(epsilon)_r = -dot(epsilon)_theta$. The equivalent rate is",
            "$sqrt(2 (dot(epsilon)_r^2 + dot(epsilon)_theta^2) \\/ 3) =",
            "2 dot(epsilon)_theta \\/ sqrt(3)$.",
        ),
        text(
            f"*@eq:steady ({n.name('steady')}).* By @eq:record the equivalent creep rate is",
            "$g \\/ r^2$ with one constant $g$. Norton's law with the creep strength",
            "$kappa (r)$, $dot(overline(epsilon))^c = (overline(sigma) \\/ kappa)^n$, then",
            "gives $overline(sigma) = c kappa (r) r^(-2 \\/ n)$ with $c^n = g$. Equilibrium",
            "and the first of @eq:state give",
            "$sigma_r' = (sigma_theta - sigma_r) \\/ r = 2 overline(sigma) \\/ (sqrt(3) r) =",
            "(2 c \\/ sqrt(3)) kappa (r) r^(-1 - 2 \\/ n)$. Integrating from $a$ to $b$, with",
            "$sigma_r (b) - sigma_r (a) = P$, gives $P = 2 c W \\/ sqrt(3)$, so",
            "$c = sqrt(3) P \\/ (2 W)$. That is @eq:steady, and the creep rate is",
            "$c^n \\/ r^2$. For a ring of uniform strength,",
            "$integral_(a_j)^(b_j) s^(-1 - 2 \\/ n) dif s =",
            "n (a_j^(-2 \\/ n) - b_j^(-2 \\/ n)) \\/ 2 = w_j$. Conversely, the stresses of",
            "@eq:steady meet every equation of @sec:model and the two pressures, so a steady",
            "state exists for every strength that is positive and continuous but for jumps.",
            "By @eq:steady the reduced stress $overline(sigma) r^(2 \\/ n)$ is $c kappa (r)$,",
            "greater where the wall is stronger.",
        ),
        text(
            f"*{n.name('uniform')}.* The layer enters @eq:steady only through its part of",
            "$W$, the sum of $w_j kappa_j$ over its rings. A uniform layer of strength",
            "$overline(kappa)$ has the same sum, so $W$, the constant $c$, the creep rate at",
            "every radius and the von Mises stress outside the layer are unchanged. So are the",
            "other stresses there: $sigma_r$ is $-P$ plus the integral of $sigma_r'$ from the",
            "bore, and $sigma_theta$ and $sigma_z$ follow from the two. Inside the layer,",
            "$overline(sigma) = c kappa_j r^(-2 \\/ n)$ is $kappa_j \\/ overline(kappa)$ times",
            "the stress of the uniform layer at the same radius.",
        ),
        text(
            f"*@eq:tube ({n.name('surface-strain')}).* The tube is in its steady state for the",
            "time $t$. By @eq:record the equivalent creep strain at the depth $x$ is",
            "$2 (b \\/ (b - x))^2 epsilon_theta (b) \\/ sqrt(3)$, with",
            "$epsilon_theta (b) = t dot(epsilon)_theta (b)$. The creep damage there is this",
            "strain over the ductility $F d(x)$. Set it to one and solve for",
            "$epsilon_theta (b)$.",
        ),
        text(
            f"*@eq:state and @eq:factor ({n.name('stress-state')}).* Write",
            "$Delta = sigma_theta - sigma_r$. With $sigma_z = (sigma_r + sigma_theta) \\/ 2$",
            "the three differences of principal stresses are $Delta$, $Delta \\/ 2$ and",
            "$Delta \\/ 2$, so $overline(sigma)^2 = (Delta^2 + Delta^2 \\/ 4 + Delta^2 \\/ 4)",
            "\\/ 2 = 3 Delta^2 \\/ 4$. The mean stress is",
            "$sigma_r + Delta \\/ 2 = sigma_r + overline(sigma) \\/ sqrt(3)$, and the largest",
            "principal stress is $sigma_theta = sigma_r + 2 overline(sigma) \\/ sqrt(3)$.",
            "Putting the two ratios into @eq:spindler, the exponent is",
            "$p (1 - 2 \\/ sqrt(3)) + q (1 - sqrt(3)) \\/ 2 -",
            "(p + 3 q \\/ 2) sigma_r \\/ overline(sigma)$, which is @eq:factor.",
        ),
        text(
            f"*@eq:layer ({n.name('layer-triaxiality')}).* From the equilibrium equation",
            "above and $sigma_r (b) = 0$,",
            "$sigma_r (r) = -integral_r^b 2 overline(sigma)(s) \\/ (sqrt(3) s) dif s$. Where",
            "the strength does not fall from $r$ to $b$,",
            "$overline(sigma)(s) = c kappa (s) s^(-2 \\/ n) >=",
            "overline(sigma)(r) (s \\/ r)^(-2 \\/ n)$. So",
            "$sigma_r (r) <= -(2 overline(sigma)(r) r^(2 \\/ n) \\/ sqrt(3))",
            "integral_r^b s^(-1 - 2 \\/ n) dif s =",
            "-(n \\/ sqrt(3)) overline(sigma)(r) [1 - (r \\/ b)^(2 \\/ n)]$, with equality",
            "when the strength is uniform from $r$ to $b$. If the strength is greater",
            "everywhere between $r$ and $b$, the first inequality is strict there, and so is",
            "the result. For a depth $x = b - r$ much less than $b$,",
            "$1 - (r \\/ b)^(2 \\/ n)$ is about $2 x \\/ (n b)$.",
        ),
        text(
            f"*@eq:damage ({n.name('surface-damage')}).* At the outer surface the creep rate",
            "is $c^n \\/ b^2 = [sqrt(3) P \\/ (2 W)]^n \\/ b^2$ and the multiaxial ductility is",
            "$d F_0$. The time to a given damage is proportional to the ductility over the",
            "rate, that is to $d W^n$. $F_0$, $P$ and $b$ are the same with and without the",
            "layer. The plain tube has $W_0$ and a ductility $f$ times higher, which gives",
            "the ratio $(1 \\/ f)(W \\/ W_0)^n$.",
        ),
    ]
