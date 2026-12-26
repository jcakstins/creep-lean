"""Section 2: the body, its finite element model and the band."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text

import schematic


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Setting {#sec:setting}",
        "### Stress, strain and work",
        text(
            "The stress $sigma$ at a point is a symmetric tensor. It has nine components $sigma_(a",
            "b)$, six of them different, and gives the force on any small face through the point",
            "(@fig:body c). Strain is a tensor of the same kind. Only one product of two tensors",
            "is needed here, the *work* of a stress on a strain:",
        ),
        tb.equation(
            "sigma : epsilon = sum_(a, b) sigma_(a b) epsilon_(a b), quad quad "
            "norm(sigma)^2 = sigma : sigma",
            label="eq:work",
        ),
        text(
            "With this product tensors behave like vectors of nine numbers, and $sigma : epsilon$",
            "is the scalar product. This is all the tensor algebra that the theorems use, and it",
            "is why they hold for a bar with one stress and for a solid with six alike.",
        ),
        tb.figure(
            schematic.body(),
            caption=(
                "The model. (a) A body under a load $Q$ that may change with time, on supports, "
                "cut into elements. (b) An element: ten nodes, whose displacements are the "
                "unknowns, and integration points, where stress and creep strain are kept. (c) "
                "The stress at one point; the components on the hidden faces are left out."
            ),
            label="fig:body",
        ),
        "### The model {#sec:model}",
        text(
            "A finite element model has displacements $u$ and integration points $i = 1, 2, dots$",
            "with the weights $phi_i > 0$, which are shares of the volume. The matrix $Y_i$ gives",
            "the strain $Y_i u$ at point $i$. At every instant $t$",
        ),
        tb.equation(
            'sum_i phi_i thin sigma_i : Y_i v = Q(t) (v) quad "for every displacement" v',
            label="eq:balance",
        ),
        tb.equation("S_i sigma_i + c_i + m_i (t) = Y_i u", label="eq:fit"),
        tb.equation("(sigma_i, dot(c)_i) in M_i (t), quad quad c_i (0) = 0", label="eq:band"),
        text(
            "@eq:balance is the principle of virtual work: the stresses balance the load. In",
            "@eq:fit the strain is the sum of the elastic strain $S_i sigma_i$, the creep strain",
            "$c_i$ and a given strain $m_i$, such as thermal strain. The compliance $S_i$ is",
            "Hooke's law, with a modulus $E$ and a Poisson's ratio $nu$ that may differ from point",
            "to point.",
        ),
        text(
            "@eq:band is where this paper departs from the usual model. Instead of a creep law it",
            "has a *band* $M_i (t)$: the set of all pairs of a stress and a creep rate that the",
            "data allow together. For one stress and increasing curves $g <= h$ it is",
        ),
        tb.equation(
            "M = {(x, y) : g(x) <= y <= h(x)},",
            label="eq:one-stress",
        ),
        text("and for von Mises creep"),
        tb.equation(
            'M = {(x, y) : quad tr y = 0, quad y = lambda thin op("dev") x '
            '"with" lambda >= 0, quad g(norm(op("dev") x)) <= norm(y) <= h(norm(op("dev") x))}.',
            label="eq:mises",
        ),
        text(
            'Here $op("dev") x$ is the deviator, the part of the stress that changes the shape.',
            "So the metal creeps in the direction of its deviator without a change of volume, and",
            "only the size of the rate is uncertain. A *material in the band* is any history that",
            "obeys @eq:balance, @eq:fit and @eq:band. It may harden or soften, depend on its",
            "past, and be another one at every point and instant. The scatter need not be a",
            "factor on one curve.",
        ),
        n.statement(
            "mesh",
            """Hooke's law with $E > 0$ and $-1 < nu < 1\\/2$ (in $d$ dimensions
            $nu < 1\\/(d - 1)$) is symmetric and stores positive energy. If the supports hold the
            mesh, @eq:balance and @eq:fit have a solution for every load and every creep strain. If
            every point carries one stress, the stresses are""",
            """$sigma_i = sigma_i^"el" (t) + E_i (sum_j R_(i j) c_j - c_i),$ where
            $sigma_i^"el"$ is the stress without creep and the *redistribution matrix* $R$ is a
            projection that depends on the elastic stiffness alone.""",
        ),
        text(
            "$R_(i j) c_j$ is the strain at point $i$ that the structure takes up when point $j$",
            "creeps by $c_j$. If $R_(i j) > 0$, creep at $j$ hands stress over to $i$. If $R_(i j)",
            "< 0$, it unloads $i$. This sign decides everything in @sec:two.",
        ),
        "### Creep damage {#sec:damage-setting}",
        text(
            "Creep damage by ductility exhaustion, as the R5 procedure counts it [@ainsworth2006],",
            "is the equivalent creep rate over the creep ductility $epsilon_f$, summed over time:",
        ),
        tb.equation(
            "omega_i (T) = integral_0^T dot(macron(epsilon))_i / epsilon_(f,i) dif t, quad quad "
            "dot(macron(epsilon)) = sqrt(2 / 3) thin norm(dot(c)).",
            label="eq:omega",
        ),
        text(
            "A crack is taken to start where $omega = 1$. The ductility may depend on stress,",
            "rate, temperature and place. We only use a value $epsilon_(f,i)^min$ that it does not",
            "fall below.",
        ),
        "### Quantities over a region",
        text(
            "The bounds are for a displacement or for a mean over a region: a mean strain $P(u) =",
            "sum_i phi_i w_i thin n : Y_i u$ in a direction $n$ or a mean damage $sum_i phi_i w_i",
            "omega_i$, with weights $w_i >= 0$ and $sum_i phi_i w_i = 1$. The strain *at* a point",
            "is not a good question in a solid. A finer mesh concentrates the unit load that",
            "belongs to it without end, and its bound grows with it.",
        ),
    ]
