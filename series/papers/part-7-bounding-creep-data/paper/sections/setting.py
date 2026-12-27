"""Section 2: the body, its finite element model and the band."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text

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
            "to point and do not change with time.",
        ),
        text(
            "@eq:band is where this paper departs from the usual model. Instead of a creep law it",
            "has a *band* $M_i (t)$: the set of all pairs of a stress and a creep rate that the",
            "data allow together. For one stress and two curves $g <= h$ it is",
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
            "only the size of the rate is uncertain. Here $0 <= g <= h$ and $h(0) = 0$: without a",
            "deviator there is no creep. A *material in the band* is any history that",
            "obeys @eq:balance, @eq:fit and @eq:band. It may harden or soften, depend on its",
            "past, and be another one at every point and instant. The scatter need not be a",
            "factor on one curve.",
        ),
        text(
            "The creep strains are continuous in time. The creep rate is their derivative from the",
            "right, so it may jump, as it does when a load is changed at once. Where a theorem",
            "adds up a gap or a rate over time, or over a body, it is assumed to have an integral.",
        ),
        n.statement(
            "mesh",
            """Hooke's law with $E > 0$ and $-1 < nu < 1\\/2$ (in $d$ dimensions
            $(d - 1) nu < 1$) is symmetric, and every stress but zero stores positive energy. Let
            the supports hold the mesh: the only displacement that strains no point is zero. Then
            @eq:balance and @eq:fit have a solution for every load, every creep strain and every
            given strain. If every point carries one stress, the stresses are""",
            """$display(sigma_i = sigma_i^"el" (t) + E_i (sum_j R_(i j) c_j - c_i),)$""",
            """where $sigma_i^"el"$ is the stress without creep. The *redistribution matrix* $R$ is
            a projection, $R R = R$. It is symmetric in the elastic energy, $phi_i E_i R_(i j) =
            phi_j E_j R_(j i)$, and depends on the elastic stiffness alone.""",
        ),
        proof(
            "Hooke's law is $S sigma = ((1 + nu) sigma - nu thin (tr sigma) I) \\/ E$, so $sigma :",
            "S sigma = ((1 + nu) norm(sigma)^2 - nu (tr sigma)^2) \\/ E$. As $0 <= (tr sigma)^2 <=",
            "d norm(sigma)^2$, this is at least the smaller of $1 + nu$ and $1 - (d - 1) nu$,",
            "times $norm(sigma)^2 \\/ E$. For the second part solve @eq:fit for $sigma_i$ and put",
            "it into @eq:balance. This gives $K u = q$, with a vector $q$ from the load, the creep",
            "strains and the given strains, and the stiffness matrix $K = sum_i phi_i Y_i^T",
            "S_i^(-1) Y_i$. If $K u = 0$, the energy of the strains $Y_i u$ is zero, so all of",
            "them are zero, and $u = 0$. So $K$ can be inverted, and $u$ exists. With one stress",
            "at each point the creep strains add $K^(-1) sum_j phi_j E_j Y_j^T c_j$ to $u$, so",
            "$R_(i j) = phi_j E_j thin Y_i K^(-1) Y_j^T$. This is symmetric as stated, and it is a",
            "projection because $sum_k phi_k E_k Y_k^T Y_k = K$.",
        ),
        text(
            "$R_(i j) c_j$ is the strain at point $i$ that the structure takes up when point $j$",
            "creeps by $c_j$. If $R_(i j) > 0$, creep at $j$ hands stress over to $i$. If $R_(i j)",
            "< 0$, it unloads $i$. This sign decides everything in @sec:two.",
        ),
        n.statement(
            "history",
            """Let the supports hold the mesh, and let the load and the given strains be continuous
            in time. Let the creep rate at each point be a function $f_i (sigma, t)$ of stress and
            time that is continuous, and Lipschitz in the stress, with one constant for each bounded
            set of stresses and times. Let more stress never mean less creep:""",
            """$display((f_i (x, t) - f_i (y, t)) : (x - y) >= 0 quad
            "for all stresses" x "and" y.)$""",
            """Then there is one history with this creep law, and only one: the stresses and creep
            strains that obey @eq:balance and @eq:fit and start from no creep strain. Norton creep
            of a von Mises material, $f_i (sigma, t) = A_i (t) norm(op("dev") sigma)^(n_i - 1)
            op("dev") sigma$, is such a law if $A_i >= 0$ is continuous and $n_i >= 1$.""",
        ),
        text(
            "The proof is in Appendix B. We take for granted that a history also exists for",
            "a load that jumps, for a creep rate that jumps or depends on the creep strain so far,",
            "and for metal that yields under a load that does not jump. The bounds of this paper",
            "are for every history, whether it is the only one or not.",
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
            "fall below. In this formula $dot(c)$ is the whole tensor, with the components that an",
            "element leaves out, such as the strain through the thickness in plane stress. At a",
            "point with one stress we count the equivalent stress and strain. Then",
            "$dot(macron(epsilon)) = abs(dot(c))$ without the factor. In a shaft or a tube the one",
            "stress and the one strain are first scaled to the equivalent ones, which leaves their",
            "work unchanged.",
        ),
        "### Quantities over a region",
        text(
            "The bounds are for a displacement or for a mean over a region: a mean strain $P(u) =",
            "sum_i phi_i w_i thin n : Y_i u$ in a direction $n$ or a mean damage $sum_i phi_i w_i",
            "omega_i$, with weights $w_i >= 0$. The weights of a mean add up to one, $sum_i phi_i",
            "w_i = 1$; the theorems do not need this. The strain *at* a point is not a good",
            "question in a solid, nor is the displacement of a single point. A finer mesh",
            "concentrates the unit load that belongs to it, and its bound can grow with every",
            "finer mesh.",
        ),
    ]
