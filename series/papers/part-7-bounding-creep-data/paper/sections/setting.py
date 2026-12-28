"""Section 2: the body, its finite element model and the band."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Formulation {#sec:setting}",
        text(
            "@tbl:symbols lists the symbols. Those used within a single result or proof are",
            "defined there.",
        ),
        tables.symbols(n),
        "### Stress, strain and work",
        text(
            "The stress $sigma$ at a point is a symmetric tensor. It has nine components $sigma_(a",
            "b)$, six of which are independent, and determines the traction on any plane through",
            "the point (@fig:body c). Strain is a tensor of the same kind. The only product of two",
            "tensors required here is the *work* of a stress on a strain:",
        ),
        tb.equation(
            "sigma : epsilon = sum_(a, b) sigma_(a b) epsilon_(a b), quad quad "
            "norm(sigma)^2 = sigma : sigma",
            label="eq:work",
        ),
        text(
            "With this product, tensors are vectors with nine components, and $sigma : epsilon$ is",
            "their scalar product. The theorems use no other tensor algebra, and they therefore",
            "apply equally to a bar with one stress component and to a solid with six.",
        ),
        tb.figure(
            schematic.body(),
            caption=(
                "Structural model. (a) Supported body under a load $Q$ that may vary with time, "
                "discretised into elements. (b) Element with ten nodes, whose displacements are "
                "the unknowns, and integration points, at which stress and creep strain are "
                "evaluated. (c) Stress components at one point. The components on the hidden faces "
                "are omitted."
            ),
            label="fig:body",
        ),
        "### Finite element model {#sec:model}",
        text(
            "A finite element model has displacements $u$ and integration points $i = 1, 2, dots$",
            "with the weights $phi_i > 0$, which are fractions of the volume. The matrix $Y_i$",
            "gives the strain $Y_i u$ at point $i$. At every time $t$",
        ),
        tb.equation(
            'sum_i phi_i thin sigma_i : Y_i v = Q(t) (v) quad "for every displacement" v',
            label="eq:balance",
        ),
        tb.equation("S_i sigma_i + c_i + m_i (t) = Y_i u", label="eq:fit"),
        tb.equation("(sigma_i, dot(c)_i) in M_i (t), quad quad c_i (0) = 0", label="eq:band"),
        text(
            "@eq:balance is the principle of virtual work, which expresses equilibrium of the",
            "stresses with the load. The work of the load on the displacement $v$ is $Q(t)(v)$. In",
            "@eq:fit the strain is the sum of the elastic strain $S_i sigma_i$, the creep strain",
            "$c_i$ and a prescribed strain $m_i$, such as thermal strain. The compliance $S_i$ is",
            "that of Hooke's law, with a modulus $E$ and a Poisson's ratio $nu$ that may vary from",
            "point to point and are constant in time.",
        ),
        text(
            "@eq:band replaces the creep law of a conventional model. It prescribes a *band* $M_i",
            "(t)$, defined as the set of all pairs of stress and creep rate that are admissible",
            "according to the data. For a single stress and two curves $g <= h$ it is",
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
            'Here $op("dev") x = x - (tr x) I \\/ 3$ is the deviator, the part of the stress that',
            "causes distortion, with the trace $tr x$ and the unit tensor $I$.",
            "The material creeps in the direction of the deviator without a change of volume, and",
            "only the magnitude of the rate is uncertain. Here $0 <= g <= h$ and $h(0) = 0$, so",
            "that there is no creep if the deviator is zero. A *material in the band* is any",
            "history that satisfies @eq:balance, @eq:fit and @eq:band. The material may harden or",
            "soften, its creep rate may depend on its history, and it may differ from point to",
            "point and from one time to another. The scatter need not be a factor on a single",
            "curve.",
        ),
        text(
            "The creep strains are continuous in time. The creep rate is their derivative from the",
            "right and may therefore be discontinuous, as is the case at a sudden change of load.",
            "Where a theorem integrates a gap or a rate over time or over a body, the integral is",
            "assumed to exist.",
        ),
        n.statement(
            "mesh",
            """Hooke's law with $E > 0$ and $-1 < nu < 1\\/2$ (in $d$ dimensions
            $(d - 1) nu < 1$) is symmetric, and the energy of every non-zero stress is positive. Let
            the model be fully restrained, that is, the only displacement that causes no strain at
            any point is zero. Then @eq:balance and @eq:fit have a solution for every load, every
            creep strain and every prescribed strain. If each point carries a single stress, the
            stresses are""",
            """$display(sigma_i = sigma_i^"el" (t) + E_i (sum_j R_(i j) c_j - c_i),)$""",
            """where $sigma_i^"el"$ is the stress without creep. The *redistribution matrix* $R$ is
            a projection, $R R = R$. It is symmetric in the elastic energy, $phi_i E_i R_(i j) =
            phi_j E_j R_(j i)$, and depends on the elastic stiffness alone.""",
        ),
        proof(
            "Hooke's law is $S sigma = ((1 + nu) sigma - nu thin (tr sigma) I) \\/ E$, so $sigma",
            ": S sigma = ((1 + nu) norm(sigma)^2 - nu (tr sigma)^2) \\/ E$. As $0 <= (tr",
            "sigma)^2 <= d norm(sigma)^2$, this is at least the smaller of $1 + nu$ and $1 - (d",
            "- 1) nu$, times $norm(sigma)^2 \\/ E$. For the second part, @eq:fit is solved for",
            "$sigma_i$ and substituted into @eq:balance. This gives $K u = q$, with a vector $q$",
            "from the load, the creep strains and the prescribed strains, and the stiffness",
            "matrix $K = sum_i phi_i Y_i^T S_i^(-1) Y_i$. If $K u = 0$, the energy of the",
            "strains $Y_i u$ is zero, so all of them are zero, and $u = 0$. Hence $K$ is",
            "invertible, and $u$ exists. With a single stress at each point the creep strains",
            "add $K^(-1) sum_j phi_j E_j Y_j^T c_j$ to $u$, so $R_(i j) = phi_j E_j thin Y_i",
            "K^(-1) Y_j^T$. This is symmetric as stated, and it is a projection because $sum_k",
            "phi_k E_k Y_k^T Y_k = K$.",
        ),
        text(
            "$R_(i j) c_j$ is the total strain at point $i$ that results from the creep strain",
            "$c_j$ at point $j$. If $R_(i j) > 0$, creep at $j$ transfers stress to $i$. If $R_(i",
            "j) < 0$, it unloads $i$. The results of @sec:two depend on this sign.",
        ),
        n.statement(
            "history",
            """Let the model be fully restrained, and let the load and the prescribed strains be
            continuous in time. Let the creep rate at each point be a function $f_i (sigma, t)$ of
            stress and time that is continuous, and Lipschitz in the stress, with one constant for
            each bounded set of stresses and times. Let the creep law be *monotone*:""",
            """$display((f_i (x, t) - f_i (y, t)) : (x - y) >= 0 quad
            "for all stresses" x "and" y.)$""",
            """Then there is exactly one history with this creep law, that is, one set of stresses
            and creep strains that satisfy @eq:balance and @eq:fit and start from zero creep strain.
            Norton creep of a von Mises material, $f_i (sigma, t) = A_i (t) norm(op("dev")
            sigma)^(n_i - 1) op("dev") sigma$, is such a law if $A_i >= 0$ is continuous and $n_i >=
            1$.""",
        ),
        text(
            "The proof is given in Appendix B. The existence of a history is assumed, and not",
            "proved, for a discontinuous load or prescribed strain, for a creep rate that is",
            "discontinuous or depends on the accumulated creep strain, and for a material that",
            "yields. The bounds derived below apply to every history, whether or not it is unique.",
        ),
        "### Creep damage {#sec:damage-setting}",
        text(
            "Creep damage by ductility exhaustion, as defined in the R5 procedure",
            "[@ainsworth2006], is the time integral of the equivalent creep rate divided by the",
            "creep ductility $epsilon_f$:",
        ),
        tb.equation(
            "omega_i (T) = integral_0^T dot(macron(epsilon))_i / epsilon_(f,i) dif t, quad quad "
            "dot(macron(epsilon)) = sqrt(2 / 3) thin norm(dot(c)).",
            label="eq:omega",
        ),
        text(
            "Crack initiation is assumed at $omega = 1$. The ductility may depend on stress,",
            "strain rate, temperature and position. Only a lower limit $epsilon_(f,i)^min$ of",
            "its value is used. In this formula $dot(c)$ is the complete tensor, including the",
            "components that are not represented in an element, such as the through-thickness",
            "strain in plane stress. At a point that carries a single stress, the equivalent",
            "stress and strain are used, so that $dot(macron(epsilon)) = abs(dot(c))$ without",
            "the factor. In a shaft or a tube the single stress and strain components are first",
            "scaled to the equivalent ones, which leaves their work unchanged.",
        ),
        "### Regional mean values",
        text(
            "The bounds apply to a displacement or to a mean over a region: a mean strain $P(u) =",
            "sum_i phi_i w_i thin n : Y_i u$ in a direction $n$ or a mean damage $sum_i phi_i w_i",
            "omega_i$, with weights $w_i >= 0$. The weights of a mean satisfy $sum_i phi_i w_i =",
            "1$, which the theorems do not require. In a solid the strain *at* a point is not a",
            "suitable quantity, nor is the displacement of a single point. The corresponding unit",
            "load is increasingly concentrated as the mesh is refined, and the bound can grow with",
            "each refinement.",
        ),
    ]
