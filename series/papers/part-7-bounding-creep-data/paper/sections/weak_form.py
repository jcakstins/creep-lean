"""Section 5: the derivation for a continuous body, the weak form of creep damage, and materials
that yield and harden."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, closing, proof, text

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Derivation from the weak form of equilibrium {#sec:weak}",
        text(
            "The results of @sec:one are formulated for a finite element model. In this section",
            "they are derived from the governing equations of a continuous body, without a",
            "discretisation. Equilibrium is written in its *weak form*, creep damage is written",
            "in the same form, and the bound follows in five steps. @tbl:chain lists the steps",
            "with the Lean statements that prove them. In the table $epsilon(u)$ is the strain",
            "that follows from the displacement $u$, and $z$ is the difference between the",
            "displacements of the trial solution and of the material. The derivation is then",
            "extended to materials that yield.",
        ),
        tables.chain(),
        "### Strong form",
        text(
            "The body occupies the region $Omega$ (@fig:weak a). It is fixed on the part",
            "$Gamma_u$ of its surface and carries the traction $macron(t)$ on the remainder,",
            "$Gamma_t$, and the body force $f$ per unit volume. The outward normal is $n$. At",
            "every point and time",
        ),
        tb.equation(
            'op("div") sigma + f = 0 quad "in" Omega, quad quad sigma n = macron(t) quad '
            '"on" Gamma_t, quad quad u = 0 quad "on" Gamma_u,',
            label="eq:strong",
        ),
        tb.equation(
            "epsilon(u) = 1/2 (nabla u + (nabla u)^T) = S sigma + c + m,",
            label="eq:strong-fit",
        ),
        tb.equation(
            "(sigma, dot(c)) in M(t), quad quad dot(omega) = sqrt(2 / 3) thin norm(dot(c)) / "
            "epsilon_f, quad quad c(0) = 0, quad omega(0) = 0.",
            label="eq:strong-creep",
        ),
        text(
            "These are equilibrium, compatibility and the band as in @sec:model, now for fields,",
            "and the damage rate of @eq:omega. The compliance $S$ and the ductility $epsilon_f$",
            "may vary from point to point and may be discontinuous, as at the boundary of a",
            "carburised layer.",
        ),
        tb.figure(
            schematic.weak(),
            caption=(
                "Test functions of the two weak forms. (a) Equilibrium: test displacements $v$ "
                "that are zero on the support $Gamma_u$ (dashed outline). (b) Damage $omega (x, "
                "t)$ at the position $x$ and the time $t$: weights $w >= 0$, shown for a weight "
                "that decreases to zero around a corner."
            ),
            label="fig:weak",
        ),
        "### Weak form of equilibrium",
        text(
            "Let $v$ be any displacement that is zero on $Gamma_u$, referred to as a *test",
            "displacement*. According to the weak form of equilibrium, the work of the stresses on",
            "the strain of $v$ equals the work of the loads on $v$:",
        ),
        tb.equation(
            "integral_Omega sigma : epsilon(v) dif V = integral_Omega f dot v dif V + "
            "integral_(Gamma_t) macron(t) dot v dif A = Q(t)(v) quad "
            '"for every" v.',
            label="eq:weak",
        ),
        n.statement(
            "weak-form",
            """Let the stress in a block, in any number of dimensions, be symmetric, continuous up
            to the faces and differentiable inside, and let it be in equilibrium with the force $f$
            at each point. Let $v$ be continuous up to the faces and differentiable inside, and let
            the work of $sigma$ on $epsilon(v)$ and of $f$ on $v$ have integrals over the block.
            Then the work of the stress on $epsilon(v)$ is the work of $f$ and of the tractions on
            the faces.""",
            """The same holds for two such blocks that share a face, a layer and the material below
            it, if $v$ is continuous and both stresses give the same traction for one normal of the
            shared face. The other stress components may be discontinuous there. The shared face
            does no work.""",
        ),
        proof(
            "The equilibrium equation is multiplied by $v$ and integrated over the block. Because",
            '$sigma$ is symmetric, the product rule gives $(op("div") sigma) dot v = op("div")',
            "(sigma v) - sigma : epsilon(v)$. The divergence theorem converts the first term into",
            "the integral of $(sigma n) dot v$ over the faces. This is the statement for one",
            "block, which is written in components in Appendix B. For two blocks the two equations",
            "are added. On the shared face the normals $n$ are opposite, so the tractions on its",
            "two sides are opposite, and their work cancels. The stress components parallel to the",
            "face do not enter.",
        ),
        text(
            "The result is known, and the divergence theorem gives the same for other shapes. It",
            "is stated here because all subsequent results use @eq:weak only. The weak form",
            "requires less regularity than @eq:strong, since the stress need not be",
            "differentiable. This is relevant at the boundary of a layer, where the stress",
            "parallel to the wall is discontinuous and @eq:weak remains valid.",
        ),
        "### Weak form of creep damage {#sec:weak-damage}",
        text(
            "Creep damage can be treated in the same way. The damage rate is multiplied by a",
            "weight $w >= 0$, which takes the place of $v$, and integrated over the body and over",
            "time:",
        ),
        tb.equation(
            "D_w (T) = integral_Omega w thin omega(T) dif V = integral_0^T integral_Omega w "
            "sqrt(2 / 3) thin norm(dot(c)) / epsilon_f dif V dif t.",
            label="eq:weak-damage",
        ),
        text(
            "This is the *weak form of creep damage*. If the integral of $w$ is one, $D_w$ is the",
            "mean damage of the region selected by $w$. The values for all weights determine the",
            f"damage at almost every point ({n.name('weak-damage')}), so that the weak form is",
            "equivalent to the field in this sense. In contrast to a regional mean, the damage",
            "*at* the tip of a sharp notch need not have a finite value, and can increase with",
            "each mesh refinement.",
        ),
        "### Derivation of the bound {#sec:chain}",
        text(
            "The trial solution is any set of fields $hat(sigma), hat(c), hat(u)$ that satisfies",
            "@eq:weak and @eq:strong-fit. It need not lie in the band. For a damage measure with",
            "the rate $g(sigma, dot(c))$ at each point it carries the load $Q$ of the body, and",
            "its gap is",
        ),
        tb.equation(
            "Phi = max_((a, b) in M(t)) thick (hat(sigma) - a) : (b - dot(hat(c))) + k thin g(a, "
            "b),",
            label="eq:weak-gap",
        ),
        text(
            "where $k > 0$ is a number that may be chosen freely. This is @eq:harm-gap, and all",
            "its terms are known.",
        ),
        n.statement(
            "body",
            f"""Let the fields of stress and creep strain in a body have a finite energy, let the
            creep rate be the derivative of the creep strain in the mean square, and let the
            compliance be symmetric and lie between two positive numbers. Then {n.name("one-run")}
            and {n.name("damage")} hold for the body, with integrals over $Omega$ in place of the
            sums over the integration points, for every $P$ whose unit load has a stress $sigma_P$
            of finite energy. The displacement of a single point of a solid is not such a $P$; its
            mean over a small region is.""",
        ),
        proof(
            "The damage measure is considered first. *Step 1, difference of the solutions.* Let",
            "$x = hat(sigma) - sigma$, $e = hat(c) - c$ and $z = hat(u) - u$. Both histories carry",
            "the same load, so their difference carries none:",
            end=False,
        ),
        tb.equation(
            'integral_Omega x : epsilon(v) dif V = 0 quad "for every" v, quad quad S x + e = '
            "epsilon(z).",
            label="eq:weak-difference",
        ),
        text(
            "*Step 2, energy.* Let $cal(W)(x) = 1\\/2 integral_Omega x : S x dif V$, which is",
            "never negative. Hooke's law is symmetric, so its rate is the integral of $x : S",
            "dot(x)$. Substituting $S dot(x) = epsilon(dot(z)) - dot(e)$ and using",
            "@eq:weak-difference with $v = dot(z)$ gives",
        ),
        tb.equation(
            "dot(cal(W)) = integral_Omega x : epsilon(dot(z)) dif V - integral_Omega x : dot(e) "
            "dif V = integral_Omega (hat(sigma) - sigma) : (dot(c) - dot(hat(c))) dif V.",
            label="eq:weak-energy",
        ),
        text(
            "The unknown displacements of the actual material are eliminated by the weak form, and",
            "only a product at each point remains.",
        ),
        text(
            "*Step 3, gap.* The actual pair $(sigma, dot(c))$ is in the band. So at each point and",
            "time the sum of the product and $k$ times the rate of the damage measure is at most",
            "$Phi$.",
        ),
        text(
            "*Step 4, rate.* Steps 2 and 3 give $dot(cal(W)) <= integral_Omega Phi dif V - k",
            "integral_Omega g(sigma, dot(c)) dif V$. The increase of the damage measure is",
            "therefore limited by the energy and the gap.",
        ),
        text(
            "*Step 5, integration over time.* Initially $x$ is the residual stress $hat(rho)$ that",
            "results from the creep strain $hat(c)(0)$ of the trial solution. At the end the",
            "energy is not negative. So $0 <= cal(W)(hat(rho)) + integral_0^T integral_Omega Phi",
            "dif V dif t - k integral_0^T integral_Omega g dif V dif t$, which is the statement",
            "for the damage measure.",
        ),
        closing(
            "For a displacement $P$ the trial solution carries the load $Q + k P$ and $g = 0$.",
            "Then the first integral in @eq:weak-difference is $k P(v)$, and the four steps of the",
            f"proof of {n.name('one-run')} hold with integrals in place of sums. The Lean proof is",
            "shorter. The stress field of the whole body is one vector in the space of fields with",
            "a finite energy, whose scalar product is the integral of $sigma : epsilon$. In that",
            "space a body is a structure with a single integration point, to which",
            f"{n.name('one-run')} and {n.name('damage')} apply.",
        ),
        n.statement(
            "weak-damage",
            f"""Under the conditions of {n.name("body")} let the trial solution carry the load of
            the body, and let $w >= 0$ be a weight and $k > 0$. Let the ductility be nowhere below
            $epsilon_f^min > 0$, and let $Phi$ be the gap @eq:weak-gap with the damage measure $g
            (a, b) = w sqrt(2\\/3) thin norm(b) \\/ epsilon_f^min$. Then for every material in the
            band""",
            """$display(integral_Omega w thin omega(T) dif V <= 1/k (integral_0^T integral_Omega Phi
            dif V dif t + cal(W)(hat(rho))).)$""",
            """If two fields of damage have the same weak form for the weight of every region, one
            inside it and zero outside, they are the same at almost every point.""",
        ),
        proof(
            "As $w >= 0$ and the ductility is at least $epsilon_f^min$, the weighted damage rate",
            f"$w dot(omega)$ is at most the damage measure $g (sigma, dot(c))$. {n.name('body')}",
            "bounds the integral of $g$ over the body and over time. The order of the two",
            "integrations may be exchanged (Fubini), which gives the left side. For the last",
            "part the region is considered in which one field is greater than the other. The",
            "integral of their difference over it is zero, so its volume is zero.",
        ),
        "### Finite element discretisation",
        text(
            "In a finite element model the displacements are restricted to those represented by",
            "the shape functions $N_a$ and the displacements $u_a$ of the nodes, $u = sum_a N_a",
            "u_a$, for the solution and for the test function",
            "alike, and the integrals are evaluated at the integration points with the weights",
            "$phi_i$. @eq:weak becomes @eq:balance and @eq:weak-damage becomes $sum_i phi_i w_i",
            "omega_i$. No step of the derivation changes, as stated in",
            f"{n.name('any-element')}.",
        ),
        text(
            "The bound can therefore be interpreted in two ways. For a trial solution by finite",
            "elements it is a bound for the model with the given mesh. For a trial solution that",
            "satisfies @eq:weak for *every* $v$ it is a bound for the body. The numerical results",
            "in this paper are of the first kind. The discretisation error is estimated by mesh",
            "refinement (@sec:mesh) and is not part of the proof.",
        ),
        "### Yielding and hardening materials {#sec:yield}",
        text(
            "At a corner the stress can exceed the yield stress at the first loading, and a",
            "thermal stress may do so at every start-up. The strain then has an additional part,",
            "the plastic strain $p$, and @eq:strong-fit reads $epsilon(u) = S sigma + c + p + m$.",
            "The material is assumed to yield according to the von Mises criterion and to harden",
            "kinematically according to Prager's rule: the yield surface keeps its size and moves",
            "with the plastic strain. With the *effective stress* $eta = sigma - H p$ and the",
            "hardening modulus $H >= 0$,",
        ),
        tb.equation(
            'norm(op("dev") eta) <= R, quad quad dot(p) "along" op("dev") eta, quad quad '
            'dot(p) = 0 quad "where" norm(op("dev") eta) < R,',
            label="eq:plastic",
        ),
        text(
            "where $R$ is $sqrt(2 \\/ 3)$ times the yield stress in tension. At a point with a",
            "single stress it is the yield stress itself. With full tensors the yield stress in",
            "tension increases by $3 H \\/ 2$ per unit of plastic strain, and in a model with a",
            "single stress at each point by $H$. The case $H = 0$ is a material without hardening.",
            "Hardening stores the energy $1\\/2 thin H thin p : p$ per unit volume. This energy of",
            "the difference is added to the energy of step 2. The rate of the sum is",
        ),
        tb.equation(
            "integral_Omega (hat(sigma) - sigma) : (dot(c) - dot(hat(c))) dif V + "
            "integral_Omega (hat(eta) - eta) : dot(p) dif V + "
            "integral_Omega (eta - hat(eta)) : dot(hat(p)) dif V.",
            label="eq:plastic-energy",
        ),
        text(
            "The first integral is that of @eq:weak-energy. The *second* involves the plastic flow",
            "of the actual material. It is never positive if $hat(eta)$ is inside the yield",
            "surface. This is Hill's principle of maximum plastic work [@hill1948]: the stress",
            "that causes the flow does at least as much work on it as any other stress inside the",
            "surface. The plastic flow of the actual material therefore only reduces the energy,",
            "and need not be known. The *third* involves the plastic flow of the trial solution.",
            "The work of the actual material on this flow is at most $R thin norm(dot(hat(p)))$,",
            "so the third integral is at most that of",
        ),
        tb.equation(
            "zeta = R_max thin norm(dot(hat(p))) - hat(eta) : dot(hat(p)) >= 0.",
            label="eq:plastic-cost",
        ),
        n.statement(
            "yield",
            f"Under the conditions of {n.name('body')} let the material creep "
            """in the band and yield by @eq:plastic, with a modulus $H >= 0$ that is known, does not
            change with time and is bounded in a body, and a value $R$ that lies between $R_min$ and
            $R_max$ and may change with time. Let the trial solution have any plastic strain
            $hat(p)$ that changes without a change of volume and keeps $norm(op("dev") hat(eta)) <=
            R_min$. Loads and thermal strains may change in any way that leaves the plastic strains
            of the material and of the trial solution continuous in time, with a rate from the
            right. So a change that causes plastic flow is applied over a finite time, however
            short. The material and the trial solution may start with any strains and any residual
            stress. With the damage measure, the weight $w$, the ductility and the number $k$ of"""
            f" {n.name('weak-damage')}",
            """$display(integral_Omega w thin omega(T) dif V <= 1/k (integral_0^T integral_Omega
            (Phi + zeta) dif V dif t + cal(U)_0),)$""",
            """where $cal(U)_0 = cal(W)(hat(rho)) + 1\\/2 integral_Omega H norm(hat(p)(0) - p(0))^2
            dif V$ is the energy of the difference between the two initial states, and $hat(rho)$ is
            the residual stress that results from the difference $Delta_0 = (hat(c) + hat(p) - c -
            p)(0)$ of the inelastic strains. For a displacement the trial solution carries $Q + k
            P$, the gap is without the damage term, and""",
            """$display(P(u) <= P(hat(u)) - k f + 1/k (integral_0^T integral_Omega (Phi + zeta) dif
            V dif t + cal(U)_0) - integral_Omega sigma_P : Delta_0 dif V.)$""",
            """Both hold in every finite element model, with sums in place of the integrals over
            $Omega$.""",
        ),
        proof(
            f"The proof of {n.name('body')} applies with @eq:plastic-energy in place of",
            "@eq:weak-energy. The second integral there is not positive: where the material flows,",
            '$dot(p) = lambda op("dev") eta$ with $lambda >= 0$ and $norm(op("dev") eta) = R$, so',
            "$hat(eta) : dot(p) <= lambda R_min R <= eta : dot(p)$. The third is at most the",
            "integral of $zeta$, because $eta : dot(hat(p)) <= R thin norm(dot(hat(p)))$. The",
            "initial energy is now $cal(U)_0$. The Lean proof is again shorter. The pair $(sigma,",
            "-sqrt(H) p)$ is the stress of a structure whose points have more components than six.",
            f"{n.name('damage')} and {n.name('one-run')} apply to it without modification, because",
            "they do not depend on the number of components of a stress. The first step is proved",
            "for every hardening whose energy is a square of an inner variable.",
        ),
        text(
            "*Contribution of the plastic flow of the trial solution.* A trial solution that flows",
            "as a material with the yield value $R'$ does has $zeta = (R_max - R')",
            "norm(dot(hat(p)))$. This is zero if the yield stress is known. Yielding alone",
            "therefore does not increase the bound, whereas *scatter* in the yield stress",
            "increases it in proportion to the width of the scatter and to the plastic strain. For",
            "a material without hardening the stress never exceeds the yield stress, so the",
            "maximum in @eq:weak-gap is taken over these stresses only.",
        ),
        text(
            "*Construction of the trial solution.* The plastic strain is that of the reference",
            "solution, for the middle of the band. The adjoint solution of @sec:recipe is added,",
            "and the plastic flow in each time step is the smallest that the yield stress",
            "permits. The creep strain is then varied by numerical optimisation, in which the",
            "yield condition is represented by a penalty term, and after each round the plastic",
            "strain is corrected. Every bound in this paper for a material that yields is that of",
            f"{n.name('yield')} for the corrected trial solution, irrespective of the preceding",
            "optimisation.",
        ),
        text(
            "Leckie and Ponter bounded bodies that creep and yield for a single known law",
            "[@leckieponter1970; @ponter1972]. Halphen and Nguyen showed that two histories of one",
            "such material approach each other in energy [@halphen1975]. In the present work the",
            "creep law is arbitrary within the band and the yield stress within its limits.",
        ),
    ]
