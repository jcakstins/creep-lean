"""Section 5: the derivation for a body, the weak form of damage, and metal that yields and
hardens."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, closing, proof, text

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## From equilibrium to the bound on damage {#sec:weak}",
        text(
            "@sec:one starts from a finite element model. This section starts from the equations",
            "of a body without a mesh. It takes equilibrium to its *weak form*, puts creep damage",
            "into the same form, and derives the bound in five steps. @tbl:chain lists the steps",
            "with the Lean statements that prove them. At the end the metal may also yield.",
        ),
        tables.chain(),
        "### The strong form",
        text(
            "The body fills the region $Omega$ (@fig:weak a). It is held on the part $Gamma_u$ of",
            "its surface and carries the traction $macron(t)$ on the rest, $Gamma_t$, and the",
            "force $f$ in each unit of volume. The outward normal is $n$. At every point and",
            "instant",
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
            "These are balance, fit and the band as in @sec:model, now with fields, and the rate",
            "of damage of @eq:omega. The compliance $S$ and the ductility $epsilon_f$ may differ",
            "from point to point and may jump, as they do where a carburised layer ends.",
        ),
        tb.figure(
            schematic.weak(),
            caption=(
                "The two weak forms. (a) Equilibrium is tested with displacements $v$ that are "
                "zero on the support $Gamma_u$ (dashed outline). (b) Damage is tested with "
                "weights $w >= 0$, here one that falls to zero around a corner."
            ),
            label="fig:weak",
        ),
        "### The weak form of equilibrium",
        text(
            "Take any displacement $v$ that is zero on $Gamma_u$, a *test displacement*. The weak",
            "form of equilibrium says that the stresses do as much work on the strain of $v$ as",
            "the loads do on $v$:",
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
            to the faces and differentiable inside, and let it balance the force $f$ at each
            point. Let $v$ be continuous up to the faces and differentiable inside, and let the
            work of $sigma$ on $epsilon(v)$ and of $f$ on $v$ have integrals over the block. Then
            the work of the stress on $epsilon(v)$ is the work of $f$ and of the tractions on the
            faces.""",
            """The same holds for two such blocks that share a face, a layer and the metal below it,
            if $v$ is continuous and both stresses give the same traction for one normal of the
            shared face. The other stresses may jump there. The shared face does no work.""",
        ),
        proof(
            "Multiply the balance of forces by $v$ and integrate over the block. Because $sigma$",
            'is symmetric, the product rule gives $(op("div") sigma) dot v = op("div") (sigma v) -',
            "sigma : epsilon(v)$. The divergence theorem turns the first term into the integral of",
            "$(sigma n) dot v$ over the faces. This is the statement for one block, and Appendix B",
            "writes it in components. For two blocks add the two equations. On the shared face the",
            "normals $n$ are opposite, so the tractions on its two sides are opposite, and their",
            "work cancels. The stress along the face does not enter.",
        ),
        text(
            "The result is known, and the divergence theorem gives the same for other shapes. It",
            "is stated here because everything after it uses @eq:weak only. The weak form asks",
            "less than @eq:strong: the stress needs no derivative. This matters at the end of a",
            "layer. There the stress along the wall jumps, and @eq:weak still holds.",
        ),
        "### The weak form of damage {#sec:weak-damage}",
        text(
            "Damage can be tested in the same way. Take a weight $w >= 0$ on the body in place of",
            "$v$, multiply the rate of damage by it, and integrate over the body and the time:",
        ),
        tb.equation(
            "D_w (T) = integral_Omega w thin omega(T) dif V = integral_0^T integral_Omega w "
            "sqrt(2 / 3) thin norm(dot(c)) / epsilon_f dif V dif t.",
            label="eq:weak-damage",
        ),
        text(
            "This is the *weak form of creep damage*. If the integral of $w$ is one, $D_w$ is the",
            "mean damage of the region that $w$ picks. All weights together say what the damage is",
            f"at almost every point ({n.name('weak-damage')}), so nothing is lost. One weight asks",
            "one question that has a finite answer. The damage *at* the tip of a sharp notch need",
            "not have one: it can grow with every finer mesh.",
        ),
        "### From the weak forms to the bound {#sec:chain}",
        text(
            "The trial is any set of fields $hat(sigma), hat(c), hat(u)$ that satisfies @eq:weak",
            "and @eq:strong-fit. It need not obey the band. For a harm that grows at the rate",
            "$g(sigma, dot(c))$ at each point it carries the load $Q$ of the body, and its gap is",
        ),
        tb.equation(
            "Phi = max_((a, b) in M(t)) thick (hat(sigma) - a) : (b - dot(hat(c))) + k thin g(a, "
            "b),",
            label="eq:weak-gap",
        ),
        text(
            "where $k > 0$ is a number of our choice. This is @eq:harm-gap, and it contains",
            "nothing that is unknown.",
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
            "First the harm. *Step 1, the difference.* Let $x = hat(sigma) - sigma$, $e = hat(c) -",
            "c$ and $z = hat(u) - u$. Both histories carry the same load, so subtraction leaves",
            "none:",
            end=False,
        ),
        tb.equation(
            'integral_Omega x : epsilon(v) dif V = 0 quad "for every" v, quad quad S x + e = '
            "epsilon(z).",
            label="eq:weak-difference",
        ),
        text(
            "*Step 2, the energy.* Let $cal(W)(x) = 1\\/2 integral_Omega x : S x dif V$, which is",
            "never negative. Hooke's law is symmetric, so its rate is the integral of $x : S",
            "dot(x)$. Insert $S dot(x) = epsilon(dot(z)) - dot(e)$ and use @eq:weak-difference",
            "with $v = dot(z)$:",
        ),
        tb.equation(
            "dot(cal(W)) = integral_Omega x : epsilon(dot(z)) dif V - integral_Omega x : dot(e) "
            "dif V = integral_Omega (hat(sigma) - sigma) : (dot(c) - dot(hat(c))) dif V.",
            label="eq:weak-energy",
        ),
        text(
            "This is the reason for the weak form. The unknown displacements of the true material",
            "drop out, all at once, and what is left is a product at each point.",
        ),
        text(
            "*Step 3, the gap.* The true pair $(sigma, dot(c))$ is in the band. So at each point",
            "and instant the product and $k$ times the harm add up to at most $Phi$.",
        ),
        text(
            "*Step 4, the rate.* Steps 2 and 3 give $dot(cal(W)) <= integral_Omega Phi dif V - k",
            "integral_Omega g(sigma, dot(c)) dif V$. The energy pays for the harm: a material can",
            "do harm only as fast as the gap supplies work.",
        ),
        text(
            "*Step 5, the sum over time.* At the start $x$ is the residual stress $hat(rho)$ that",
            "the creep strain $hat(c)(0)$ of the trial leaves. At the end the energy is not",
            "negative. So $0 <= cal(W)(hat(rho)) + integral_0^T integral_Omega Phi dif V dif t - k",
            "integral_0^T integral_Omega g dif V dif t$, which is the statement for the harm.",
        ),
        closing(
            "For a displacement $P$ the trial carries the load $Q + k P$ and $g = 0$. Then the",
            "first integral in @eq:weak-difference is $k P(v)$, and the four steps of the proof of",
            f"{n.name('one-run')} hold with integrals in place of sums. The Lean proof is shorter.",
            "The stress field of the whole body is one vector in the space of fields with a finite",
            "energy, whose scalar product is the integral of $sigma : epsilon$. In that space a",
            f"body is a structure with a single integration point, to which {n.name('one-run')}",
            f"and {n.name('damage')} apply.",
        ),
        n.statement(
            "weak-damage",
            f"""Under the conditions of {n.name("body")} let the trial carry the load of the body,
            and let $w >= 0$ be a weight and $k > 0$. Let the ductility be nowhere below
            $epsilon_f^min > 0$, and let $Phi$ be the gap @eq:weak-gap with the harm $g (a, b) = w
            sqrt(2\\/3) thin norm(b) \\/ epsilon_f^min$. Then for every material in the band""",
            """$display(integral_Omega w thin omega(T) dif V <= 1/k (integral_0^T integral_Omega Phi
            dif V dif t + cal(W)(hat(rho))).)$""",
            """If two fields of damage have the same weak form for the weight of every region, one
            inside it and zero outside, they are the same at almost every point.""",
        ),
        proof(
            "As $w >= 0$ and the ductility is at least $epsilon_f^min$, the weighted rate of",
            f"damage $w dot(omega)$ is at most the harm $g (sigma, dot(c))$. {n.name('body')}",
            "bounds the integral of $g$ over the body and the time. The integral over the body and",
            "the sum over time may change places (Fubini), which gives the left side. For the last",
            "part take the region where one field is greater than the other. The integral of their",
            "difference over it is zero, so its volume is zero.",
        ),
        "### Where the finite elements come in",
        text(
            "A finite element model allows only the displacements that its shape functions make,",
            "$u = sum_a N_a u_a$, for the solution and for the test alike, and takes the integrals",
            "at the integration points with the weights $phi_i$. @eq:weak becomes @eq:balance and",
            "@eq:weak-damage becomes $sum_i phi_i w_i omega_i$. No step of the derivation",
            f"changes, which is {n.name('any-element')}.",
        ),
        text(
            "So the bound exists twice. For a trial by finite elements it is a bound for the model",
            "with that mesh. For a trial that satisfies @eq:weak for *every* $v$ it is a bound for",
            "the body. The numbers in this paper are of the first kind. What the mesh adds is",
            "measured by finer meshes (@sec:mesh) and is not part of the proof.",
        ),
        "### Metal that also yields and hardens {#sec:yield}",
        text(
            "At a corner the stress passes the yield stress at the first loading, and a thermal",
            "stress may do so at every start-up. The strain then has one more part, the plastic",
            "strain $p$, and @eq:strong-fit reads $epsilon(u) = S sigma + c + p + m$. The metal",
            "yields by the rule of von Mises and hardens by that of Prager: its yield surface",
            "keeps its size and moves with the plastic strain. With the *effective stress* $eta =",
            "sigma - H p$ and the hardening modulus $H >= 0$,",
        ),
        tb.equation(
            'norm(op("dev") eta) <= R, quad quad dot(p) "along" op("dev") eta, quad quad '
            'dot(p) = 0 quad "where" norm(op("dev") eta) < R,',
            label="eq:plastic",
        ),
        text(
            "where $R$ is $sqrt(2 \\/ 3)$ times the yield stress in tension. At a point with one",
            "stress it is the yield stress itself. With full tensors the yield stress in tension",
            "rises by $3 H \\/ 2$ for each unit of plastic strain, and in a model with one stress",
            "at each point by $H$. The case $H = 0$ is metal that does not harden. Hardening",
            "stores the energy $1\\/2 thin H thin p : p$ in each unit of volume. Add that of the",
            "difference to the energy of step 2. The sum changes at the rate",
        ),
        tb.equation(
            "integral_Omega (hat(sigma) - sigma) : (dot(c) - dot(hat(c))) dif V + "
            "integral_Omega (hat(eta) - eta) : dot(p) dif V + "
            "integral_Omega (eta - hat(eta)) : dot(hat(p)) dif V.",
            label="eq:plastic-energy",
        ),
        text(
            "The first integral is that of @eq:weak-energy. The *second* belongs to the true",
            "metal. It is never positive if $hat(eta)$ is inside the yield surface. This is Hill's",
            "principle of maximum plastic work [@hill1948]: the stress that causes the flow does",
            "at least as much work on it as any other stress inside the surface. So the plastic",
            "flow of the true metal only takes energy away, and need not be known. The *third*",
            "belongs to the trial, which may flow too. The true metal can do no more work on this",
            "flow than $R thin norm(dot(hat(p)))$, so the third integral is at most that of",
        ),
        tb.equation(
            "zeta = R_max thin norm(dot(hat(p))) - hat(eta) : dot(hat(p)) >= 0.",
            label="eq:plastic-cost",
        ),
        n.statement(
            "yield",
            f"Under the conditions of {n.name('body')} let the metal creep "
            """in the band and yield by @eq:plastic, with a modulus $H >= 0$ that is known, does not
            change with time and is bounded in a body, and a value $R$ that lies between $R_min$ and
            $R_max$ and may change with time. Let the trial have any plastic strain $hat(p)$ that
            changes without a change of volume and keeps $norm(op("dev") hat(eta)) <= R_min$. Loads
            and thermal strains may change in any way that leaves the plastic strains of the metal
            and of the trial continuous in time, with a rate from the right. So what makes the metal
            flow comes on over a time, however short. The metal and the trial may start with any
            strains and any residual stress. With the harm, the weight $w$, the ductility and the
            number $k$ of"""
            f" {n.name('weak-damage')}",
            """$display(integral_Omega w thin omega(T) dif V <= 1/k (integral_0^T integral_Omega
            (Phi + zeta) dif V dif t + cal(U)_0),)$""",
            """where $cal(U)_0 = cal(W)(hat(rho)) + 1\\/2 integral_Omega H norm(hat(p)(0) - p(0))^2
            dif V$ is the energy between the two starts, and $hat(rho)$ is the residual stress that
            the difference $Delta_0 = (hat(c) + hat(p) - c - p)(0)$ of the inelastic strains leaves.
            For a displacement the trial carries $Q + k P$, the gap is without harm, and""",
            """$display(P(u) <= P(hat(u)) - k f + 1/k (integral_0^T integral_Omega (Phi + zeta) dif
            V dif t + cal(U)_0) - integral_Omega sigma_P : Delta_0 dif V.)$""",
            """Both hold in every finite element model, with sums in place of the integrals over
            $Omega$.""",
        ),
        proof(
            f"Take the proof of {n.name('body')} with @eq:plastic-energy in place of",
            "@eq:weak-energy. The second integral there is not positive: where the metal flows,",
            '$dot(p) = lambda op("dev") eta$ with $lambda >= 0$ and $norm(op("dev") eta) = R$, so',
            "$hat(eta) : dot(p) <= lambda R_min R <= eta : dot(p)$. The third is at most the",
            "integral of $zeta$, because $eta : dot(hat(p)) <= R thin norm(dot(hat(p)))$. The",
            "start now has the energy $cal(U)_0$. The Lean proof is again shorter. The pair",
            "$(sigma, -sqrt(H) p)$ is the stress of a structure whose points have more components",
            f"than six. {n.name('damage')} and {n.name('one-run')} hold for it as they stand,",
            "because they never ask how many components a stress has. The first step is proved for",
            "every hardening whose energy is a square of an inner variable.",
        ),
        text(
            "*What the trial pays.* A trial that flows as a metal with the yield value $R'$ does",
            "has $zeta = (R_max - R') norm(dot(hat(p)))$. This is zero if the yield stress is",
            "known. So yield alone costs nothing, and *scatter* in the yield stress costs its",
            "width times the plastic strain. Metal without hardening has one more advantage: its",
            "stress is never above the yield stress, so the maximum in @eq:weak-gap is taken over",
            "these stresses only.",
        ),
        text(
            "*How the trial is found.* We take the plastic strain of the middle run, add the",
            "backward run of @sec:recipe, and let the metal flow in each time step as little as",
            "its yield stress allows. A search then changes the creep strain. While it runs, a",
            "penalty stands in for the yield surface, and after each round the plastic strain is",
            f"corrected. Every bound in this paper is that of {n.name('yield')} for the corrected",
            "trial, whatever the search did before.",
        ),
        text(
            "Leckie and Ponter bounded bodies that creep and yield long ago, for one known law",
            "[@leckieponter1970; @ponter1972]. That two histories of one such metal come closer",
            "in energy is known from Halphen and Nguyen [@halphen1975]. Here the creep law is open",
            "within the band and the yield stress within its limits.",
        ),
    ]
