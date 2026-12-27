"""Section 5: the derivation for a body, the weak form of damage, and metal that yields and
hardens."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text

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
            "Take any displacement $v$ that is zero on $Gamma_u$, a *test displacement*. Multiply",
            "the balance of forces by $v$ and integrate over the body. Because $sigma$ is",
            'symmetric, the product rule gives $(op("div") sigma) dot v = op("div") (sigma v) -',
            "sigma : epsilon(v)$, and the divergence theorem turns the first term into an",
            "integral over the surface:",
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
            point. Then for every such displacement $v$ the work of the stress on $epsilon(v)$ is
            the work of $f$ and of the tractions on the faces.""",
        ),
        text(
            "The step is known, and the divergence theorem gives the same for other shapes. It is",
            "stated here because everything after it uses @eq:weak only. The weak form asks less",
            "than @eq:strong: the stress needs no derivative. This matters at the end of a layer.",
            "There the stress along the wall jumps, and @eq:weak still holds.",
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
            "at almost every point, so nothing is lost. One weight asks one question that has a",
            "finite answer. The damage *at* the tip of a sharp notch has none: it grows with every",
            "finer mesh.",
        ),
        "### From the weak forms to the bound {#sec:chain}",
        text(
            "The trial is any set of fields $hat(sigma), hat(c), hat(u)$ that satisfies @eq:weak",
            "and @eq:strong-fit under the same load. It need not obey the band. Let $x =",
            "hat(sigma) - sigma$, $e = hat(c) - c$ and $z = hat(u) - u$.",
        ),
        text(
            "*Step 1, the difference.* Both histories carry the same load, so subtraction leaves",
            "none:",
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
            "and instant the product, with the harm added to it, is at most",
        ),
        tb.equation(
            "Phi = max_((a, b) in M(t)) thick (hat(sigma) - a) : (b - dot(hat(c))) + k thin w "
            "sqrt(2 / 3) thin norm(b) / epsilon_f^min,",
            label="eq:weak-gap",
        ),
        text(
            "where $k > 0$ is a number of our choice. This is @eq:harm-gap with the harm $w",
            "dot(omega)$, and it contains nothing that is unknown.",
        ),
        text(
            "*Step 4, the rate.* With @eq:weak-damage steps 2 and 3 give $dot(cal(W)) <=",
            "integral_Omega Phi dif V - k dot(D)_w$. The energy pays for the damage: a material",
            "can do harm only as fast as the gap supplies work.",
        ),
        text(
            "*Step 5, the sum over time.* At the start $x$ is the residual stress $hat(rho)$ that",
            "the creep strain $hat(c)(0)$ of the trial leaves. At the end the energy is not",
            "negative. So $0 <= cal(W)(hat(rho)) + integral_0^T integral_Omega Phi dif V dif t -",
            "k D_w (T)$.",
        ),
        n.statement(
            "body",
            f"""Let the fields of stress and creep strain in a body have a finite energy, and let
            the compliance be symmetric and lie between two positive numbers. Then
            {n.name("one-run")} and {n.name("damage")} hold for the body, with integrals over
            $Omega$ in place of the sums over the integration points.""",
        ),
        n.statement(
            "weak-damage",
            """Let the trial be as in @sec:chain, with the gap $Phi$ of @eq:weak-gap, and let the
            ductility be nowhere below $epsilon_f^min > 0$. Then for every weight $w >= 0$, every
            $k > 0$ and every material in the band""",
            """$display(integral_Omega w thin omega(T) dif V <= 1/k (integral_0^T integral_Omega Phi
            dif V dif t + cal(W)(hat(rho))).)$""",
        ),
        proof(
            "Steps 1 to 5 are the argument. The Lean proof is shorter. The stress field of the",
            "whole body is one vector in the space of fields with a finite energy, whose scalar",
            "product is the integral of $sigma : epsilon$. In that space a body is a structure",
            f"with a single integration point, to which {n.name('damage')} applies. The integral",
            "over the body and the sum over time may change places (Fubini), which gives the left",
            "side.",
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
            "where $R$ is $sqrt(2 \\/ 3)$ times the yield stress in tension. The case $H = 0$ is",
            "metal that does not harden. Hardening stores the energy $1\\/2 thin H thin p : p$ in",
            "each unit of volume. Add that of the difference to the energy of step 2. The sum",
            "changes at the rate",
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
            """Let the metal creep in the band and yield by @eq:plastic, with a modulus $H$ that is
            known and a value $R$ that lies between $R_min$ and $R_max$ and may change with time.
            Let the trial have any plastic strain $hat(p)$ without a change of volume that keeps
            $norm(op("dev") hat(eta)) <= R_min$. Loads and temperatures may change in any way, and
            the metal may start with any strains and any residual stress. Then""",
            """$display(integral_Omega w thin omega(T) dif V <= 1/k (integral_0^T integral_Omega
            (Phi + zeta) dif V dif t + cal(U)_0),)$""",
            """where $cal(U)_0$ is the elastic energy and the energy of hardening between the two
            starts. The same holds for a displacement, in a body and in every finite element
            model.""",
        ),
        proof(
            "Steps 1 to 5 with @eq:plastic-energy in place of @eq:weak-energy. The Lean proof is",
            "again shorter. The pair $(sigma, -sqrt(H) p)$ is the stress of a structure whose",
            f"points have more components than six. {n.name('damage')} holds for it as it stands,",
            "because it never asks how many components a stress has. The statement is proved for",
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
