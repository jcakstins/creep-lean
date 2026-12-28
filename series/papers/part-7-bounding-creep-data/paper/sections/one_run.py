"""Section 4: the bounds from a trial solution, on a displacement and on damage."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, closing, proof, steps, text

import schematic


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Bounds from one solution {#sec:one}",
        "### Principle",
        text(
            "The model is analysed once, with an arbitrary material and under approximately the",
            "load considered. This analysis gives the *trial solution*, which is an auxiliary",
            "quantity and not a prediction. The departure of the trial solution from the band is",
            "then evaluated at each integration point. It would be zero if the band were a single",
            "curve that does not decrease with stress and the trial solution followed it. In",
            "general it is positive, and its sum over",
            "the body and over time limits the difference between the trial solution and the",
            "history of any material in the band.",
        ),
        "### Definition of the gap",
        text(
            "Quantities of the trial solution are denoted by a hat: stress $hat(sigma)_i$, creep",
            "strain $hat(c)_i$, creep rate $hat(r)_i$ and displacement $hat(u)$. The trial",
            "solution satisfies @eq:balance with its own load, and @eq:fit with the elastic",
            "moduli and prescribed strains of the component. Its creep rate is arbitrary. The",
            "*gap* of the trial solution at point $i$ is",
        ),
        tb.equation(
            "Phi_i (t) = max_((x, y) in M_i (t)) thick (hat(sigma)_i - x) : (y - hat(r)_i)",
            label="eq:gap",
        ),
        text(
            "For a single stress it is the area of a rectangle (@fig:gap a). It has the unit of",
            "work per unit time and volume. It follows from the trial solution and the band, and",
            "requires no further information on the actual material. In the theorems below it may",
            "be replaced by any larger number.",
        ),
        tb.figure(
            schematic.gap(),
            caption=(
                "Definition of the gap. (a) Single stress. The trial solution is at $(hat(sigma), "
                "hat(r))$. The gap $Phi$ is the area of the largest rectangle between this point "
                "and any pair $(x, y)$ of the band between $g$ and $h$. (b) Von Mises creep. The "
                "tensors in the gap add as vectors, so that the maximum is sought over the "
                "magnitudes $p$ of the deviator of the stress and $y$ of the creep rate only; "
                "$hat(s)$ is the deviator of $hat(sigma)$."
            ),
            label="fig:gap",
        ),
        "### Bound on a displacement",
        text(
            "Let $P(u)$ be the quantity to be bounded: any linear function of the displacements,",
            "such as the mean displacement of a loaded face or a mean strain. $P$ is applied as a",
            "load. This unit load has the elastic stress $sigma_P$ and the elastic displacement",
            "$u_P$, and $f = P(u_P)$. The trial solution carries the load $Q + k P$ with a small",
            "number $k > 0$. It may start with creep strains $hat(c)_i (0)$. These cause a",
            "residual stress $hat(rho)$, which is in equilibrium with zero load and stores the",
            "elastic energy $cal(W)(hat(rho)) = 1\\/2 sum_i phi_i hat(rho)_i : S_i hat(rho)_i$.",
        ),
        n.statement(
            "one-run",
            """Let $k > 0$, and let a trial solution of any material carry the load $Q + k P$. Then
            every material in the band under the load $Q$ has at the time $T$""",
            """$display(P(u) <= P(hat(u)) - k f + 1/k integral_0^T sum_i phi_i Phi_i dif t
            + 1/k cal(W)(hat(rho)) - sum_i phi_i thin sigma_(P,i) : hat(c)_i (0).)$""",
            """The same with $-P$ in place of $P$ gives a lower bound. The load may vary and
            reverse, and the material need not follow a creep law.""",
        ),
        proof(
            "Let $x = hat(sigma) - sigma$, $e = hat(c) - c$ and $w = hat(u) - u$ be the",
            "differences between the trial solution and the actual solution. The prescribed",
            "strains $m_i$ cancel, so by @eq:balance and @eq:fit",
            end=False,
        ),
        tb.equation(
            'sum_i phi_i x_i : Y_i v = k P(v) quad "for all" v, quad quad S_i x_i + e_i = Y_i w.',
            label="eq:difference",
        ),
        text(
            "*Step 1, rate of the energy.* Let $psi = cal(W)(x) - k P(w)$. Hooke's law is",
            "symmetric, so $dot(cal(W)) = sum_i phi_i x_i : S_i dot(x)_i$. Substituting $S_i",
            "dot(x)_i = Y_i dot(w) - dot(e)_i$ and using the first part of @eq:difference with $v",
            "= dot(w)$ gives",
        ),
        tb.equation(
            "dot(psi) = - sum_i phi_i x_i : dot(e)_i = sum_i phi_i (hat(sigma)_i - sigma_i) : "
            "(dot(c)_i - hat(r)_i) <= sum_i phi_i Phi_i.",
            label="eq:rate",
        ),
        text(
            "The last step is the definition of the gap, because $(sigma_i, dot(c)_i)$ is a pair",
            "of the band. No other property of the material is used in the proof.",
        ),
        text(
            "*Step 2, final state.* The stresses $x$ and $k sigma_P$ carry the same load $k P$.",
            "Their difference carries none, so it does no work on the strain $S sigma_P = Y u_P$.",
            "Hence $cal(W)(x) = k^2 cal(W)(sigma_P) + cal(W)(x - k sigma_P) >= k^2 f \\/ 2$, and",
            "$psi (T) >= k^2 f \\/ 2 - k P(w(T))$.",
        ),
        text(
            "*Step 3, initial state.* The actual solution starts without creep strain, so $e(0) =",
            "hat(c)(0)$ and $x(0) = k sigma_P + hat(rho)$. The work on the strains of the unit",
            "load gives $P(w(0)) = k f + sum_i phi_i sigma_(P,i) : hat(c)_i (0)$. Therefore $psi",
            "(0) = - k^2 f \\/ 2 + cal(W)(hat(rho)) - k sum_i phi_i sigma_(P,i) : hat(c)_i (0)$.",
        ),
        closing(
            "*Step 4, integration.* @eq:rate is integrated from $0$ to $T$, and steps 2 and 3 are",
            "substituted. As $P(w(T)) = P(hat(u)) - P(u)$, division by $k$ gives the bound.",
        ),
        n.statement(
            "any-element",
            f"""{n.name("one-run")} holds for every fully restrained finite element model with the
            strain-displacement matrices $Y_i$, positive integration weights and Hooke's law at each
            point, in one, two or three dimensions. The stresses $sigma_P$ and $hat(rho)$ exist for
            every $P$ and every initial state of the trial solution, and $f >= 0$. The same is true
            of {n.name("damage")} below.""",
        ),
        proof(
            "The proofs use two properties of the elastic law: it is symmetric, and the energy of",
            f"every non-zero stress is positive. Hooke's law has both ({n.name('mesh')}). The",
            "stress $sigma_P$ is the solution of @eq:balance and @eq:fit for the load $P$ without",
            "creep, and $hat(rho)$ that for zero load and the creep strain $hat(c) (0)$. Both",
            "exist by the same result. The number $f = P(u_P) = sum_i phi_i sigma_(P,i) : S_i",
            "sigma_(P,i)$ is twice an energy. No other property of the matrices $Y_i$ is used.",
        ),
        text(
            "The type of element, its order and the number of nodes enter through $Y_i$ only. If",
            "the integration weights are positive, the results therefore apply to any element",
            "without a separate proof.",
        ),
        "### Bound on creep damage {#sec:damage}",
        text(
            "Creep damage is not a displacement, since it is the integral of the magnitude of the",
            "creep rate, irrespective of its direction. The same argument applies if a damage",
            "term is included in the gap. Let $g_i (x, y)$ be the rate of any *damage measure* at",
            "the stress $x$ and the creep rate $y$. The trial solution now carries the load $Q$",
            "itself, and its gap with the damage term is",
        ),
        tb.equation(
            "Phi_i^g (t) = max_((x, y) in M_i (t)) thick (hat(sigma)_i - x) : (y - hat(r)_i) + "
            "k thin g_i (x, y).",
            label="eq:harm-gap",
        ),
        n.statement(
            "damage",
            """Let $k > 0$, and let a trial solution of any material carry the load $Q$. Then the
            damage measure of every material in the band is at most""",
            """$display(integral_0^T sum_i phi_i thin g_i (sigma_i, dot(c)_i) dif t <=
            1/k (integral_0^T sum_i phi_i Phi_i^g dif t + cal(W)(hat(rho))).)$""",
            """A displacement is a special case. For $g_i (x, y) = sigma_(P,i) : y$ the left side
            is""",
            """$display(P(u(T)) - Q(T)(u_P) - sum_i phi_i thin sigma_(P,i) : m_i (T),)$""",
            """the displacement $P$ at the time $T$ less that caused by the load and the prescribed
            strains without creep.""",
        ),
        proof(
            "The trial solution and the actual solution now carry the same load, so step 1 above",
            "gives $dot(cal(W)) = sum_i phi_i (hat(sigma)_i - sigma_i) : (dot(c)_i - hat(r)_i) <=",
            "sum_i phi_i Phi_i^g - k sum_i phi_i g_i (sigma_i, dot(c)_i)$. The energy $cal(W)(x)$",
            "is initially $cal(W)(hat(rho))$ and is never negative. So $0 <= cal(W)(hat(rho)) +",
            "integral sum phi_i Phi_i^g - k integral sum phi_i g_i$, which is the first",
            "statement. For the second, the work of $sigma_P$ on the terms of @eq:fit at the time",
            "$T$ is considered. The right side gives $P(u)$. On the left $sum_i phi_i sigma_(P,i)",
            ": S_i sigma_i$ is the work of $sigma_i$ on the strains $Y_i u_P$, which is",
            "$Q(u_P)$, and $sum_i phi_i sigma_(P,i) : c_i (T)$ is the damage measure.",
        ),
        n.statement(
            "exhaustion",
            f"""Let the ductility at each point and time be at least $epsilon_(f,i)^min > 0$,
            whatever else it depends on, and let $w_i >= 0$. Then the right side of
            {n.name("damage")}, with the damage measure $g_i = w_i macron(y) \\/
            epsilon_(f,i)^min$, is an upper bound on the creep damage $sum_i phi_i w_i omega_i (T)$,
            for every material in the band. Here $macron(y)$ is the equivalent rate of @eq:omega:
            $sqrt(2\\/3) norm(y)$ for a tensor, and $abs(y)$ for a single stress. The bound is that
            of the mean damage of a region if the weights are those of a mean.""",
        ),
        proof(
            "The damage of a material increases by @eq:omega at the rate $dot(macron(epsilon))_i",
            "\\/ epsilon_(f,i)$. Multiplied by $w_i >= 0$ this is at most $g_i (sigma_i,",
            "dot(c)_i)$, because the ductility is at least $epsilon_(f,i)^min$. Summation over",
            "the points and integration over time give at most the damage measure of",
            f"{n.name('damage')}.",
        ),
        text(
            "The damage measure may also depend on stress. Examples are the creep power $sigma :",
            "dot(c)$ and a ductility that decreases with stress. Only the case of the corollary is",
            "computed here.",
        ),
        "### Evaluation of the gap",
        n.statement(
            "gap",
            """(a) For the band of von Mises creep, @eq:mises, and a trial solution that creeps
            without a change of volume, the maximum over two tensors is one over two numbers:""",
            """$display(Phi = max_(p >= 0) thick max_(g(p) <= y <= h(p)) thick norm(y thin hat(s) +
            p thin hat(r)) - p y - hat(sigma) : hat(r))$ with $hat(s) = op("dev") hat(sigma)$.""",
            """If the damage term depends on $p$ and $y$ only, it is added inside the maximum. (b)
            For an element that sets some stresses to zero, as in plane stress, beams and shells,
            the gap of three dimensions may be used, with and without the damage term. (c) The gap
            without the damage term is zero if the band is one curve that does not decrease and the
            trial solution follows it. (d) Consider a time step in which the band and the damage
            term do not change, the trial solution creeps at a constant rate, and its stress changes
            linearly in time. The gap at each time within the step is at most the linear
            interpolation between the gaps at its ends, with and without the damage term. So the
            trapezoidal rule over such steps gives an upper bound on the integral of the gap.""",
        ),
        proof(
            '(a) For $y = lambda op("dev") x$ the terms are $hat(sigma) : y = hat(s) : y$, $x :',
            'hat(r) = op("dev") x : hat(r)$ and $x : y = norm(op("dev") x) norm(y)$. With',
            '$op("dev") x = p thin n$ and $y = norm(y) n$ for one direction $n$ of size 1 the',
            "first two add up to $n : (norm(y) hat(s) + p hat(r))$, which is largest for $n$ along",
            "the sum (@fig:gap b). The sum has no trace, so this $n$ with the magnitudes $p$ and",
            "$norm(y)$ is a pair of the band, and the value is attained. (b) Such an element",
            "represents a part of the full tensors: its creep rate does the same work on its",
            "stress as the full creep rate does on the full stress, in which the other components",
            "are zero. So every product in the gap is the same, and the damage term is that of the",
            "full tensors. (c) For two pairs of one curve $(x - x') : (y - y') >= 0$. With a",
            "single stress this states that the curve does not decrease, and for von Mises creep",
            "it follows in the same way as @eq:norton. So the bracket of @eq:gap is never",
            "positive, and it is zero for the pair of the trial solution itself. (d) For a fixed",
            "pair $(x, y)$ the bracket is linear in $hat(sigma)$ when $hat(r)$ is constant, and a",
            "maximum of linear functions is convex.",
        ),
        "### Construction of the trial solution {#sec:recipe}",
        text(
            "Every trial solution gives a bound. A trial solution that gives a close bound can be",
            "constructed explicitly. Let $c$ be the solution for some material in the band, and",
            "let $H_i (t)$ be the slope of its creep rate with stress. The *adjoint solution* $b$",
            "is a solution for linear creep with these slopes, integrated backwards in time from",
            "$T$ under the unit load:",
        ),
        tb.equation(
            "- dot(b)_i = H_i (t) thin a_i, quad quad b_i (T) = 0, quad quad "
            "a = sigma_P + rho (b),",
            label="eq:backward",
        ),
        text(
            "where $rho (b)$ is the residual stress that results from the creep strain $b$. For",
            "damage $sigma_P$ is replaced by $w_i N_i (t) \\/ epsilon_(f,i)^min$ with the",
            "direction $N_i$ of the creep rate. The quantity $a_i (t)$ is the sensitivity of the",
            "final value to a small increment of creep strain at the point $i$ and the time $t$.",
            "Creep increases the final value where $a_i : dot(c)_i > 0$ and decreases it",
            "elsewhere. The procedure is as follows.",
        ),
        steps(
            "The model is solved with a creep rate in the middle of the band, and @eq:backward is "
            "solved once.",
            "To assess the sharpness of the bound, the material is assigned the upper creep rate "
            "where $a_i : dot(c)_i > 0$ and the lower creep rate elsewhere, and the analysis is "
            "repeated two or three times. This gives an adverse material that lies in the band, "
            "referred to below as the *most adverse material found*.",
            "The trial solution is $hat(c) = c + k thin b$, with $k$ chosen to minimise the "
            "bound. This is a minimisation over a single number and requires no further solution.",
            "For a wide band the trial solution is improved by numerical optimisation. The "
            "optimisation may be stopped at any stage, since every trial solution gives a bound.",
        ),
        text(
            "For one linear creep law this trial solution gives the exact displacement of any",
            "structure. For a single bar under a steady stress and a band around a linear law the",
            "bound is exact for the whole band, for the strain and for the damage, if $k$ is",
            "chosen suitably. The theorems can therefore not be improved in general (Appendix B).",
        ),
        text(
            "**Use of an existing finite element program.** The trial solution may also be an",
            "ordinary solution of a commercial or free program: for the middle of the band under",
            "the load $Q + k P$, or under $Q$ alone for damage. Only the gap has to be evaluated",
            "from its output. This bound is less close. Both are reported below. If the material",
            "yields, the trial solution must flow at the lowest yield stress and harden as the",
            "material does, and its plastic flow adds a term (@sec:yield).",
        ),
    ]
