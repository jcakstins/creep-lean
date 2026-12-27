"""Section 4: the bound from one run, for a displacement and for damage."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, closing, proof, steps, text

import schematic


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## One run {#sec:one}",
        "### The idea",
        text(
            "Run the model once, with any material and under almost the load in question. This is",
            "the *trial run*. It is a tool and not a prediction. Then look at each integration",
            "point and ask how far the trial is from the band there. If the trial were a material",
            "in the band and the band a single curve, the answer would be zero. In general it is a",
            "positive number, and its sum over the body and time limits how far any true history",
            "can be from the trial.",
        ),
        "### The gap",
        text(
            "Marks with a hat belong to the trial: stress $hat(sigma)_i$, creep strain $hat(c)_i$,",
            "creep rate $hat(r)_i$, displacement $hat(u)$. The trial obeys @eq:balance with its",
            "own load, and @eq:fit with the elastic moduli and given strains of the component. Its",
            "creep rate may be anything. The *gap* of the trial at point $i$ is",
        ),
        tb.equation(
            "Phi_i (t) = max_((x, y) in M_i (t)) thick (hat(sigma)_i - x) : (y - hat(r)_i)",
            label="eq:gap",
        ),
        text(
            "For one stress it is the area of a rectangle (@fig:gap a). It has the unit of work",
            "per time and volume. It is known as soon as the trial is known, without any knowledge",
            "of the true material beyond the band. In the theorems below any larger number may",
            "stand for it.",
        ),
        tb.figure(
            schematic.gap(),
            caption=(
                "The gap. (a) For one stress: the trial run is at $(hat(sigma), hat(r))$. Over "
                "all pairs $(x, y)$ of the band between $g$ and $h$, the gap $Phi$ is the largest "
                "rectangle between the two points. (b) For von Mises creep the tensors in the gap "
                "add up like arrows, so only the sizes $p$ and $y$ have to be searched; $hat(s)$ "
                "is the deviator of $hat(sigma)$."
            ),
            label="fig:gap",
        ),
        "### The bound on a displacement",
        text(
            "Let $P(u)$ be the quantity in question: any linear function of the displacements,",
            "such as the mean displacement of a loaded face or a mean strain. Apply $P$ as a load.",
            "This unit load has the elastic stress $sigma_P$ and the elastic displacement $u_P$,",
            "and $f = P(u_P)$. The trial run carries the load $Q + k P$ with a small number $k >",
            "0$. It may start with creep strains $hat(c)_i (0)$. These leave a residual stress",
            "$hat(rho)$, which balances no load and stores the elastic energy $cal(W)(hat(rho)) =",
            "1\\/2 sum_i phi_i hat(rho)_i : S_i hat(rho)_i$.",
        ),
        n.statement(
            "one-run",
            """Let $k > 0$, and let a trial run of any material carry the load $Q + k P$. Then every
            material in the band under the load $Q$ has at the time $T$""",
            """$display(P(u) <= P(hat(u)) - k f + 1/k integral_0^T sum_i phi_i Phi_i dif t
            + 1/k cal(W)(hat(rho)) - sum_i phi_i thin sigma_(P,i) : hat(c)_i (0).)$""",
            """The same with $-P$ in place of $P$ gives a lower bound. The load may vary and
            reverse, and the material need not follow a law.""",
        ),
        proof(
            "Let $x = hat(sigma) - sigma$, $e = hat(c) - c$ and $w = hat(u) - u$ be the",
            "differences between trial and truth. The given strains $m_i$ drop out, so by",
            "@eq:balance and @eq:fit",
            end=False,
        ),
        tb.equation(
            'sum_i phi_i x_i : Y_i v = k P(v) quad "for all" v, quad quad S_i x_i + e_i = Y_i w.',
            label="eq:difference",
        ),
        text(
            "*Step 1, the rate.* Let $psi = cal(W)(x) - k P(w)$. Hooke's law is symmetric, so",
            "$dot(cal(W)) = sum_i phi_i x_i : S_i dot(x)_i$. Insert $S_i dot(x)_i = Y_i dot(w) -",
            "dot(e)_i$ and use the first part of @eq:difference with $v = dot(w)$:",
        ),
        tb.equation(
            "dot(psi) = - sum_i phi_i x_i : dot(e)_i = sum_i phi_i (hat(sigma)_i - sigma_i) : "
            "(dot(c)_i - hat(r)_i) <= sum_i phi_i Phi_i.",
            label="eq:rate",
        ),
        text(
            "The last step is the definition of the gap, because $(sigma_i, dot(c)_i)$ is a pair",
            "of the band. This is the only place where the material enters.",
        ),
        text(
            "*Step 2, the end.* The stresses $x$ and $k sigma_P$ carry the same load $k P$. Their",
            "difference carries none, so it does no work on the strain $S sigma_P = Y u_P$. Hence",
            "$cal(W)(x) = k^2 cal(W)(sigma_P) + cal(W)(x - k sigma_P) >= k^2 f \\/ 2$, and $psi",
            "(T) >= k^2 f \\/ 2 - k P(w(T))$.",
        ),
        text(
            "*Step 3, the start.* The truth starts without creep strain, so $e(0) = hat(c)(0)$ and",
            "$x(0) = k sigma_P + hat(rho)$. Work on the strains of the unit load gives $P(w(0)) =",
            "k f + sum_i phi_i sigma_(P,i) : hat(c)_i (0)$. Therefore $psi (0) = - k^2 f \\/ 2 +",
            "cal(W)(hat(rho)) - k sum_i phi_i sigma_(P,i) : hat(c)_i (0)$.",
        ),
        closing(
            "*Step 4.* Integrate @eq:rate from $0$ to $T$ and insert steps 2 and 3. As $P(w(T)) =",
            "P(hat(u)) - P(u)$, division by $k$ gives the bound.",
        ),
        n.statement(
            "any-element",
            f"""{n.name("one-run")} holds for every finite element model with the
            strain-displacement matrices $Y_i$, positive integration weights, supports that hold it
            and Hooke's law at each point, in one, two or three dimensions. The stresses $sigma_P$
            and $hat(rho)$ exist for every $P$ and every start of the trial, and $f >= 0$. The same
            is true of {n.name("damage")} below.""",
        ),
        proof(
            "The proofs use two properties of the elastic law: it is symmetric, and every stress",
            f"but zero stores positive energy. Hooke's law has both ({n.name('mesh')}). The stress",
            "$sigma_P$ is the solution of @eq:balance and @eq:fit for the load $P$ without creep,",
            "and $hat(rho)$ that for no load and the creep strain $hat(c) (0)$. Both exist by the",
            "same result. The number $f = P(u_P) = sum_i phi_i sigma_(P,i) : S_i sigma_(P,i)$ is",
            "twice an energy. Nothing else is asked of the matrices $Y_i$.",
        ),
        text(
            "The type of element, its order and the number of nodes enter through $Y_i$ only. As",
            "long as the integration weights are positive, nothing has to be proved again for a",
            "new element.",
        ),
        "### The bound on damage {#sec:damage}",
        text(
            "Damage is not a displacement: it adds up the size of the creep rate, whatever its",
            "direction. The same argument covers it if the harm that is done counts in the gap.",
            "Let $g_i (x, y)$ be any rate of harm at the stress $x$ and the creep rate $y$. The",
            "trial now carries the load $Q$ itself, and its gap with harm is",
        ),
        tb.equation(
            "Phi_i^g (t) = max_((x, y) in M_i (t)) thick (hat(sigma)_i - x) : (y - hat(r)_i) + "
            "k thin g_i (x, y).",
            label="eq:harm-gap",
        ),
        n.statement(
            "damage",
            """Let $k > 0$, and let a trial run of any material carry the load $Q$. Then the harm in
            every material in the band is at most""",
            """$display(integral_0^T sum_i phi_i thin g_i (sigma_i, dot(c)_i) dif t <=
            1/k (integral_0^T sum_i phi_i Phi_i^g dif t + cal(W)(hat(rho))).)$""",
            """A displacement is a harm too. For $g_i (x, y) = sigma_(P,i) : y$ the left side is""",
            """$display(P(u(T)) - Q(T)(u_P) - sum_i phi_i thin sigma_(P,i) : m_i (T),)$""",
            """the displacement $P$ at the time $T$ less what load and given strains cause without
            creep.""",
        ),
        proof(
            "Now trial and truth carry one load, so step 1 above gives $dot(cal(W)) = sum_i phi_i",
            "(hat(sigma)_i - sigma_i) : (dot(c)_i - hat(r)_i) <= sum_i phi_i Phi_i^g - k sum_i",
            "phi_i g_i (sigma_i, dot(c)_i)$. The energy $cal(W)(x)$ starts at $cal(W)(hat(rho))$",
            "and is never negative. So $0 <= cal(W)(hat(rho)) + integral sum phi_i Phi_i^g - k",
            "integral sum phi_i g_i$, which is the first statement. For the second let $sigma_P$",
            "do work on @eq:fit at the time $T$. The right side gives $P(u)$. On the left $sum_i",
            "phi_i sigma_(P,i) : S_i sigma_i$ is the work of $sigma_i$ on the strains $Y_i u_P$,",
            "which is $Q(u_P)$, and $sum_i phi_i sigma_(P,i) : c_i (T)$ is the harm.",
        ),
        n.statement(
            "exhaustion",
            f"""Let the ductility at each point and instant be at least $epsilon_(f,i)^min > 0$,
            whatever else it depends on, and let $w_i >= 0$. Then the right side of
            {n.name("damage")}, with the harm $g_i = w_i macron(y) \\/ epsilon_(f,i)^min$, is an
            upper bound on the creep damage $sum_i phi_i w_i omega_i (T)$, for every material in the
            band. Here $macron(y)$ is the equivalent rate of @eq:omega: $sqrt(2\\/3) norm(y)$ for a
            tensor, and $abs(y)$ for one stress. The bound is that of the mean damage of a region if
            the weights are those of a mean.""",
        ),
        proof(
            "The damage of a material grows by @eq:omega at the rate $dot(macron(epsilon))_i \\/",
            "epsilon_(f,i)$. Times $w_i >= 0$ this is at most $g_i (sigma_i, dot(c)_i)$,",
            "because the ductility is at least $epsilon_(f,i)^min$. Add over the points and",
            f"integrate over time. The result is at most the harm of {n.name('damage')}.",
        ),
        text(
            "The harm may also depend on stress, for example as the power $sigma : dot(c)$ or as a",
            "ductility that falls with stress. We compute only the case of the corollary.",
        ),
        "### Computing the gap",
        n.statement(
            "gap",
            """(a) For the band of von Mises creep, @eq:mises, and a trial that creeps without a
            change of volume, the search over two tensors is one over two numbers:""",
            """$display(Phi = max_(p >= 0) thick max_(g(p) <= y <= h(p)) thick norm(y thin hat(s) +
            p thin hat(r)) - p y - hat(sigma) : hat(r))$ with $hat(s) = op("dev") hat(sigma)$.""",
            """If the harm depends on $p$ and $y$ only, it is added inside the maximum. (b) An
            element that sets some stresses to zero, as in plane stress, beams and shells, may use
            the gap of three dimensions, with and without harm. (c) The gap without harm is zero if
            the band is one curve that does not decrease and the trial follows it. (d) Take a time
            step in which the band and the harm do not change, the trial creeps at a constant rate,
            and its stress changes linearly in time. The gap at each instant of the step is at most
            the straight line between the gaps at its ends, with and without harm. So the
            trapezoidal rule over such steps gives an upper bound on the integral of the gap.""",
        ),
        proof(
            '(a) For $y = lambda op("dev") x$ the terms are $hat(sigma) : y = hat(s) : y$, $x :',
            'hat(r) = op("dev") x : hat(r)$ and $x : y = norm(op("dev") x) norm(y)$. With',
            '$op("dev") x = p thin n$ and $y = norm(y) n$ for one direction $n$ of size 1 the',
            "first two add up to $n : (norm(y) hat(s) + p hat(r))$, which is largest for $n$ along",
            "the sum (@fig:gap b). The sum has no trace, so this $n$ with the sizes $p$ and",
            "$norm(y)$ is a pair of the band, and the value is reached. (b) Such an element takes",
            "a part of the full tensors: its creep rate does the same work on its stress as the",
            "full one does on the full stress, in which the other components are zero. So every",
            "product in the gap is the same, and the harm is that of the full tensors. (c) For two",
            "pairs of one curve $(x - x') : (y - y') >= 0$. With one stress this says that the",
            "curve does not decrease, and for von Mises creep it follows as @eq:norton does. So",
            "the bracket of @eq:gap is never positive, and it is zero for the pair of the trial",
            "itself. (d) For a fixed pair $(x, y)$ the bracket is linear in $hat(sigma)$ when",
            "$hat(r)$ is constant, and a maximum of linear functions is convex.",
        ),
        "### A good trial {#sec:recipe}",
        text(
            "Every trial gives a bound. A good one gives a close bound, and it can be written",
            "down. Take a run $c$ of some material in the band. Let $H_i (t)$ be the slope of its",
            "creep rate with stress. The *backward run* $b$ is a run in linear creep with these",
            "slopes, from the end to the start, under the unit load:",
        ),
        tb.equation(
            "- dot(b)_i = H_i (t) thin a_i, quad quad b_i (T) = 0, quad quad "
            "a = sigma_P + rho (b),",
            label="eq:backward",
        ),
        text(
            "where $rho (b)$ is the residual stress that the creep strain $b$ leaves. For damage",
            "$sigma_P$ is replaced by $w_i N_i (t) \\/ epsilon_(f,i)^min$ with the direction $N_i$",
            "of the creep rate. The number $a_i (t)$ says how much a little creep at the point $i$",
            "and the time $t$ changes the quantity at the end. Creep raises it where $a_i :",
            "dot(c)_i > 0$ and lowers it elsewhere. The recipe is:",
        ),
        steps(
            "Run the model with the middle of the band. Run @eq:backward once.",
            "To see how close the bound will be, let the metal creep fast where $a_i : dot(c)_i > "
            "0$ and slowly elsewhere, and repeat two or three times. This gives a bad material "
            "that exists, called the *worst material found* below.",
            "Use the trial $hat(c) = c + k thin b$ and choose $k$ so that the bound is least. "
            "This is a search over one number and needs no further run.",
            "For a wide band, improve the trial by minimisation. The search may stop at any time, "
            "as every trial gives a bound.",
        ),
        text(
            "For one linear creep law this trial gives the exact displacement of any structure.",
            "For one bar under a steady stress and a band around a linear law the bound is exact",
            "for the whole band, for the strain and for the damage, if $k$ is chosen well. So the",
            "theorems cannot be improved in general (Appendix B).",
        ),
        text(
            "**With an existing finite element program.** The trial may also be an ordinary run of",
            "a commercial or free program: the middle of the band under the load $Q + k P$, or",
            "under $Q$ alone for damage. Only the gap has to be worked out from its output. This",
            "bound is looser. We give both. If the metal yields, the run must flow at the lowest",
            "yield stress and harden as the metal does, and its plastic flow adds a term",
            "(@sec:yield).",
        ),
    ]
