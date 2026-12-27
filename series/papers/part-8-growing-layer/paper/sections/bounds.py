"""Section 3: the theorems for any body whose metal changes under load."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, closing, proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Any body whose metal changes {#sec:bounds}",
        "### Balance and energy",
        text(
            "The body has the volume $Omega$. It carries the load $Q(t)$, which may change with",
            "time. Strains are small. The stress balances the load if, for every displacement $v$",
            "that the supports allow,",
        ),
        tb.equation(
            "integral_Omega sigma : epsilon(v) dif V = Q(v) .",
            label="eq:weak",
        ),
        text(
            "This is the *weak form* of equilibrium: the stress does as much work on any small",
            "movement as the load does. In a finite element model the integral is a sum over the",
            "integration points, and $v$ runs over the movements of the nodes. The Lean proofs are",
            "for this case, with any mesh and any elements whose integration weights are positive.",
            "Such a weight is the share of the volume that belongs to a point. At each point the",
            "modulus of elasticity may grow on a course of its own, and Poisson's ratio stays the",
            "same, between $-1$ and $1\\/2$. Part VII derives the weak form for a body without a",
            "mesh [@cakstins2026g]. The steps below read the same there.",
        ),
        text(
            "Now take two runs of one body, $(sigma, u)$ and $(hat(sigma), hat(u))$, with the same",
            "course of the stiffness and the same thermal strain and swelling $m$. Write $x =",
            "hat(sigma) - sigma$ for the difference of their stresses, $v = hat(u) - u$ for that",
            "of their displacements and $d$ for that of the rates of their inelastic strains. The",
            "energy of the difference, with the compliance at the time $t$, is",
        ),
        tb.equation(
            "cal(W)_t (x) = 1/2 integral_Omega x : S(t) : x dif V .",
            label="eq:energy",
        ),
        n.statement(
            "growth",
            """Let the loads of the two runs differ by $k thin P$ at all times, where $P$ is a
            fixed load and $k$ a number. Let the stiffness grow at any place and time, smoothly or
            in steps. Then""",
            """$display([cal(W)_T (x) - k P(v)]_(t = T) - [cal(W)_0 (x) - k P(v)]_(t = 0) <=
            - integral_0^T integral_Omega x : d thin dif V dif t .)$""",
            """The stiffness grows in this sense if the modulus of elasticity never falls and
            Poisson's ratio stays the same: then the energy of a given stress never rises.""",
        ),
        proof(
            "Let $S$ change smoothly first. The product rule gives",
            end=False,
        ),
        tb.equation(
            "dif / (dif t) (1/2 x : S : x) = x : S : dot(x) + 1/2 x : dot(S) : x .",
        ),
        text(
            "The stiffness grows, so $x : dot(S) : x <= 0$, and the last term can only lower the",
            "energy. For the first term subtract the rate forms @eq:rate of the two runs: $S",
            "dot(x) = epsilon(dot(v)) - d$. The strain $m$ is the same in both and drops out. The",
            "difference $x$ balances the load $k P$, so @eq:weak with the movement $dot(v)$ gives",
            "$integral x : epsilon(dot(v)) dif V = k P(dot(v))$. Together, $dif \\/ (dif t)",
            "[cal(W)_t (x) - k P(v)] <= - integral x : d dif V$. Integrate over time.",
        ),
        text(
            "A jump of the load or of $m$ adds nothing, because $x$ does not jump with it. The",
            "strains that are not elastic do not jump, so a step $Delta x$ would be elastic, $S",
            "Delta x = epsilon(Delta v)$. The load $k P$ is the same before and after, so $Delta",
            "x$ balances no load and does no work on this strain: $integral Delta x : S : Delta x",
            "dif V = 0$. Hence $Delta x = 0$, and $k P(Delta v) = integral x : epsilon(Delta v)",
            "dif V = 0$.",
        ),
        closing(
            "If $S$ falls in steps, fix an instant $t$ and keep the compliance $S(t)$. Later the",
            "true energy is no more than the one with $S(t)$, and before it is no less. So at each",
            "instant the energy grows no faster than one with a constant compliance does. A",
            "function that is held in this way from every instant grows by no more than the",
            "integral of these rates, even if it jumps down.",
        ),
        "### The energy between two histories",
        n.statement(
            "forget",
            """Two runs of one body have the same loads, thermal strains and swelling and follow the
            same creep law, in which more stress never means less creep, $(hat(sigma) - sigma) :
            (hat(r) - r) >= 0$. They start from any two states. From the time when their properties
            are the same, the energy of the difference of their stresses never grows:""",
            """$display(cal(W)_T (hat(sigma) - sigma) <= cal(W)_0 (hat(sigma) - sigma) .)$""",
        ),
        proof(f"This is {n.name('growth')} with $k = 0$, where $x : d >= 0$."),
        text(
            "The rates $r$ may hold plastic flow as well, if the metal does not harden: the flow",
            "of von Mises at one yield stress meets the same condition. One run may be a part that",
            "was carburised before it was loaded, and the other a part that was carburised in",
            "service. After both layers are complete, the energy of the difference of their",
            "stresses cannot grow.",
        ),
        text(
            "This holds in every body, but it is about the energy of the whole body and no more.",
            "The stresses at one place, the strains, the creep strains and the damage of the two",
            "histories may still move apart, and the theorem does not say that the stresses ever",
            "meet. The author's thesis found more in finite element runs of a tube joint: its",
            "models with layers that formed at different times came together, and in the end met",
            "the model that was carburised before the load [@cakstins2020].",
        ),
        "### One run bounds the damage {#sec:one-run}",
        text(
            "We ask for the mean creep damage of a region by ductility exhaustion. With a weight",
            "$w$ that is the share of each place in the region, the equivalent creep rate",
            "$dot(macron(c)) = (2 \\/ 3 thin dot(c) : dot(c))^(1\\/2)$ and the ductility $delta$,",
            "which may differ from place to place and change with time, it is",
        ),
        tb.equation(
            "D_w (T) = integral_0^T integral_Omega w thin dot(macron(c)) / delta dif V dif t .",
            label="eq:damage",
        ),
        text(
            "The creep law is not known. At each place and time there is a band $cal(M)(t)$ of",
            "allowed pairs of a stress and a creep rate, for example all rates between a slow and",
            "a fast curve. The band may move while the metal changes. Take *any* run of the body",
            "as a trial, with the stress $hat(sigma)$ and the creep rate $hat(r)$. Its *gap* says",
            "how far it is from the band:",
        ),
        tb.equation(
            "Gamma_k = sup_((s, y) in cal(M)(t)) [(hat(sigma) - s) : (y - hat(r)) + k thin w "
            "thin macron(y) / delta_min] .",
            label="eq:gap",
        ),
        n.statement(
            "damage",
            """The metal yields by von Mises. At each place it has linear kinematic hardening with a
            positive modulus $H$, or it does not harden and has no back stress. The back stress $X$
            of the truth and $hat(X)$ of the trial follow the rates of @eq:back. The modulus of
            elasticity and $H$ grow on any course that the truth and the trial share.
            The yield stress stays between two values $R_min$ and $R_max$, the creep rate stays in
            the band and the ductility does not fall below $delta_min > 0$. All of these may change
            with place and time. The loads, the thermal strains and the swelling may cycle, and are
            the same in both runs. The plastic flow of the trial keeps its volume, and its stress,
            less its back stress, stays within $R_min$. Then for every $k > 0$ and every metal in
            the band""",
            """$display(D_w (T) <= 1/k [integral_0^T integral_Omega (Gamma_k + z) dif V dif t +
            cal(W)_0 (hat(sigma) - sigma) + cal(H)_0] .)$""",
            """Here $z = R_max macron(hat(a)) - (hat(sigma) - hat(X)) : hat(a)$ is the cost of the
            plastic rate $hat(a)$ of the trial, with $macron(hat(a))$ formed as the equivalent creep
            rate is. The energy of the difference of the two back stresses at the start is $cal(H)_0
            = integral_Omega (hat(X) - X) : (hat(X) - X) \\/ (2 H) dif V$ with the values at $t =
            0$. It is zero where the metal does not harden. If the metal does not harden
            anywhere, the largest value in @eq:gap is needed only over the stresses $s$ whose
            equivalent stress is at most $R_max$.""",
        ),
        proof(
            f"Use {n.name('growth')} with $k P = 0$ for the energy of the stress and of the",
            "hardening together; the hardening is one more spring whose stiffness grows. For a",
            "metal in the band, @eq:gap gives $-x : d <= Gamma_k - k w dot(macron(c)) \\/ delta$",
            "at each place. The plastic flow of the truth does at least as much work on its own",
            "stress as any other allowed stress would do, so it only helps, and that of the trial",
            "costs at most $z$. The energy at the end is not negative. Solve for $D_w$. A metal",
            "that does not harden never has more stress than its yield stress, so states above",
            "$R_max$ are none of its states.",
        ),
        text(
            "This is the bound of Part VII [@cakstins2026g], term for term. *The growth of the",
            "stiffness adds nothing to it.* The yield stress enters only through its limits, and",
            "the ductility only through its least value.",
        ),
        n.statement(
            "displacement",
            f"""The metal and the trial are those of {n.name("damage")}. Let the trial carry the
            extra load $k P$ with $k > 0$. At the start let it have the same back stress as the
            truth and the same *strain at rest*, which is the strain $epsilon - m - S(0) sigma$ that
            would stay without stress and without $m$. Let $u_0$ and $u_1$ be the elastic answers to
            the load $P$ with the stiffness at the start and at the end. Then""",
            """$display(P(u(T)) <= P(hat(u)(T)) - k thin (P(u_0) + P(u_1)) / 2 + 1/k integral_0^T
            integral_Omega (Gamma + z) dif V dif t ,)$""",
            """with the gap $Gamma$ of @eq:gap without its last term and the cost $z$ of the
            plastic flow of the trial.""",
        ),
        proof(
            f"Use {n.name('growth')} for the energy of the stress and of the hardening together,",
            f"as for {n.name('damage')}. Now $x$ balances $k P$, and the right side is again at",
            "most $Gamma + z$ at each place. The energy of the difference of the back stresses is",
            "zero at the start and not negative at the end, so $[cal(W)_T (x) - k P(v)]_(t = T) -",
            "[cal(W)_0 (x) - k P(v)]_(t = 0) <= integral_0^T integral_Omega (Gamma + z) dif V dif",
            "t$. *At the start* the strain at rest is the same in both runs. So they differ",
            "by the elastic answer to $k P$, and $v = k u_0$. By @eq:weak its energy is half the",
            "work of its load, $k^2 P(u_0) \\/ 2$. The second bracket is $k^2 P(u_0) \\/ 2 - k^2",
            "P(u_0) = -k^2 P(u_0) \\/ 2$. *At the end* let $sigma_1$ be the stress that goes with",
            "$u_1$. The stress $x - k sigma_1$ balances the load zero, so by @eq:weak it does no",
            "work on the strain $S(T) sigma_1 = epsilon(u_1)$. Hence $cal(W)_T (x) = cal(W)_T (k",
            "sigma_1) + cal(W)_T (x - k sigma_1) >= k^2 P(u_1) \\/ 2$. Put both in, divide by $k$,",
            "and use $v(T) = hat(u)(T) - u(T)$.",
        ),
        text(
            "$P(u)$ is the displacement in the direction of $P$. In Part VII one elastic answer",
            "stands where the mean of two stands here.",
        ),
        n.statement(
            "locked-in",
            f"""The metal is that of {n.name("damage")}. No load acts, and the thermal strains and
            the swelling do not change. The stress $sigma_0$ at the start balances itself, as a
            residual or a thermal stress does. While the metal creeps, yields and grows stiffer on
            any course, the work of the stress on the creep is at most the energy at the start:""",
            """$display(integral_0^T integral_Omega sigma : dot(c) dif V dif t <= cal(W)_0
            (sigma_0) + cal(H)_0 .)$""",
            """Here $cal(H)_0 = integral_Omega X : X \\/ (2 H) dif V$ is the energy of the back
            stress $X$, with the values at the start. It is zero where the metal does not
            harden.""",
        ),
        proof(
            "Compare with the same body without stress, which keeps its shape. No load acts and",
            f"$m$ does not change, so this is a run. In {n.name('growth')} with $k P = 0$, for the",
            "energy of the stress and of the hardening together, the difference is then the state",
            "of the metal itself: its stress $sigma$, its back stress $X$, its creep rate $dot(c)$",
            "and its plastic rate $a$. So this energy grows by no more than $- integral_0^T",
            "integral_Omega [sigma : dot(c) + (sigma - X) : a] dif V dif t$. The plastic rate is",
            "along the deviator of $sigma - X$ and keeps its volume, so $(sigma - X) : a >= 0$.",
            "The energy at the end is not negative, and at the start it is $cal(W)_0 (sigma_0) +",
            "cal(H)_0$.",
        ),
        text(
            "A body cannot gain energy by growing stiffer. In the total form it could, by",
            f"{n.name('loop')}. If the layer swells while it forms, the swelling puts energy in,",
            "and the right side is no bound.",
        ),
        "### When the course of the change is not known {#sec:unknown}",
        text(
            "So far the trial knows how the stiffness grows. In practice the depth of the layer",
            "after so many years is a guess. The next result lets the trial be wrong about it.",
        ),
        n.statement(
            "course",
            """A run with the stress $hat(sigma)$, which does not jump, and the creep rate $hat(r)$
            was computed with the compliance $hat(S)(t)$. For a body with the compliance $S(t)$ the
            same stresses and displacements are a run, with the creep rate
            $hat(r) + (hat(S) - S) dot(hat(sigma))$.""",
        ),
        proof(
            "$hat(S) dot(hat(sigma)) + hat(r) = S dot(hat(sigma)) + [hat(r) + (hat(S) - S)",
            "dot(hat(sigma))]$. As $hat(sigma)$ does not jump, neither does the creep strain that",
            "belongs to the new rate.",
        ),
        text(
            "The error in the stiffness counts only while the stress of the trial *changes*. A",
            "trial whose stress stays the same does not care about the stiffness at all. That",
            "gives a bound for every course at once.",
        ),
        n.statement(
            "every-course",
            f"""The load is steady, and the thermal strains and the swelling do not change. The
            metal is that of {n.name("damage")}. Let $s$ be any stress that balances the load and
            that lies at all times within the yield surface that the metal has before it hardens.
            Let $dot(w)$ be the rate of any movement that the supports allow. Take the gap @eq:gap
            of the stress $s$ and the creep rate $epsilon(dot(w))$ over all states that each place
            may reach at any time, with its least ductility of all times. Then for every $k > 0$,
            however the stiffness and the hardening grow and the yield stress, the creep rate and
            the ductility change,""",
            """$display(D_w (T) <= 1/k [T integral_Omega Gamma_k dif V + cal(W)_0 (s - sigma_0) +
            cal(H)_0] ,)$""",
            """where $sigma_0$ is the stress just after the load has come, and $cal(H)_0 =
            integral_Omega X : X \\/ (2 H) dif V$ the energy of the back stress $X$ at that time,
            which is zero where the metal does not harden. The bound can be exact. A bar of unit
            volume under a dead load $P > 0$ creeps along its stress $sigma$ at any rate up to $A
            |sigma|^n$, $n >= 1$, and has the ductility $delta$. With $s = P$, $dot(w) = 0$ and $k =
            P delta \\/ n$ the bound is $T A P^n \\/ delta$, the damage of the fastest metal
            itself.""",
        ),
        proof(
            "The stress $s$ with the creep rate $epsilon(dot(w))$ is a run for every compliance,",
            f"by {n.name('course')} with $dot(hat(sigma)) = 0$. Its gap is the same at every",
            f"instant. Use {n.name('damage')}. Appendix B has the bar.",
        ),
        text(
            "The bound needs no run of the metal while it creeps and changes. It needs one stress",
            "and one movement, and a computer can search for the best pair. It also needs the",
            "stress $sigma_0$ and the back stress $X$ just after the load has come. If the body",
            "was free of stress before and has not flowed or crept by then, $sigma_0$ is the",
            "elastic answer to the load and to $m$, and $X$ is zero. If not, a run of the loading",
            "from the state before it gives them. A stress that is locked in, for example by",
            "welding, counts too: without it the bound can be too low.",
        ),
    ]
