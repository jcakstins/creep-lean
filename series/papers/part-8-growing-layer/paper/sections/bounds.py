"""Section 3: energy bounds for a general body with evolving properties."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, closing, proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Energy bounds for evolving material properties {#sec:bounds}",
        "### Weak form of equilibrium and energy of the difference",
        text(
            "The body occupies the volume $Omega$ and carries the load $Q(t)$, which may vary with",
            "time. Strains are small. The stress is in equilibrium with the load if, for every",
            "kinematically admissible displacement $v$,",
        ),
        tb.equation(
            "integral_Omega sigma : epsilon(v) dif V = Q(v) .",
            label="eq:weak",
        ),
        text(
            "Here $epsilon(v)$ is the strain of the displacement $v$, and $Q(v)$ is the work of",
            "the load on it. The work of another load $P$ is written $P(v)$ in the same way.",
            "@eq:weak is the *weak form* of equilibrium, which equates the internal and the",
            "external virtual work. In a finite element model the integral is a sum over the",
            "integration points, and $v$ ranges over the nodal displacements. The Lean proofs",
            "address this case, for an arbitrary mesh and any elements with positive integration",
            "weights. The weight of a point is the share of the volume that is assigned to it. The",
            "elastic modulus may increase independently at each point, and Poisson's ratio is",
            "constant in time with a value between $-1$ and $1\\/2$. The weak form for a",
            "continuous body is derived in [@cakstins2026g], and the steps below apply to it",
            "without modification.",
        ),
        text(
            "Consider two solutions for the same body, $(sigma, u)$ and $(hat(sigma), hat(u))$,",
            "over the period from $t = 0$ to $t = T$, with the same history of the stiffness and",
            "the same thermal strain and swelling $m$. Let $x = hat(sigma) - sigma$ denote the",
            "difference of their stresses, $v = hat(u) - u$ that of their displacements and $d$",
            "that of their inelastic strain rates. The energy of the difference, evaluated with",
            "the compliance at time $t$, is",
        ),
        tb.equation(
            "cal(W)_t (x) = 1/2 integral_Omega x : S(t) : x dif V .",
            label="eq:energy",
        ),
        n.statement(
            "growth",
            """Let the loads of the two solutions differ by $k thin P$ at all times, where $P$ is
            a fixed load and $k$ a real number. Let the stiffness grow at any position and time,
            continuously or in steps. Then""",
            """$display([cal(W)_T (x) - k P(v)]_(t = T) - [cal(W)_0 (x) - k P(v)]_(t = 0) <=
            - integral_0^T integral_Omega x : d thin dif V dif t .)$""",
            """The stiffness grows in this sense if the modulus of elasticity does not decrease and
            Poisson's ratio is constant, since the energy of a given stress then does not
            increase.""",
        ),
        proof(
            "Let $S$ first be differentiable in time. The product rule gives",
            end=False,
        ),
        tb.equation(
            "dif / (dif t) (1/2 x : S : x) = x : S : dot(x) + 1/2 x : dot(S) : x .",
        ),
        text(
            "Since the stiffness grows, $x : dot(S) : x <= 0$, and the last term can only",
            "decrease the energy. For the first term, subtraction of the rate forms @eq:rate of",
            "the two solutions gives $S dot(x) = epsilon(dot(v)) - d$, in which the common",
            "strain $m$ cancels. The difference $x$ is in equilibrium with the load $k P$, so",
            "that @eq:weak with the displacement rate $dot(v)$ gives $integral x :",
            "epsilon(dot(v)) dif V = k P(dot(v))$. Hence $dif \\/ (dif t) [cal(W)_t (x) - k",
            "P(v)] <= - integral x : d dif V$, and the result follows by integration over time.",
        ),
        text(
            "A discontinuity of the load or of $m$ makes no contribution, because $x$ is",
            "continuous at that instant. Since the inelastic strains are continuous, an",
            "increment $Delta x$ would be elastic, $S Delta x = epsilon(Delta v)$. The load $k",
            "P$ is the same before and after, so $Delta x$ is in equilibrium with zero load and",
            "does no work on this strain: $integral Delta x : S : Delta x dif V = 0$. Hence",
            "$Delta x = 0$, and $k P(Delta v) = integral x : epsilon(Delta v) dif V = 0$.",
        ),
        closing(
            "If $S$ decreases in any other way, for example in steps, fix an instant $t$ and",
            "hold the compliance at $S(t)$. At later times the actual energy does not exceed the",
            "energy evaluated with $S(t)$, and at earlier times it is not less. At each instant",
            "the energy therefore grows no faster than that for a constant compliance. A",
            "function that is bounded in this way from every instant increases by no more than",
            "the integral of these rates, even if it decreases discontinuously.",
        ),
        "### Comparison of two histories",
        n.statement(
            "forget",
            """Two solutions for one body have the same loads, thermal strains and swelling. Their
            inelastic strain rates $r$ and $hat(r)$ follow the same law, which is monotone in the
            stress, $(hat(sigma) - sigma) : (hat(r) - r) >= 0$. Their initial states are arbitrary.
            From the time $t = 0$ at which their properties are the same, the energy of the
            difference of their stresses does not increase:""",
            """$display(cal(W)_T (hat(sigma) - sigma) <= cal(W)_0 (hat(sigma) - sigma) .)$""",
        ),
        proof(f"This is {n.name('growth')} with $k = 0$, where $x : d >= 0$."),
        text(
            "The rates $r$ may include plastic flow if the material does not harden, since von",
            "Mises flow at a common yield stress satisfies the same condition. The condition is",
            "in general not met by kinematic hardening or by a creep rate that depends on the",
            "accumulated creep strain. One solution may",
            "represent a component that was carburised before loading and the other a component",
            "that was carburised in service. After both layers are complete, the energy of the",
            "difference of their stress fields does not increase.",
        ),
        text(
            "The result holds for a general body, but it concerns only the energy of the body as",
            "a whole. The stresses at a given position, the strains, the creep strains and the",
            "damage of the two histories may still diverge, and the theorem does not imply that",
            "the stresses converge. In the finite element analyses of a tube joint in",
            "[@cakstins2020], models with layers formed at different times converged, and",
            "eventually coincided with the model that was carburised before loading.",
        ),
        "### Bounds on creep damage and displacement {#sec:one-run}",
        text(
            "The quantity of interest is the mean creep damage of a region, evaluated by",
            "ductility exhaustion. The weight $w$ represents the share of each position in the",
            "region, $dot(macron(c)) = (2 \\/ 3 thin dot(c) : dot(c))^(1\\/2)$ is the equivalent",
            "creep rate, and $delta$ is the creep ductility, which may vary with position and",
            "time. The mean damage at the time $T$ is",
        ),
        tb.equation(
            "D_w (T) = integral_0^T integral_Omega w thin dot(macron(c)) / delta dif V dif t .",
            label="eq:damage",
        ),
        text(
            "The creep law is not known exactly. At each position and time a scatter band",
            "$cal(M)(t)$ of admissible pairs $(s, y)$ of stress and creep rate is given, for",
            "example all rates between a lower and an upper curve. The band may change with the",
            "material. An arbitrary solution for the body, with the stress $hat(sigma)$ and the",
            "creep rate $hat(r)$, is taken as the trial solution. Its *gap* measures the departure",
            "from the band. With a factor $k > 0$ and a lower limit $delta_min$ of the ductility",
            "it is",
        ),
        tb.equation(
            "Gamma_k = sup_((s, y) in cal(M)(t)) [(hat(sigma) - s) : (y - hat(r)) + k thin w "
            "thin macron(y) / delta_min] .",
            label="eq:gap",
        ),
        n.statement(
            "damage",
            """The material yields according to von Mises. At each position it has linear kinematic
            hardening with a positive modulus $H$, or it does not harden and has no back stress. The
            back stress $X$ of the actual solution and $hat(X)$ of the trial solution follow the
            rate law @eq:back. The modulus of elasticity and $H$ increase along an arbitrary history
            that is common to the actual and the trial solution. The yield stress lies between two
            values $R_min$ and $R_max$, the creep rate lies in the band, and the ductility is not
            less than $delta_min > 0$. All of these may change with position and time. The loads,
            the thermal strains and the swelling may be cyclic, and are the same in both solutions.
            The plastic flow of the trial solution preserves volume, and its stress, less its back
            stress, lies within the yield surface of $R_min$. Then for every $k > 0$ and every
            material in the band""",
            """$display(D_w (T) <= 1/k [integral_0^T integral_Omega (Gamma_k + z) dif V dif t +
            cal(W)_0 (hat(sigma) - sigma) + cal(H)_0] .)$""",
            """Here $z = R_max macron(hat(a)) - (hat(sigma) - hat(X)) : hat(a)$ is the contribution
            of the plastic rate $hat(a)$ of the trial solution, with $macron(hat(a))$ defined in the
            same way as the equivalent creep rate. The initial energy of the difference of the two
            back stresses is $cal(H)_0 = integral_Omega (hat(X) - X) : (hat(X) - X) \\/ (2 H) dif
            V$ with the values at $t = 0$. It is zero where the material does not harden. If the
            material does not harden at any position, the supremum in @eq:gap is required only over
            the stresses $s$ whose equivalent stress is at most $R_max$.""",
        ),
        proof(
            f"{n.name('growth')} is applied with $k P = 0$ to the sum of the energies of the",
            "stress and of the hardening, the latter being an additional spring whose stiffness",
            "grows. For a material in the band, @eq:gap gives $-x : d <= Gamma_k - k w",
            "dot(macron(c)) \\/ delta$ at each position, with $d$ here the difference of the",
            "creep rates only. The plastic flow of the actual solution does at least as much",
            "work on its own stress as any other admissible stress would do, so that its",
            "contribution is favourable, and that of the trial solution contributes at most $z$.",
            "The final energy is not negative, and the inequality is solved for $D_w$. In a",
            "material that does not harden the stress does not exceed the yield stress, so that",
            "states above $R_max$ are not attained.",
        ),
        text(
            "The bound agrees term by term with that derived in [@cakstins2026g] for constant",
            "moduli. *Growth of the stiffness introduces no additional term.* The yield stress",
            "enters only through its limits, and the ductility only through its minimum value.",
        ),
        n.statement(
            "displacement",
            f"""The material and the trial solution are those of {n.name("damage")}. Let the trial
            solution carry at all times the additional load $k P$, with a fixed load $P$ and $k >
            0$. At $t = 0$ let it have the same
            back stress as the actual solution and the same *stress-free strain*, defined as the
            strain $epsilon - m - S(0) sigma$ that remains at zero stress and zero $m$. Let $u_0$
            and $u_1$ be the elastic displacements under the load $P$ with the initial and the final
            stiffness. Then""",
            """$display(P(u(T)) <= P(hat(u)(T)) - k thin (P(u_0) + P(u_1)) / 2 + 1/k integral_0^T
            integral_Omega (Gamma + z) dif V dif t ,)$""",
            """with the gap $Gamma$ of @eq:gap without its last term and the contribution $z$ of the
            plastic flow of the trial solution.""",
        ),
        proof(
            f"{n.name('growth')} is applied to the sum of the energies of the stress and of the",
            f"hardening, as for {n.name('damage')}. Here $x$ is in equilibrium with $k P$, and",
            "the right-hand side is again at most $Gamma + z$ at each position. The energy of",
            "the difference of the back stresses is zero initially and not negative finally, so",
            "$[cal(W)_T (x) - k P(v)]_(t = T) - [cal(W)_0 (x) - k P(v)]_(t = 0) <= integral_0^T",
            "integral_Omega (Gamma + z) dif V dif t$. *Initial state.* The stress-free strain is",
            "the same in both solutions, which therefore differ by the elastic response to $k",
            "P$, and $v = k u_0$. By @eq:weak its energy is half the work of its load, $k^2",
            "P(u_0) \\/ 2$. The second bracket is $k^2 P(u_0) \\/ 2 - k^2 P(u_0) = -k^2 P(u_0)",
            "\\/ 2$. *Final state.* Let $sigma_1$ be the stress that corresponds to $u_1$. The",
            "stress $x - k sigma_1$ is in equilibrium with zero load, so by @eq:weak it does no",
            "work on the strain $S(T) sigma_1 = epsilon(u_1)$. Hence $cal(W)_T (x) = cal(W)_T (k",
            "sigma_1) + cal(W)_T (x - k sigma_1) >= k^2 P(u_1) \\/ 2$. The result follows by",
            "substitution of both, division by $k$, and $v(T) = hat(u)(T) - u(T)$.",
        ),
        text(
            "$P(u)$ is the displacement in the direction of $P$. For constant moduli the mean of",
            "the two elastic displacements reduces to the single one in the bound of",
            "[@cakstins2026g].",
        ),
        n.statement(
            "locked-in",
            f"""The material is that of {n.name("damage")}. No load acts, and the thermal strains
            and the swelling do not change. The initial stress $sigma_0$ is self-equilibrated, as
            is the case for a residual or a thermal stress. While the material creeps, yields and
            increases in stiffness along an arbitrary history, the work of the stress on the creep
            strain is at most the initial energy:""",
            """$display(integral_0^T integral_Omega sigma : dot(c) dif V dif t <= cal(W)_0
            (sigma_0) + cal(H)_0 .)$""",
            """Here $cal(H)_0 = integral_Omega X : X \\/ (2 H) dif V$ is the energy of the back
            stress $X$, with the values at $t = 0$. It is zero where the material does not
            harden.""",
        ),
        proof(
            "The comparison is made with the same body free of stress, which does not deform.",
            "Since no load acts and $m$ does not change, this is a solution. In",
            f"{n.name('growth')} with $k P = 0$, applied to the sum of the energies of the",
            "stress and of the hardening, the difference is then the state of the material",
            "itself: its stress $sigma$, its back stress $X$, its creep rate $dot(c)$ and its",
            "plastic rate $a$. This energy therefore increases by no more than $- integral_0^T",
            "integral_Omega [sigma : dot(c) + (sigma - X) : a] dif V dif t$. The plastic rate is",
            "parallel to the deviator of $sigma - X$ and preserves volume, so $(sigma - X) : a",
            ">= 0$. The final energy is not negative, and the initial energy is $cal(W)_0",
            "(sigma_0) + cal(H)_0$.",
        ),
        text(
            "Growth of the stiffness therefore does not supply energy to the body. In the total",
            f"form it could, by {n.name('loop')}. If the layer swells while it forms, the",
            "swelling can supply energy, and the right-hand side is then in general not a bound.",
        ),
        "### Unknown kinetics of the property change {#sec:unknown}",
        text(
            "In the preceding results the history of the stiffness is known to the trial",
            "solution. In practice the depth of the layer after a given time in service is",
            "uncertain. The next result admits an error of the trial solution in this respect.",
        ),
        n.statement(
            "course",
            """A solution with the stress $hat(sigma)$, which is continuous in time, and the creep
            rate $hat(r)$ is given for the compliance $hat(S)(t)$. For a body with the compliance
            $S(t)$ the same stresses and displacements are a solution with the creep rate
            $hat(r) + (hat(S) - S) dot(hat(sigma))$.""",
        ),
        proof(
            "$hat(S) dot(hat(sigma)) + hat(r) = S dot(hat(sigma)) + [hat(r) + (hat(S) - S)",
            "dot(hat(sigma))]$. Since $hat(sigma)$ is continuous in time, so is the creep strain",
            "that corresponds to the modified rate.",
        ),
        text(
            "The error in the stiffness contributes only while the stress of the trial solution",
            "changes. A trial solution with a constant stress is independent of the stiffness,",
            "which yields a bound for all histories of the property change.",
        ),
        n.statement(
            "every-course",
            f"""The load is steady, and the thermal strains and the swelling do not change. The
            material is that of {n.name("damage")}. Let $hat(sigma)$ be any stress that is
            constant in time, in equilibrium with the load, and at all times within the yield
            surface given by the current yield stress and zero back stress. Let $dot(hat(u))$ be any
            kinematically admissible displacement rate that is constant in time. Let the gap @eq:gap
            of the stress $hat(sigma)$ and the creep rate $epsilon(dot(hat(u)))$ be evaluated over
            all states that each position may attain at any time, with the minimum ductility over
            all times. Then for every $k > 0$, and for any growth of the stiffness and the
            hardening and any variation of the yield stress, the creep rate and the ductility,""",
            """$display(D_w (T) <= 1/k [T integral_Omega Gamma_k dif V + cal(W)_0 (hat(sigma) -
            sigma_0) + cal(H)_0] ,)$""",
            """where $sigma_0$ is the stress immediately after load application, and $cal(H)_0 =
            integral_Omega X : X \\/ (2 H) dif V$ is the energy of the back stress $X$ at that time,
            which is zero where the material does not harden. The bound can be exact. A bar of unit
            volume under a dead load $P > 0$ creeps in the direction of its stress $sigma$ at any
            rate up to $A |sigma|^n$, $n >= 1$, and has the ductility $delta$. With $hat(sigma) =
            P$, $dot(hat(u)) = 0$ and $k = P delta \\/ n$ the bound is $T A P^n \\/
            delta$, which is the damage of the fastest-creeping material in the band.""",
        ),
        proof(
            "The stress $hat(sigma)$ with the creep rate $epsilon(dot(hat(u)))$ is a solution",
            f"for every compliance, by {n.name('course')} with $dot(hat(sigma)) = 0$. Its gap is",
            f"the same at every instant, and {n.name('damage')} applies. The bar is treated in",
            "Appendix B.",
        ),
        text(
            "The bound does not require a solution for the material while it creeps and changes.",
            "It requires one stress field and one displacement rate field, and the optimal pair",
            "can be found numerically. It also requires the stress $sigma_0$ and the back stress",
            "$X$ immediately after load application. If the body was previously free of stress",
            "and has not flowed or crept by that time, $sigma_0$ is the elastic response to the",
            "load and to $m$, and $X$ is zero. Otherwise both are obtained from an analysis of",
            "the loading from the preceding state. Residual stress, for example from welding,",
            "has to be included, since its omission can make the bound non-conservative.",
        ),
    ]
