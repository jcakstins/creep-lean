"""Section 6: variable loading and self-equilibrated stresses."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, closing, proof, sig, text

import figures
import tables
from facts import facts, hours, percent, redistribution_time, span
from part7.carburised import BULK_YIELD


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    dead, held = (f.dwell_spread[name] for name in ("dead load", "Z = 1"))
    known, unknown = f.heated_plates
    low, high = f.relaxation_spread
    return [
        "## Variable loading and self-equilibrated stress {#sec:loads}",
        text(
            "The load on a boiler is not constant. The boiler is started, operates for",
            "approximately 10 000 hours and is shut down [@cakstins2020]. Its stresses are of two",
            "kinds. The *pressure* is an external load, and the stress that balances it is not",
            "removed by creep. The stress due to a *temperature difference* and the *residual",
            "stress of a weld* are in equilibrium without a load and are relaxed by creep. They",
            "are referred to here as self-equilibrated stresses. In design codes they are termed",
            "secondary.",
        ),
        text(
            f"{n.name('yield')} covers both kinds, in any order in time, provided that a change",
            "that causes plastic flow is not instantaneous. This section gives further results for",
            "steady loads and for self-equilibrated stresses. They follow from the same energy",
            "balance and can be evaluated by hand.",
        ),
        "### Steady load",
        n.statement(
            "steady",
            """Let the load, the temperatures and the band be steady from a time $0$ on, when the
            material has the stress $sigma_0$ and the plastic strain $p_0$. Let $s$ be *any* stress
            that is in equilibrium with the load and stays within the yield surface of the material
            before it hardened, $norm(op("dev") s) <= R$ at every time. Let $Gamma(s)$ be the gap
            @eq:weak-gap of the stress $s$ at the creep rate zero, with the damage term for the
            minimum ductility, integrated over the body. Let $cal(H)_0 = 1\\/2 integral_Omega H thin
            p_0 : p_0 dif V$ be the energy that hardening has stored. Then for every material in the
            band and every $k > 0$ the damage that it accumulates from the time $0$ on is at
            most""",
            "$display(D_w (T) - D_w (0) <= (T thin Gamma(s) + cal(W)(sigma_0 - s) + cal(H)_0) / k "
            ".)$",
            """The same holds in every finite element model, for any damage measure.""",
        ),
        proof(
            "Consider a trial solution that keeps the stress $s$ and does not creep or flow. Its",
            "creep strain is that which makes the elastic strain of $s$ and the prescribed strains",
            "compatible. The trial solution is admissible, because $s$ is in equilibrium with the",
            "load at every time and nothing in it changes. It has $hat(p) = 0$, so its effective",
            "stress is $s$, which is within the yield surface. The band is steady, so the gap of",
            "the trial solution is the same at every time, and as nothing flows, $zeta = 0$. Its",
            "initial state differs from that of the material by the stress $s - sigma_0$ and the",
            f"plastic strain $p_0$. The result follows from {n.name('yield')}.",
        ),
        text(
            "No creep analysis is required, only a stress field that is in equilibrium with the",
            "load and within the yield surface before hardening, such as the elastic stress, the",
            "stress of steady-state creep or that of plastic collapse. Martin, Leckie and Ponter",
            "derived bounds of this kind for a single known creep law [@martin1966;",
            "@leckiemartin1967; @ponter1974]. Here the law is only known to lie in a band. The",
            "first term increases with time and the others do not, so that the contribution of the",
            "initial state is counted only once.",
        ),
        "### Self-equilibrated stress",
        n.statement(
            "locked-in",
            """No load acts, and the temperatures are steady. The material has the self-equilibrated
            stress $sigma_0$ initially, creeps, and may yield and harden. Let $cal(U)_0 =
            cal(W)(sigma_0) + cal(H)_0$ be the energy that it stores initially.""",
            """(a) Whatever the creep law is, from point to point and in time, the work of the
            stress on the creep is never more than this energy,""",
            "$display(integral_0^T integral_Omega sigma : dot(c) dif V dif t <= cal(U)_0 .)$",
            """(b) Let the material creep along the deviator of its stress, and at the von Mises
            stress $S$ at most at the equivalent rate $h(S) >= 0$, where $h$ does not decrease. Then
            the mean equivalent creep strain that a region of the volume $V_0$ accumulates in the
            time $T$ is at most""",
            '$display(cal(U)_0 / (S thin V_0) + T thin h(S) quad "for every" S > 0 .)$',
            """Both hold in every finite element model.""",
        ),
        proof(
            "(a) Zero stress is in equilibrium with zero load. Consider therefore a trial solution",
            "without stress that neither creeps nor flows. By @eq:plastic-energy the energy",
            "$cal(W)(sigma) + 1\\/2 integral_Omega H thin p : p dif V$ of the material changes at",
            "the rate $- integral_Omega sigma : dot(c) dif V - integral_Omega eta : dot(p) dif V$.",
            "The second integral is not negative, because the material flows along $eta$. The",
            "energy is never negative, so the time integral of the first is at most the initial",
            "energy.",
            end=False,
        ),
        closing(
            "(b) Creep along the deviator does the work $sigma : dot(c)$ that is the von Mises",
            "stress times the equivalent creep rate. Where the von Mises stress is above $S$, each",
            "unit of creep strain requires at least the work $S$, and (a) limits that work over",
            "the whole body to $cal(U)_0$. Where it is not above $S$, the creep rate is at most",
            "$h(S)$, as $h$ does not decrease. The sum of the two parts is divided by $V_0$.",
        ),
        text(
            "Part (a) requires neither a band nor creep data. It explains why a self-equilibrated",
            "stress is less damaging than a load that causes the same stress: the creep work is",
            "limited to the energy stored initially. The temperatures must be steady for this.",
            "Heating and cooling supply further energy, and (a) then holds for each period of",
            "steady temperature with the energy at its start. Part (b) converts the energy into a",
            "creep strain. The energy $cal(U)_0$ is that of the whole body, not of the region. If",
            "the region is small and the remainder of the body is large and elastic, the energy of",
            "the remainder is released into the region, whose creep strain can be many times",
            "$sigma_0 \\/ E$. This is *elastic follow-up*. In R5 it is described by the factor $Z$",
            "of @eq:relaxation, which has to be estimated. Here it is represented by an energy,",
            "which follows from a single elastic analysis.",
        ),
        n.statement(
            "faster",
            """Consider a finite element model under steady loads and temperatures, and a material
            whose yield value is steady and whose creep rate depends on the stress only. Let a
            second material creep $lambda > 0$ times as fast at every stress and yield and harden in
            the same way. Then the history of the first, read at the time $lambda t$, is a history
            of the second at the time $t$, from the same initial state. If the creep law is
            monotone, the stresses of the second from this initial state are unique. Where $H > 0$,
            and in a material that does not yield, its strains are unique as well.""",
        ),
        proof(
            "The load and the prescribed strains are the same at all times, so the stresses and",
            "strains of the first at the time $lambda t$ satisfy @eq:balance and @eq:fit at the",
            "time $t$. By the chain rule their creep rate is $lambda$ times that of the first at",
            "the same stress, which is the law of the second. The plastic rate is also $lambda$",
            "times as large. @eq:plastic prescribes its direction and not its magnitude, so it",
            "still holds. Now consider two histories of the second material from one initial",
            "state, and let $x$ be the difference of their stresses and $d$ that of their",
            f"plastic strains. As for {n.name('history')} the energy $cal(W)(x) + 1\\/2 sum_i",
            "phi_i H_i norm(d_i)^2$ does not increase: creep reduces it because the creep law is",
            "monotone, and plastic flow because of the second integral of @eq:plastic-energy,",
            "once for each history. It is zero initially, so $x = 0$, and $d_i = 0$ where $H_i >",
            "0$.",
        ),
        text(
            "A *single* solution over a sufficiently long time therefore gives the result for",
            "every creep rate that differs by the same factor at all points. The slope of its",
            "damage curve gives the sensitivity, if the ductility does not depend on the creep",
            "rate: for a creep rate that is higher by one per cent, the damage $D(T)$ at the time",
            "$T$ increases by $T dot(D)(T) \\/ D(T)$ per cent. For a bar under a constant stress",
            "this factor is 1. For a bar that relaxes at a fixed length it is lower and tends to",
            "zero.",
        ),
        "### Influence of scatter during a dwell",
        text(
            "@fig:dwell shows this influence for a dwell of 10 000 hours. Under a dead load the",
            f"creep strain for the highest creep rate of the band is {sig(dead, 2)} times that for",
            "the lowest, at any stress. For an initial stress of 200 MPa at a fixed length ($Z =",
            f"1$) it is only {sig(held, 3)} times as large, because the stress relaxes sooner if",
            "the creep rate is higher.",
        ),
        text(
            "The axes of @fig:dwell are normalised. The creep strain $c$ is divided by the elastic",
            "strain $sigma_0 \\/ E$ at the initial stress $sigma_0$, and the time $t$ by the",
            "*redistribution time*",
        ),
        tb.equation(
            't_"red" = sigma_0 / (E thin dot(epsilon)_c (sigma_0)) ,', label="eq:redistribution"
        ),
        text(
            "where $E$ is the elastic modulus and $dot(epsilon)_c (sigma_0)$ the creep rate at the",
            "stress $sigma_0$. It is the time in which the material creeps by its elastic strain",
            "at this stress [@webster1994]. For a creep rate proportional to $sigma^n$ with $n >",
            "1$,",
            "integration of @eq:relaxation gives",
        ),
        tb.equation(
            "(c E) / sigma_0 = Z [1 - (1 + (n - 1) / Z thin x)^(-1\\/(n - 1))] , quad quad "
            'x = t / t_"red" .',
            label="eq:dwell",
        ),
        text(
            "For a dead load the ratio is $x$. One curve in @fig:dwell (c) therefore applies to",
            "all initial stresses. For the reference creep law",
            f'$t_"red"$ is {hours(redistribution_time(100.0))} hours at 100 MPa,',
            f"{hours(redistribution_time(200.0))} hours at 200 MPa and",
            f"{hours(redistribution_time(300.0))} hours at 300 MPa.",
        ),
        text(
            "*Comparison with tests.* In the creep tests of the steel X20Cr13 under constant load,",
            "the highest creep rate of the band is",
            f"{sig(f.relaxation['factor of the band'] ** 2, 2)} times the lowest. For the 15 tests",
            "of that steel at a fixed length the same band gives creep strains that differ only by",
            f"a factor of {sig(low, 2)} to {sig(high, 2)}, if the delayed strain is neglected. If",
            "the delayed strain is included, the measured stresses lie within the limits except",
            "for a few readings (@sec:relaxation).",
        ),
        tb.figure(
            figures.one_dwell(f),
            caption=(
                "Single dwell of a bar of Type 316H steel at 550 °C with the creep law of "
                "[@cakstins2020] and creep rates within a factor of 2 above and below it. The "
                "stress is uniform in the bar, so the result does not depend on its size. The "
                'redistribution time $t_"red"$ of @eq:redistribution is that of the reference '
                "creep law. (a) Support conditions. With the spring the stress decreases by "
                "$E \\/ Z$ per unit of creep strain. (b) Creep strain $c$ over the elastic strain "
                "for an initial stress $sigma_0 = 200$ MPa, up to 10 000 hours. Shaded: range from "
                "the lowest to the highest creep rate. (c) Ratio of the creep strains for the "
                "highest and the lowest creep rate at the end of the dwell. For a dwell of 10 000 "
                "hours the curves cover the initial stresses from 100 to 300 MPa."
            ),
            label="fig:dwell",
        ),
        text(
            "The results indicate the relative importance of the data. For a load, the scatter",
            "in creep rate has its full effect. For a self-equilibrated stress its effect is",
            "small only once creep has relaxed most of the stress: at a fixed length, after 10",
            "000 hours, the creep strain for the highest creep rate is",
            f"{sig(f.fixed_length_spread(200.0), 2)} times that for the lowest from 200 MPa, but",
            f"{sig(f.fixed_length_spread(120.0), 2)} times from 120 MPa. Where most of the",
            "stress has relaxed, the damage is governed by the stress at the start of the dwell,",
            "the stiffness of the surrounding structure and the ductility. The scatter of the",
            "*ductility* is not reduced by any of these effects and enters the damage directly.",
        ),
        "### Wall under cyclic heating {#sec:cycles}",
        text(
            "The sharpness of the bound for a material that yields is examined for a wall of a",
            "single material, divided into six slices, that is free to extend but not to bend. One",
            "side is heated and cooled three times. The thermal stress is 1.6 times the lowest",
            "yield stress, so that the faces yield at the first start-up. They creep during each",
            "dwell, with $n = 5$. In the most adverse material found, the shut-downs and the later",
            "start-ups cause no plastic flow. The sharpness of the bound for a material that",
            "yields in every cycle was not examined. The quantity considered is the creep strain",
            "of the cold face, which is in tension. @tbl:plate gives it relative to the reference",
            "solution.",
        ),
        tables.heated_plate(f),
        text(
            f"*Known yield stress.* The bound is {span(known)} % above the most adverse material",
            "found. *Yield stress known only within limits.* The trial solution must allow for the",
            "plastic flow of every material between the limits, and the bound increases",
            "considerably. For creep rates within a factor of 1.5 and a difference of 5 % between",
            "the lowest and the highest yield stress",
            f"it is {percent(unknown[0.05])} % above the most adverse material found, and for 25 %",
            f"it is {percent(unknown[0.25])} % above it. This is a weakness of the bound: a small",
            "uncertainty in the yield stress has a larger effect on the bound than on the response",
            "of the wall.",
        ),
        "### Scope of the results",
        bullets(
            "**Covered:** any history of loads and thermal strains in which no change that causes "
            "plastic flow is instantaneous, plastic flow in every cycle, hardening that moves the "
            "yield surface in proportion to the plastic strain, and an initial residual stress of "
            "which only a limit of the energy is known. This energy divided by $k$ is its "
            "contribution to the damage bound.",
            "**Previously known:** Halphen and Nguyen showed that two histories of one such "
            "material approach each other in energy [@halphen1975]. Bree gave the regimes of a "
            "tube under pressure and cyclic heating [@bree1967], and Chen and Ponter compute the "
            "steady cycle for one known creep law, for use with R5 [@chenponter2005; "
            "@barbera2016]. The present results differ in that the creep law is arbitrary within a "
            "band, and in that a bound on damage is obtained.",
            "**Not covered:** hardening that saturates (the rule of Armstrong and Frederick), a "
            "yield stress that leaves its limits during cycling, fatigue damage, and an elastic or "
            "a hardening modulus that changes with time, for example with the temperature.",
        ),
        text(
            f"The yield stress used for the bulk material is {BULK_YIELD:.0f} MPa, a single value",
            "from one heat [@cakstins2020]. The scatter of the yield stress between heats was not",
            "investigated.",
        ),
    ]
