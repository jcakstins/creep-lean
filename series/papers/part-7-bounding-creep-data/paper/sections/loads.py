"""Section 6: loads that come and go, and stresses that no load balances."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, closing, proof, sig, text

import figures
import tables
from facts import facts, percent, span
from part7.carburised import BULK_YIELD


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    dead, held = (f.dwell_spread[name] for name in ("dead load", "Z = 1"))
    known, unknown = f.heated_plates
    low, high = f.relaxation_spread
    return [
        "## Real loads: start-ups, shut-downs and locked-in stress {#sec:loads}",
        text(
            "A boiler does not carry one steady load. It starts, runs for about 10 000 hours and",
            "stops [@cakstins2020]. Its stresses are of two kinds. The *pressure* is a load, and",
            "creep cannot take it away. The stress of a *temperature difference* and the *residual",
            "stress of a weld* balance themselves. No load needs them, and creep relaxes them. We",
            "call them locked in; the design codes call them secondary.",
        ),
        text(
            f"{n.name('yield')} covers both kinds, in any order in time. This section shows what",
            "is special about steady loads and about locked-in stresses. The results follow from",
            "the same balance of energy, and they are simple enough to use by hand.",
        ),
        "### A steady load",
        n.statement(
            "steady",
            """Let the load and the temperatures be steady from a time $0$ on, when the metal has
            the stress $sigma_0$ and the plastic strain $p_0$. Let $s$ be *any* stress that
            balances the load and stays within the yield surface of the metal before it hardened.
            Let $Gamma(s)$ be the gap of the stress $s$ at the creep rate zero, summed over the
            body, and let $cal(H)_0 = 1\\/2 integral_Omega H thin p_0 : p_0 dif V$ be the energy
            that hardening has stored. Then for every material in the band and every $k > 0$""",
            "$display(D_w (T) <= (T thin Gamma(s) + cal(W)(sigma_0 - s) + cal(H)_0) / k .)$",
        ),
        proof(
            "Take a trial that keeps the stress $s$, does not creep and does not flow. It is",
            "allowed, because $s$ balances the load at every instant and the shape of the body",
            f"does not change. Its gap is the same at every instant. Use {n.name('yield')}.",
        ),
        text(
            "No creep run is needed, only a stress that balances the load. It can be the elastic",
            "stress, that of steady creep, or that of plastic collapse. Martin, Leckie and Ponter",
            "found bounds of this kind for one known creep law [@martin1966; @leckiemartin1967;",
            "@ponter1974]. Here the law is only known to lie in a band. The first term grows with",
            "time and the second does not. So the start-up is paid for once.",
        ),
        "### A stress that no load balances",
        n.statement(
            "locked-in",
            """No load acts. The metal starts from the locked-in stress $sigma_0$, creeps, and may
            yield and harden. Let $cal(U)_0 = cal(W)(sigma_0) + cal(H)_0$ be the energy that it
            stores at the start.""",
            """(a) Whatever the creep law is, from point to point and in time, the work of the
            stress on the creep is never more than this energy,""",
            "$display(integral_0^T integral_Omega sigma : dot(c) dif V dif t <= cal(U)_0 .)$",
            """(b) Let the fastest creep rate at a von Mises stress $S$ be $h(S)$. Then the mean
            creep strain of a region of the volume $V_0$ is at most""",
            '$display(cal(U)_0 / (S thin V_0) + T thin h(S) quad "for every" S > 0 .)$',
        ),
        proof(
            f"(a) The stress $s = 0$ balances no load. Use {n.name('steady')} with it. The gap of",
            "the stress zero is $-sigma : dot(c)$ plus the harm, and with the harm $sigma :",
            "dot(c)$ and $k = 1$ it is zero.",
            end=False,
        ),
        closing(
            "(b) Where the stress is above $S$, the creep strain does at least the work $S$ for",
            "each unit, and (a) limits that work. Where it is below $S$, the creep rate is at most",
            "$h(S)$.",
        ),
        text(
            "Part (a) needs no band and no data at all. It is the reason why a locked-in stress is",
            "less dangerous than a load of the same size: *it can only spend what it has stored*.",
            "Part (b) turns it into a creep strain. The energy $cal(U)_0$ is that of the",
            "whole body, not of the region. If the region is small and the rest of the body is",
            "large and elastic, the rest feeds the region, and its creep strain can be many times",
            "$sigma_0 \\/ E$. This is *elastic follow-up*. R5 describes it with the factor $Z$ of",
            "@eq:relaxation, which has to be estimated. Here it is an energy, which one elastic",
            "run gives.",
        ),
        n.statement(
            "faster",
            """Under steady loads and temperatures, let a second metal creep $lambda$ times as fast
            as the first at every stress, and let both start from the same state. Then the second
            is at the time $t$ in the state that the first reaches at the time $lambda t$, also if
            they yield.""",
        ),
        text(
            "So *one* run that is long enough holds the answer for every creep rate that is off by",
            "the same factor everywhere. The slope of its damage curve gives the sensitivity: if",
            "the metal creeps one per cent faster, the damage at the time $T$ grows by $T",
            "dot(D)(T) \\/ D(T)$ per cent. Under a dead load this is 1 in steady creep. Where the",
            "stress relaxes it is less, and it goes to zero.",
        ),
        "### How much the scatter matters in a dwell",
        text(
            "@fig:dwell shows the consequence for a dwell of 10 000 hours. Under a dead load the",
            f"fastest metal creeps {sig(dead, 2)} times as much as the slowest, at any stress.",
            f"From 200 MPa at a fixed length ($Z = 1$) it creeps only {sig(held, 3)} times as",
            "much. The faster metal loses its stress sooner, and so slows itself down.",
        ),
        text(
            "*The tests show the same.* In the creep tests of the steel X20Cr13, under constant",
            "load, the fastest rate of the band is",
            f"{sig(f.relaxation['factor of the band'] ** 2, 2)} times the slowest. In the 15 runs",
            "of that steel at a fixed length the same band allows creep strains that differ only",
            f"by a factor of {sig(low, 2)} to {sig(high, 2)}. The measured stresses lie in these",
            "limits but for a few readings (@sec:relaxation).",
        ),
        tb.figure(
            figures.one_dwell(f),
            caption=(
                "One dwell of a bar of Type 316H steel at 550 °C with the creep law of the thesis "
                "and creep rates within a factor of 2 either way. The stress is the same "
                "throughout the bar, so its size does not matter. (a) The three supports. The "
                "spring makes the stress fall by $E \\/ Z$ for each unit of creep strain. (b) The "
                "creep strain from 200 MPa. Shaded: from the slowest to the fastest metal. (c) "
                "The creep strain of the fastest metal over that of the slowest after 10 000 "
                "hours, against the stress at the start."
            ),
            label="fig:dwell",
        ),
        text(
            "This ranks the data. For a load the creep rate matters in full. For a locked-in",
            "stress the creep rate matters little, and what counts is the stress at the start of",
            "the dwell, the stiffness of what surrounds the point, and the ductility. The scatter",
            "of the *ductility* is not reduced by anything here. It goes straight into the damage.",
        ),
        "### A wall that is heated and cooled {#sec:cycles}",
        text(
            "How close is the bound if the metal yields in every cycle? Take a wall of one metal,",
            "in six slices, that may stretch and not bend. One side is heated and cooled three",
            "times. The thermal stress is 1.6 times the yield stress, so the faces yield at each",
            "start-up and creep in each dwell, with $n = 5$. The question is the creep strain of",
            "the cold face, which is pulled. @tbl:plate gives it in units of the middle run.",
        ),
        tables.heated_plate(f),
        text(
            f"*If the yield stress is known*, the bound is {span(known)} % above a material that",
            "exists. *A yield stress that is only known within limits is expensive.* The trial",
            "has to pay for the plastic flow of every metal between them. With 5 % between the",
            f"lowest and the highest yield stress the bound is {percent(unknown[0.05])} % above",
            f"the worst material found, and with 25 % it is {percent(unknown[0.25])} % above it.",
            "This is a weakness of the bound: a small doubt about the yield stress costs more",
            "than it does to the wall.",
        ),
        "### What this covers, and what it does not",
        bullets(
            "**Covered:** any history of loads and temperatures, plastic flow in every cycle, "
            "hardening that moves the yield surface in proportion to the plastic strain, a "
            "residual stress at the start that nobody knows (at the price of its energy over $k$).",
            "**Known before:** Halphen and Nguyen showed that two histories of one such metal come "
            "closer to each other in energy [@halphen1975]. Bree gave the regimes of a tube under "
            "pressure and cyclic heating [@bree1967], and Chen and Ponter compute the steady cycle "
            "for one known creep law, for use with R5 [@chenponter2005; @barbera2016]. New here is "
            "that the creep law is open within a band, and that the result is a bound on damage.",
            "**Not covered:** hardening that saturates (the rule of Armstrong and Frederick), a "
            "yield stress that leaves its limits as the cycles go on, fatigue "
            "damage, and an elastic modulus that changes while the load is on.",
        ),
        text(
            f"The metal of the thesis has a yield stress of {BULK_YIELD:.0f} MPa, as a single",
            "value from one heat. The scatter of the yield stress between heats was not studied",
            "here.",
        ),
    ]
