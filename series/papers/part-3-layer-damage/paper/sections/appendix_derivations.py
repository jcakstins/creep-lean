"""Appendix C: derivations of the preliminary results."""

from __future__ import annotations

from paperkit import (
    Context,
    text,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix C. Derivations of the preliminary results {#app:derivations}",
        text(
            "The derivations of the five preliminary results of @sec:setting are given below.",
            "All five are also proved in Lean (Appendix B), with two exceptions. The last",
            f"sentence of {n.name('measured')} is derived here only. The last sentence of",
            f"{n.name('order')} is not proved. It rests on constructed numerical cases, in which",
            "the order is reversed at ductilities that differ by up to $1.96 a$.",
        ),
        text(
            f"*{n.name('slice-strain')}.* The second relation of @eq:model at time $t$ is",
            "$sigma_i (t) \\/ E_i + c_i (t) + m_i = epsilon (t)$, and at the start it is",
            "$sigma_i (0) \\/ E_i + m_i = epsilon (0)$, because $c_i (0) = 0$. The second is",
            "subtracted from the first. The strain $m_i$ is constant in the dwell and cancels.",
        ),
        text(
            f"*{n.name('measured')}.* The stress drop in {n.name('slice-strain')} is",
            "$sigma_i (0) - sigma_i (t) = (sigma_i (0) - sigma_i^*) - (sigma_i (t) - sigma_i^*)$.",
            "After division by $E_i$ the first bracket gives $q_i$, and the second is at most $a$",
            "in magnitude by @eq:part2. Hence $c_i (t) - (epsilon (t) - epsilon (0))$ differs from",
            "$q_i$ by at most $a$, and its magnitude is at most $abs(q_i) + a$.",
        ),
        text(
            f"*{n.name('order')}.* The creep strain of every slice is bounded [@cakstins2026b, Eq.",
            '5]: $q_i - q_"max" <= c_i (t) - dot(epsilon)^* t <= q_i - q_"min"$.',
            "The lower bound for slice $i$ and the upper bound for slice $j$ give",
            '$c_i - c_j >= (q_i - q_"max") - (q_j - q_"min") = (q_i - q_j) - a >= -2 a$,',
            "because two over-strains differ by at most $a$. If slice $j$ has reached unit",
            "damage, $c_j (t) >= d_j$. Hence $c_i (t) >= d_j - 2 a >= d_i$, and slice $i$ has also",
            "reached unit damage.",
        ),
        text(
            f"*{n.name('bar-steady')}.* Let the axial creep rate be $e$, the same at every",
            "radius, and $u(r)$ the radial velocity. The radial and hoop creep rates are $u'$",
            "and $u \\/ r$. Constant volume requires $u' + u \\/ r + e = 0$, that is $(r u)' =",
            "-e r$, so that $u = -e r \\/ 2 + c \\/ r$. The bar is solid, so the velocity is",
            "finite on the axis and $c = 0$. Both rates are then $-e \\/ 2$. By the Levy-Mises",
            "flow rule each creep rate is proportional to its deviatoric stress, with one",
            "positive factor at each radius. Equal creep rates therefore imply equal deviatoric",
            "stresses, and $sigma_r = sigma_theta$. By equilibrium, $dif sigma_r \\/ dif r =",
            "(sigma_theta - sigma_r) \\/ r = 0$, the stress $sigma_r$ is uniform, and it is zero",
            "at the free surface. Where the creep law is discontinuous, as at the edge of a",
            "uniform layer, $u$ and $sigma_r$ are continuous, so that neither constant changes",
            "there. Conversely, in uniaxial tension the flow rule gives a lateral creep rate of",
            "$-e \\/ 2$, so that uniaxial tension has these rates and satisfies equilibrium and",
            "the condition at the free surface: it is the steady state.",
        ),
        text(
            f"*{n.name('thin-layer')}.* Layer and core have the same modulus $E$ and",
            "Poisson's ratio $nu$. The core is in uniaxial tension $sigma_B$ with an axial",
            "inelastic strain $e_B$; the layer has the axial inelastic strain $e_L$. Each is",
            "accompanied by a lateral contraction of one half. This is the condition of the",
            "statement: the flow rule gives it for flow in uniaxial tension, but not after the",
            "layer has crept under a hoop stress. The layer is thin, so that its radial stress is",
            "zero and it has the axial and the hoop strain of the core. Equality of the axial",
            "strains gives $(sigma_z - nu sigma_theta) \\/ E + e_L = sigma_B \\/ E + e_B$, and",
            "equality of the hoop strains gives $(sigma_theta - nu sigma_z) \\/ E - e_L \\/ 2 =",
            "-nu sigma_B \\/ E - e_B \\/ 2$. The sum of the first and twice the second eliminates",
            "the inelastic strains:",
            "$(2 - nu) sigma_theta + (1 - 2 nu) sigma_z = (1 - 2 nu) sigma_B$, which is the",
            "statement. For $nu = 0.3$ the factor is $0.4 \\/ 1.7 = 4 \\/ 17$.",
        ),
    ]
