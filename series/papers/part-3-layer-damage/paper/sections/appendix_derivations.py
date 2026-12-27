"""Appendix C: the steps behind the statements of the setting that the text gives in a line."""

from __future__ import annotations

from paperkit import (
    Context,
    text,
)


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix C. Derivations for the setting {#app:derivations}",
        text(
            "The statements of @sec:setting are given there in a line each. The steps are",
            "below. All five are also proved in Lean (Appendix B).",
        ),
        text(
            f"*{n.name('order')}.* Part II [@cakstins2026b, Eq. 5] bounds the creep strain of",
            'every slice: $q_i - q_"max" <= c_i (t) - dot(epsilon)^* t <= q_i - q_"min"$.',
            "Take the lower bound for slice $i$ and the upper bound for slice $j$:",
            '$c_i - c_j >= (q_i - q_"max") - (q_j - q_"min") = (q_i - q_j) - a >= -2 a$,',
            "because two over-strains differ by at most $a$. If slice $j$ has reached unit",
            "damage, $c_j (t) >= d_j$, so $c_i (t) >= d_j - 2 a >= d_i$ and slice $i$ has",
            "reached it too.",
        ),
        text(
            f"*{n.name('bar-steady')}.* Let the axial creep rate be $e$, the same at every",
            "radius, and $u(r)$ the radial velocity. The radial and hoop creep rates are",
            "$u'$ and $u \\/ r$. No change of volume means $u' + u \\/ r + e = 0$, that is",
            "$(r u)' = -e r$, so $u = -e r \\/ 2 + c \\/ r$. The bar is solid, so the velocity",
            "is finite on the axis and $c = 0$. Both rates are then $-e \\/ 2$. By the flow",
            "rule equal creep rates mean equal deviatoric stresses, so",
            "$sigma_r = sigma_theta$. Equilibrium,",
            "$dif sigma_r \\/ dif r = (sigma_theta - sigma_r) \\/ r = 0$, makes $sigma_r$",
            "uniform, and it is zero at the free surface. Where the creep law jumps, as at the",
            "edge of a uniform layer, $u$ and $sigma_r$ are continuous, so neither constant",
            "changes there. Conversely, uniaxial tension creeps",
            "sideways at half its axial rate by the flow rule, so it has these rates, and it",
            "meets equilibrium and the free surface: it is the steady state.",
        ),
        text(
            f"*{n.name('thin-layer')}.* Layer and core have the same modulus $E$ and",
            "Poisson's ratio $nu$. The core is in uniaxial tension $sigma_B$ with an axial",
            "inelastic strain $e_B$; the layer has the axial inelastic strain $e_L$. Each has",
            "come with a sideways contraction of one half. That is the condition of the",
            "statement: the flow rule gives it for flow in uniaxial tension, and no longer once",
            "the layer creeps under a hoop stress. The layer is",
            "thin, so its radial stress is zero and it takes the axial and the hoop strain",
            "of the core. Equal axial strains:",
            "$(sigma_z - nu sigma_theta) \\/ E + e_L = sigma_B \\/ E + e_B$. Equal hoop",
            "strains: $(sigma_theta - nu sigma_z) \\/ E - e_L \\/ 2 = -nu sigma_B \\/ E -",
            "e_B \\/ 2$. Adding twice the second to the first removes the inelastic strains:",
            "$(2 - nu) sigma_theta + (1 - 2 nu) sigma_z = (1 - 2 nu) sigma_B$, which is the",
            "statement. For $nu = 0.3$ the factor is $0.4 \\/ 1.7 = 4 \\/ 17$.",
        ),
    ]
