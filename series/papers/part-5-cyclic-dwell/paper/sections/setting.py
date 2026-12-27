"""Section 2: the model, and the two known rules for one material."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    KIT,
    Context,
    proof,
    text,
)

import schematic


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## The model {#sec:model}",
        text(
            "The section is cut into slices that share one total strain $epsilon$, as in",
            "Part II. Slice $i$ has area fraction $phi_i$, modulus $E_i$, stress $sigma_i$",
            "and creep strain $epsilon^c_i$, which is continuous in time, and creeps at the",
            "rate $f_i (sigma_i)$ that its own law gives. The mean stress is $S = sum_i phi_i",
            "sigma_i$ and the mean modulus $overline(E) = sum_i phi_i E_i$. A carburised layer is",
            "a set of slices that are harder and creep more slowly than the bulk (@fig:setup).",
        ),
        tb.figure(
            schematic.setup(paper.results["loops"], KIT),
            caption=schematic.caption(paper.results["loops"]),
            label="fig:setup",
        ),
        text(
            "*The dwell.* The section, of length $L$ and area $a$, is in series with an",
            "elastic structure of compliance $C$, and the ends of the two are held. The force",
            "is $a S$, so $L epsilon + C a S$ does not change. As the mean stress relaxes, the",
            "structure feeds strain into the section:",
        ),
        tb.equation(
            "epsilon (t) - epsilon (0) = (Z - 1) (S_0 - S(t)) / overline(E)",
            label="eq:follow",
        ),
        text(
            "Here $S_0$ is the mean stress at the start of the dwell, and",
            "$Z = 1 + C a overline(E) \\/ L$ is the elastic follow-up factor. It is",
            "never below one. $Z = 1$, a rigid structure, is a strain-controlled dwell, and a",
            "large $Z$ approaches a constant load. For a homogeneous section @eq:follow is the",
            "usual definition of $Z$, as in Part I [@cakstins2026].",
        ),
        text(
            "*The cycle.* For the cycle each slice is elastic and perfectly plastic, with a",
            "yield stress $sigma_y$ of its own, and the strain is cycled through a range $Delta",
            "epsilon$ with a dwell at the top. At first the section is free of stress, at the",
            "lowest strain of the cycle. The elastic stress range of a slice is $R = E Delta",
            "epsilon$, with the modulus $E$ of that slice. The yield stress of the bulk is",
            "$sigma_(y B)$ and its yield strain is $epsilon_(y B)$, its yield stress over its",
            "modulus; the figures give stresses and strains as multiples of these. With",
            "follow-up the strain of the section also grows in the dwell. We assume that the",
            "unloading takes this growth back as well, so that every dwell starts at the same",
            "strain of the section, and $Delta epsilon$ is the range on loading. Apart from",
            "@tbl:followup, Sections 3 and 4 are about one dwell and use plasticity only where",
            "they say that a slice yields. Two rules for one material are needed. Both are",
            "known, and Lean proves them here from the laws of perfect plasticity: the stress",
            "changes by the modulus times the elastic strain, stays within the yield stress, and",
            "plastic strain grows only at yield. A strain step that does not turn back then",
            "takes the stress to its elastic trial value, held between $-sigma_y$ and $sigma_y$.",
            "Unloading from the end of a dwell, $sigma_0 - rho$, through $R$ under strain",
            "control gives $max(sigma_0 - rho - R, -sigma_y)$. Reloading adds $R$ and is held at",
            "$sigma_y$, so the next dwell starts at",
        ),
        tb.equation(
            'sigma_0^+ = cases(sigma_y & "if" 2 sigma_y <= R, '
            'max(sigma_0 - rho, R - sigma_y) & "if" 2 sigma_y >= R)',
            label="eq:map",
        ),
        n.line(
            "return-map",
            """Let a slice start a dwell at the stress $sigma_0$ and relax by $rho >= 0$ in
            it. After unloading and reloading through the strain range under strain control, the
            next dwell starts at $sigma_0^+$ of @eq:map. With elastic follow-up, if the unloading
            also takes back the strain by which the section grew in the dwell, @eq:map holds with
            $E$ times the inelastic strain of the slice in the dwell in place of $rho$. For one
            material under strain control, the two values that the dwell does not enter,
            $sigma_y$ and $R - sigma_y$, are the simple estimates of the start-of-dwell stress
            outside and inside shakedown [@bradfordnotes].""",
        ),
        proof(
            "The two steps above give $min(max(sigma_0 - rho, R - sigma_y), sigma_y)$. If",
            "$2 sigma_y <= R$, then $R - sigma_y >= sigma_y$, and this is $sigma_y$. If",
            "$2 sigma_y >= R$, neither $sigma_0 - rho$ nor $R - sigma_y$ is above $sigma_y$, and",
            "the larger of the two is left. With follow-up let the strain grow by $g$ in the",
            "dwell. The unloading is then larger by $g$, which takes a further $E g$ off the",
            "trial stress. The stress drop and $E g$ together are $E$ times the inelastic strain",
            "of the slice in the dwell.",
        ),
        n.line(
            "once",
            """Under strain control, let the stress of a slice with $sigma_y >= R$ stay tensile
            in its dwells. The slice does not yield on unloading, so each dwell starts where the
            last one ended, and the stress drops of any number of dwells add up to at most the
            first start-of-dwell stress. The creep strains are the drops over the modulus, so
            their total is at most one elastic strain. This is the known behaviour of an elastic
            cycle [@bradfordnotes].""",
        ),
        proof(
            "Unloading ends at $sigma_0 - rho - R >= -R >= -sigma_y$, so the slice does not yield.",
            "In @eq:map $R - sigma_y <= 0 <= sigma_0 - rho$, so the next dwell starts at",
            "$sigma_0 - rho$. The drops of a row of dwells then add up to the first start less the",
            "last end, which is not negative. In a dwell under strain control the total strain",
            "stays the same, so the creep strain is the drop over the modulus.",
        ),
    ]
