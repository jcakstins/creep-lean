"""Section 2: the formulation, and the two known results for a single material."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    KIT,
    Context,
    proof,
    text,
)

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Formulation {#sec:model}",
        text(
            "@tbl:symbols lists the symbols. Those used within a single result or proof are",
            "defined there.",
        ),
        tables.symbols(n),
        "### Layered section",
        text(
            "The section is divided into *slices* that share one total strain $epsilon$, as the",
            "parallel bars of [@cakstins2026b]. Slice $i$ has area fraction $phi_i$, modulus",
            "$E_i$, stress $sigma_i$ and creep strain $epsilon^c_i$, which is continuous in time,",
            "and creeps at the rate $f_i (sigma_i)$ given by its own creep law. The mean stress is",
            "$S = sum_i phi_i sigma_i$ and the mean modulus $overline(E) = sum_i phi_i E_i$. A",
            "carburised layer is represented by slices with a higher yield stress and a lower",
            "creep rate at equal stress than the bulk (@fig:setup). The properties do not change",
            "with time, so that the layer is fully formed before the first cycle.",
        ),
        tb.figure(
            schematic.setup(paper.results["loops"], KIT),
            caption=schematic.caption(paper.results["loops"]),
            label="fig:setup",
            place="top",
        ),
        "### Elastic follow-up in the dwell",
        text(
            "The section, of length $L$ and area $a$, is in series with an elastic structure of",
            "compliance $C$, and the ends of the assembly are held during the dwell. The force is",
            "$a S$, so that $L epsilon + C a S$ is constant. As the mean stress relaxes, the",
            "structure imposes additional strain on the section:",
        ),
        tb.equation(
            "epsilon (t) - epsilon (0) = (Z - 1) (S_0 - S(t)) / overline(E)",
            label="eq:follow",
        ),
        text(
            "Here $t$ is the time from the start of the dwell, $S_0$ is the mean stress at the",
            "start of the dwell, and $Z = 1 + C a overline(E) \\/ L$ is the elastic follow-up",
            "factor, which is not less than one. A rigid structure gives $Z = 1$, a",
            "strain-controlled dwell, and a large $Z$ approaches a constant load. For a",
            "homogeneous section @eq:follow is the usual definition of $Z$ [@cakstins2026].",
        ),
        "### Strain cycle",
        text(
            "In the cycle each slice is elastic-perfectly plastic with an individual yield stress",
            "$sigma_y$, and the strain is cycled through a range $Delta epsilon$ with a dwell at",
            "the maximum strain. The section is initially free of stress, at the minimum strain of",
            "the cycle. The elastic stress range of a slice is $R = E Delta epsilon$, with the",
            "modulus $E$ of that slice. The yield stress of the bulk is $sigma_(y B)$, and its",
            "yield strain $epsilon_(y B)$ is its yield stress divided by its modulus. Stresses and",
            "strains in the figures are normalised by these two quantities.",
        ),
        text(
            "With elastic follow-up the strain of the section also increases during the dwell. It",
            "is assumed that the unloading reverses this increase, so that every dwell starts at",
            "the same strain of the section, and $Delta epsilon$ is the range on loading. Except",
            "for @tbl:followup, @sec:dwell and @sec:compare concern a single dwell and involve",
            "plasticity only where yielding of a slice is stated.",
        ),
        "### Start-of-dwell stress of a single material",
        text(
            "Two results for a single material are required. Both are known, and they are proved",
            "here in Lean from the laws of perfect plasticity: the stress changes by the modulus",
            "times the change of the elastic strain, stays within the yield stress, and plastic",
            "strain develops only at yield. After a monotonic strain step the stress is then the",
            "elastic trial stress, limited to the interval from $-sigma_y$ to $sigma_y$. A dwell",
            "that starts at the stress $sigma_0$ and relaxes it by $rho$ ends at $sigma_0 - rho$.",
            "Unloading from there through $R$ under strain control gives $max(sigma_0 - rho - R,",
            "-sigma_y)$. Reloading adds $R$, with the limit $sigma_y$, so that the next dwell",
            "starts at",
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
            also reverses the increase of the strain of the section in the dwell, @eq:map holds with
            $E$ times the inelastic strain of the slice in the dwell in place of $rho$. For a single
            material under strain control, the two values that do not depend on the dwell,
            $sigma_y$ and $R - sigma_y$, are the simple estimates of the start-of-dwell stress
            outside and inside shakedown [@bradfordnotes].""",
        ),
        proof(
            "The two steps above give $min(max(sigma_0 - rho, R - sigma_y), sigma_y)$. If",
            "$2 sigma_y <= R$, then $R - sigma_y >= sigma_y$, and the result is $sigma_y$. If",
            "$2 sigma_y >= R$, neither $sigma_0 - rho$ nor $R - sigma_y$ exceeds $sigma_y$, and",
            "the larger of the two remains. With follow-up let the strain increase by $g$ in the",
            "dwell. The unloading is then larger by $g$, which reduces the trial stress by a",
            "further $E g$. The sum of the stress drop and $E g$ is $E$ times the inelastic strain",
            "of the slice in the dwell.",
        ),
        n.line(
            "once",
            """Under strain control, let the stress of a slice with $sigma_y >= R$ stay tensile
            in its dwells. The slice does not yield on unloading, so that each dwell starts at the
            stress at which the preceding one ended, and the stress drops of any number of dwells
            add up to at most the first start-of-dwell stress. The creep strains are the stress
            drops divided by the modulus, so that their total is at most the elastic strain at the
            start of the first dwell. This is the known behaviour of an elastic cycle
            [@bradfordnotes].""",
        ),
        proof(
            "Unloading ends at $sigma_0 - rho - R >= -R >= -sigma_y$, so the slice does not yield.",
            "In @eq:map $R - sigma_y <= 0 <= sigma_0 - rho$, so the next dwell starts at",
            "$sigma_0 - rho$. The stress drops of consecutive dwells then add up to the first",
            "start-of-dwell stress less the last end-of-dwell stress, which is not negative. In a",
            "dwell under strain control the total strain is constant, so the creep strain is the",
            "stress drop divided by the modulus.",
        ),
    ]
