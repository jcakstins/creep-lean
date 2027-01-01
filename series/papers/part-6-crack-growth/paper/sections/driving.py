"""Section 3, third part: the driving length, by finite elements where no closed form is known."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, percent_less, percent_more, proof, sig, text

import figures
from facts import facts, no_more


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    top = f.results["exponent"]
    reference = f.cracks["reference_factor"]
    low = f.single(top) / reference
    wider = f.cracks["wider_model"] / f.single(top)
    half, three_quarters = f.shielding(0.5), f.shielding(0.75)
    near, far = half
    assert half[near] > 1 > half[far], "the text says that C* increases, and then decreases"
    # The constants of @eq:limits are written out there
    assert (f"{reference:.2f}", f.cracks["exponent_power"]) == ("3.95", 0.46)
    return [
        "### Driving length {#sec:driving}",
        text(
            "The growth function requires the driving length $R(a)$. It is given in @fig:driving",
            "for a single crack and for an array of equal cracks.",
        ),
        text(
            "**Single shallow crack.** The driving length is proportional to the depth, and the",
            "factor of proportionality increases with the creep exponent (@fig:driving a). For $n",
            f"= {top:g}$ it is {sig(f.single(top), 3)}, which is {sig(low, 2)} times the elastic",
            "value $(K \\/ sigma)^2 \\/ a$ that the reference stress estimate uses with the remote",
            f"stress. The growth rate is then {sig(low**f.q, 2)} times higher.",
        ),
        text(
            "**Array of equal cracks.** Closely spaced cracks unload the material between them.",
            "Let every crack of an array with the spacing $s$ grow by $dif a$. A strip of volume",
            "$s dif a$ per unit thickness then passes from the full stress to zero stress. By the",
            "energy argument of [@rice1968] for a cracked strip, $C^*$ is the energy rate released",
            "by this strip. Per unit volume it is $n \\/ (n + 1)$ times $sigma dot(epsilon)$",
            f"({n.name('closed')}). The driving length of deep cracks is therefore a fraction of",
            "the spacing and independent of the depth:",
        ),
        tb.equation(
            "R approx min(3.95 n^0.46 a, quad n / (n + 1) s)",
            label="eq:limits",
        ),
        text(
            "The first term is a fit to the finite element results, within 1 % for $n$ from 1 to",
            f"12. A model of twice the height and width gives {sig(100 * (1 - wider), 2)} % less",
            f"at $n = {top:g}$. At this exponent the second term agrees with the finite element",
            "results to 0.3 % when $s <= 2 a$, and the spacing governs $C^*$ once $s$ is less than",
            "about $8 a$. Between the two limits @eq:limits is too high, and most where they",
            f"intersect. For $n = 1$ and $n = {top:g}$ this is at most",
            f"{percent_more(f.largest_miss())} % (@fig:driving b), which is conservative by",
            f"{n.name('materials')}.",
        ),
        tb.figure(
            figures.driving(f),
            caption=(
                "Driving length of surface cracks in uniform material. (a) Single shallow crack, "
                "as a function of the creep exponent. (b) Array of equal cracks, as a function of "
                "the relative spacing. The two limits are those of @eq:limits."
            ),
            label="fig:driving",
        ),
        n.statement(
            "error",
            f"""Let a crack grow as in {n.name("separation")}. Let an estimate of the driving
            length be positive and continuous but for steps, and within the factor $c$ of the
            actual one at every depth, up or down. With the same ductility and constants of the
            growth law, the growth load to reach a given depth is then within the factor $c^q$
            of the actual one.""",
        ),
        proof(
            "By @eq:growth $1 \\/ g$ is proportional to $R^(-q)$. Substitution into @eq:balance",
            "gives the result.",
        ),
        text(
            "**Interpretation.** This limits the effect of the errors of the finite element",
            "results and of @eq:limits. An error of 1 % in $R$ changes the life by about",
            f"{sig(1.01**f.q * 100 - 100, 1)} %. Between its two limits @eq:limits gives a life",
            f"that is too short by a factor of at most {no_more(f.largest_miss() ** f.q, 3)}, for",
            f"$n = 1$ and $n = {top:g}$ at the spacings computed.",
        ),
        tb.equation(
            "a^(1 - q) = a_0^(1 - q) + (1 - q) c Lambda quad (R prop a), quad quad "
            'a = a_0 + c Lambda quad (R " constant")',
            label="eq:depths",
        ),
        n.statement(
            "closed",
            f"""Let a crack grow as in {n.name("separation")} from a depth $a_0 > 0$ in uniform
            material, with $q < 1$. If $R$ is proportional to $a$ from $a_0$ on, so that $g = c
            a^q$, the depth is the first form of @eq:depths. If $R$ is constant from $a_0$ on,
            so that $g = c$, it is the second form. Where one form follows the other, $a_0$ and
            $Lambda$ are counted from the start of the respective interval. In power-law creep
            with the exponent $n > 0$ the energy rate per unit volume behind the second term of
            @eq:limits is $integral_0^dot(epsilon) sigma (r) dif r = n \\/ (n + 1) sigma
            dot(epsilon)$.""",
        ),
        proof(
            "The two forms follow from the integral on the left-hand side of @eq:balance. For the",
            "energy, the stress varies as the rate to the power $1 \\/ n$.",
        ),
        text(
            f"**Interpretation.** The two limits differ in their character. With $q = {f.q:g}$",
            "the depth of a single crack that is shallow relative to the wall tends to the power",
            f"{sig(1 / (1 - f.q), 2)} of the growth load: growth is slow at first and then",
            "accelerates strongly. Once it is deep relative to the spacing, a crack in an array",
            "grows linearly with the growth load. The crack spacing therefore determines whether",
            "growth accelerates.",
        ),
        text(
            "**Unequal cracks.** The shielding effect decreases when neighbouring cracks lag",
            f"behind. It was computed for arrays with two alternating depths, for $n = {top:g}$",
            f"and distances between neighbours of {near:g} and {far:g} times the depth of the",
            "deeper crack. A neighbouring crack of three quarters of this depth lowers the $C^*$",
            f"of the deeper crack by {percent_less(three_quarters[near])} and",
            f"{percent_less(three_quarters[far])} %. One of half the depth increases it by",
            f"{percent_more(half[near])} % at the smaller distance and lowers it by",
            f"{percent_less(half[far])} % at the larger one.",
        ),
    ]
