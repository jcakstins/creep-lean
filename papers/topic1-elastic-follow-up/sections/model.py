"""Section 3: the dwell model, exactly as the Lean definitions state it."""

from __future__ import annotations

import tabard as tb

import tables
from context import Context
from wording import text


def section(paper: Context) -> list:
    return [
        "## The dwell model {#sec:model}",
        text(
            "All quantities are scalars. For a multiaxial stress state they are read as von",
            "Mises equivalent stress and creep strain, with the modulus",
            "$overline(E) = (3 E)/(2 (1 + nu))$ in place of Young's modulus, as R5 does",
            "[@ainsworth2006]. @tbl:notation lists the symbols. Derivatives with respect to",
            "time are right derivatives, written $D^+$: every continuously differentiable",
            "solution has them, and the form admits creep laws with kinks.",
        ),
        tables.notation(),
        "### Relaxation with elastic follow-up",
        text(
            "During a dwell the creep strain rate is $dot(epsilon)_c = f(sigma)$. R5 ties it",
            "to the stress rate through the follow-up factor,",
            "$dot(epsilon)_c + (Z\\/E) dot(sigma) = 0$ [@ainsworth2006, Eq. 16], so that",
        ),
        tb.equation(
            "D^+ sigma(t) = -E/Z(t) f(sigma(t)), quad sigma(0) = sigma_0", label="eq:relax"
        ),
        text(
            "**Dwell.** Let $E > 0$ and let $Z$ be positive on $[0, T)$. A *dwell* of length $T$",
            "from the stress $sigma_0$ is a function $sigma$ that is continuous on $[0, T]$",
            "and satisfies @eq:relax at every $t in [0, T)$. The follow-up factor may vary",
            "with time, and nothing is assumed about the creep law $f$ beyond what each result",
            "states. The creep strain accumulated by time $t$ is",
            "$epsilon_c (t) = integral_0^t f(sigma(s)) dif s$. $Z = 1$ is relaxation at fixed",
            "strain, and a very large $Z$ holds the stress nearly constant.",
        ),
        "### Primary load",
        text(
            'A primary load sustains a stress $sigma_"ss"$ that cannot relax. Published',
            "accounts of R5 practice let only the creep rate in excess of the rate at that",
            "stress relax the stress [@bradford34; @bradfordholt2013]:",
        ),
        tb.equation(
            'D^+ sigma(t) = -E/Z_s (f(sigma(t)) - f(sigma_"ss")), quad '
            'sigma(0) = sigma_0 >= sigma_"ss"',
            label="eq:floor",
        ),
        text(
            "**Dwell with a primary load.** A dwell in the sense above for the creep law",
            '$f - f(sigma_"ss")$ and a constant factor $Z_s$. The creep strain and the damage',
            "use the full creep rate $f(sigma)$, forward creep included. $Z_s$ is the",
            "follow-up factor obtained after the steady-state creep strain has been subtracted",
            "from the accumulated creep strain, which Ainsworth and Kim describe as an",
            "alternative definition given in R5 and which “tends to remain constant with",
            "time” [@ainsworthkim2020]. The R5 and R6 newsletter describes the current",
            "revision in the same terms [@r5r6news56]. When the stress at the start of the",
            'dwell is below $sigma_"ss"$ the public accounts hold it constant for the whole',
            "dwell. That case is outside the model.",
        ),
        "### Strain hardening",
        text(
            "Assessments use a creep law that hardens: the rate $F(sigma, e)$ depends on the",
            "stress and on the creep strain $e$ accumulated so far. Let $epsilon(t)$ be the",
            "creep strain accumulated in the dwell and $epsilon_0$ the creep strain carried in",
            "from earlier dwells. With a constant follow-up factor the stress is",
            "$sigma = sigma_0 - (E\\/Z) epsilon$, and",
        ),
        tb.equation(
            "D^+ epsilon(t) = F(sigma_0 - E/Z epsilon(t), epsilon_0 + epsilon(t)), quad "
            "epsilon(0) = 0",
            label="eq:sh",
        ),
        text(
            "**Dwell with strain hardening.** A function $epsilon$ that is continuous on",
            "$[0, T]$, zero at $t = 0$, positive for $0 < t <= T$, and satisfies @eq:sh at",
            "every $t in (0, T)$. Setting $epsilon_0 = 0$ restarts primary creep at the start",
            "of the dwell, which one published assessment found conservative and closer to",
            "relaxation tests than carrying the strain over [@bradfordholt2013]. The initial",
            "rate is then infinite for a power-law primary term, which is why @eq:sh is asked",
            "for only after the start.",
        ),
        "### Creep damage",
        text("Creep damage is ductility exhaustion [@ainsworth2006, Eq. 38; @spindler2007]:"),
        tb.equation(
            "d_c = integral_0^T D(sigma(t)) dif t, quad "
            "D(sigma) = f(sigma) / (epsilon_f (f(sigma), sigma))",
            label="eq:damage",
        ),
        text(
            "$D$ is called the damage rate. The ductility $epsilon_f$ depends on the",
            "instantaneous creep strain rate and, in the stress-modified ductility exhaustion",
            "(SMDE) approach, on the stress [@spindler2007]. At one temperature the SMDE",
            "ductility between its shelves is",
        ),
        tb.equation("epsilon_f = C dot(epsilon)_c^(n_1) sigma^(-m_1)", label="eq:smde"),
        text(
            "with $n_1 > 0$ when the ductility rises with strain rate and $m_1 > 0$ when it",
            "falls with stress. Two bounded forms are used. The first clamps @eq:smde between",
            "a constant lower shelf $epsilon_L$ and a constant upper shelf $epsilon_U$. The",
            "second is the form that public notes quote from R5 [@bradford31],",
            "$epsilon_f = max(C dot(epsilon)_c^(n_1) sigma^(-m_1),",
            "min(epsilon_L, C_2 sigma^(-m_2)))$, with a lower branch that depends on stress and",
            "no upper shelf. R5 evaluates the ductility at the maximum principal stress and",
            "multiplies it by a multiaxial factor [@spindler2004]. Both are constant multiples",
            "when the stress state relaxes proportionally, and are then part of the constants.",
            "@sec:constraint takes up the case in which a mean stress does not relax.",
        ),
        "### What the results assume",
        text(
            "Every result has the form: if these functions are dwells, then a conclusion",
            "follows. The existence of a dwell is assumed, except for Norton creep, where the",
            "closed form is proved to be one. Uniqueness is proved. Results that need the creep",
            "law to be continuous, or the follow-up factor to be constant, say so.",
        ),
    ]
