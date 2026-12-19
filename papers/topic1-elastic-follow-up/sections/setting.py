"""Section 2: the setting. What is known, the dwell model exactly as the Lean definitions
state it, and the supporting results in brief.

The supporting results are the rules that assessments already rely on, written as exact
statements, and two short consequences. Here each gets its number, what it says and where it
is proved; the full statements, the proofs and the remarks are in Appendix A
(sections/appendix_proofs.py). Quotations are from the published sources cited.
"""

from __future__ import annotations

import tabard as tb

import tables
from context import Context
from wording import text


def section(paper: Context) -> list:
    return [
        "## Setting: the model and what is known {#sec:model}",
        *_background(),
        *_model(),
        *_supporting(paper),
    ]


def _background() -> list:
    return [
        "### Ductility exhaustion, elastic follow-up and creep-rate scatter {#sec:background}",
        text(
            "R5 Volume 2/3 takes the creep damage of a dwell to be the integral of the creep",
            "strain rate divided by the creep ductility at that rate [@ainsworth2006]. The",
            "ductility falls as the strain rate falls, from an upper shelf at high rates",
            "through a transition region to a lower shelf at low rates [@spindler2006], and",
            "in Spindler's stress-modified ductility exhaustion (SMDE) method it depends on",
            "stress as well [@spindler2007]. For one cast of Type 316H the published constants",
            "are a rate exponent $n_1 = 0.84$, set from theory and not fitted, and a stress",
            "exponent $m_1 = 4.3$ [@spindler2006]. The constants used in assessments are in",
            "the R66 handbook, which is not public. Public tutorial notes quote the form that",
            "R5 uses for plant assessments, with a lower shelf and a second branch that",
            "depends on stress [@bradford31], and R5 multiplies the uniaxial ductility by a",
            "factor for the stress state [@spindler2004].",
        ),
        text(
            "The idea of elastic follow-up is usually traced to Robinson's work on steam",
            "piping [@robinson1955], and Boyle and Nakamura survey its theory",
            "[@boylenakamura1987]. R5 offers three ways to choose $Z$ [@ainsworth2006]. The",
            "first is to neglect relaxation, which “is equivalent to taking Z as ∞ and results",
            "in a conservative estimate of creep damage in any situation”. The second applies",
            "to cycles that are nearly isothermal with small primary loads, where the factor",
            "“may be conservatively bounded by the value Z = 3”. The third is an inelastic",
            "computation, with the remark that “it is conservative to overestimate Z”. With a",
            "primary load the factor is defined after the steady-state creep strain has been",
            "subtracted [@ainsworthkim2020; @r5r6news56]. A published probabilistic assessment",
            "of boiler components uses the same relaxation equation and restarts primary",
            "creep at each dwell [@bradfordholt2013]. Relaxation with a controlled follow-up",
            "factor has been measured on Type 316H: at 550 °C with factors between 1 and 23",
            "[@wang2018], and in creep-fatigue tests at 815 °C with factors of 1, 6 and 12",
            "[@wangornl2019]. @sec:experiments compares the model with both.",
        ),
        text(
            "Creep rates scatter. One study of Type 316H found secondary rates that differ by",
            "a factor of 11 between tests at nearly the same stress [@wang2016], and another",
            "reports a factor of two between tests under identical conditions [@wang2018].",
            "Probabilistic assessments treat the creep rate as a random variable with a",
            "scatter of 0.38 in the logarithm to base 10 [@zentuti2020; @chavoshi2021].",
            "Whether fast or slow creep is the bounding case for",
            "a relaxation dwell is not obvious. The review of R5 notes a trade-off of this kind",
            "for yield stress, where a lower-bound value “will maximise the strain range” but",
            "“may minimise the stress at the start of the dwell” and hence the creep damage",
            "[@ainsworth2006]. No published statement of which creep rate gives the most",
            "damage in a dwell was found.",
        ),
        text(
            "A proof assistant is a program that checks a proof, step by step, against a small",
            "set of axioms. Lean has been used in this way for results in chemical physics",
            "[@bobbin2024]. The mathematics needed here is classical:",
            "comparison theorems for ordinary differential equations [@walter1998] and",
            "calculus in one variable. What the proof assistant adds is certainty about the",
            "hypotheses. A statement that Lean accepts uses exactly the assumptions written",
            "in it, which matters for a procedure whose rules are quoted with phrases such as",
            "“in any situation”. No formalisation of a high-temperature assessment procedure",
            "was found in the literature reviewed, and no proof that the creep damage of a",
            "dwell is monotone in the follow-up factor when the ductility depends on strain",
            "rate and stress.",
        ),
    ]


def _model() -> list:
    return [
        "### The dwell model",
        text(
            "All quantities are scalars. For a multiaxial stress state they are read as von",
            "Mises equivalent stress and creep strain, with the modulus",
            "$overline(E) = (3 E)/(2 (1 + nu))$ in place of Young's modulus, as R5 does",
            "[@ainsworth2006]. @tbl:notation lists the symbols. Derivatives with respect to",
            "time are right derivatives, written $D^+$: every continuously differentiable",
            "solution has them, and the form admits creep laws with kinks.",
        ),
        tables.notation(),
        text(
            "**Relaxation with elastic follow-up.** During a dwell the creep strain rate is",
            "$dot(epsilon)_c = f(sigma)$. R5 ties it to the stress rate through the follow-up",
            "factor, $dot(epsilon)_c + (Z\\/E) dot(sigma) = 0$ [@ainsworth2006, Eq. 16], so",
            "that",
        ),
        tb.equation(
            "D^+ sigma(t) = -E/Z(t) f(sigma(t)), quad sigma(0) = sigma_0", label="eq:relax"
        ),
        text(
            "Let $E > 0$ and let $Z$ be positive on $[0, T)$. A *dwell* of length $T$ from",
            "the stress $sigma_0$ is a function $sigma$ that is continuous on $[0, T]$ and",
            "satisfies @eq:relax at every $t in [0, T)$. The follow-up factor may vary with",
            "time, and nothing is assumed about the creep law $f$ beyond what each result",
            "states. The creep strain accumulated by time $t$ is",
            "$epsilon_c (t) = integral_0^t f(sigma(s)) dif s$. $Z = 1$ is relaxation at fixed",
            "strain, and a very large $Z$ holds the stress nearly constant.",
        ),
        text(
            '**Primary load.** A primary load sustains a stress $sigma_"ss"$ that cannot',
            "relax. Published accounts of R5 practice let only the creep rate in excess of",
            "the rate at that stress relax the stress [@bradford34; @bradfordholt2013]:",
        ),
        tb.equation(
            'D^+ sigma(t) = -E/Z_s (f(sigma(t)) - f(sigma_"ss")), quad '
            'sigma(0) = sigma_0 >= sigma_"ss"',
            label="eq:floor",
        ),
        text(
            "A *dwell with a primary load* is a dwell in the sense above for the creep law",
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
        text(
            "**Strain hardening.** Assessments use a creep law that hardens: the rate",
            "$F(sigma, e)$ depends on the stress and on the creep strain $e$ accumulated so",
            "far. Let $epsilon(t)$ be the creep strain accumulated in the dwell and",
            "$epsilon_0$ the creep strain carried in from earlier dwells. With a constant",
            "follow-up factor the stress is $sigma = sigma_0 - (E\\/Z) epsilon$, and",
        ),
        tb.equation(
            "D^+ epsilon(t) = F(sigma_0 - E/Z epsilon(t), epsilon_0 + epsilon(t)), quad "
            "epsilon(0) = 0",
            label="eq:sh",
        ),
        text(
            "A *dwell with strain hardening* is a function $epsilon$ that is continuous on",
            "$[0, T]$, zero at $t = 0$, positive for $0 < t <= T$, and satisfies @eq:sh at",
            "every $t in (0, T)$. Setting $epsilon_0 = 0$ restarts primary creep at the start",
            "of the dwell, which one published assessment found conservative and closer to",
            "relaxation tests than carrying the strain over [@bradfordholt2013]. The initial",
            "rate is then infinite for a power-law primary term, which is why @eq:sh is asked",
            "for only after the start.",
        ),
        text(
            "**Creep damage** is ductility exhaustion [@ainsworth2006, Eq. 38;",
            "@spindler2007]:",
        ),
        tb.equation(
            "d_c = integral_0^T D(sigma(t)) dif t, quad "
            "D(sigma) = f(sigma) / (epsilon_f (f(sigma), sigma))",
            label="eq:damage",
        ),
        text(
            "$D$ is called the damage rate. The ductility $epsilon_f$ depends on the",
            "instantaneous creep strain rate and, in the SMDE approach, on the stress",
            "[@spindler2007]. At one temperature the SMDE ductility between its shelves is",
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
        text(
            "**What the results assume.** Every result has the form: if these functions are",
            "dwells, then a conclusion follows. The existence of a dwell is assumed, except",
            "for Norton creep, where the closed form is proved to be one. Uniqueness is",
            "proved. Results that need the creep law to be continuous, or the follow-up factor",
            "to be constant, say so.",
        ),
    ]


def _supporting(paper: Context) -> list:
    n = paper.numbered
    assert len(n.setting()) == 12, "the text says twelve supporting results, ten of them rules"
    return [
        "### Supporting results {#sec:rules}",
        text(
            "The new results of @sec:new rest on twelve supporting results.",
            "The first ten are rules that assessments already rely on,",
            "written as exact statements; the last two are short consequences of them. Their",
            "proofs are short: each is a comparison argument or a change of variable. They are",
            "given here in brief and without proof. Appendix A has each one in full under the",
            "same number, with every hypothesis, the proof in ordinary mathematics and a",
            "remark; the brackets name the Lean statements that were machine-checked.",
            "Throughout, $E > 0$, the creep law $f$ is non-decreasing in stress unless a",
            "result says otherwise, and a follow-up factor is positive.",
        ),
        n.brief(
            "comparison",
            """If $u$ and $v$ are continuous on an interval with right derivatives inside it,
            $u$ starts at or below $v$, and $D^+ u <= D^+ v$ wherever $u > v$, then
            $u <= v$ throughout. Every ordering result below is this lemma applied to two
            stress or strain histories.""",
        ),
        n.brief(
            "calculus",
            """A continuous function with a non-positive right derivative is non-increasing;
            it is the integral of its right derivative when that is continuous; and for a
            stress that relaxes with $D^+ sigma = -k f(sigma)$, an integral over time
            becomes one over stress,
            $integral_0^T G(sigma) f(sigma) dif t
            = 1/k integral_(sigma(T))^(sigma(0)) G(s) dif s$.""",
        ),
        n.brief(
            "basics",
            """A dwell from a given start stress is unique. It is non-increasing and stays
            between the stress at which the creep law vanishes and $sigma_0$. For a constant
            $Z$ and a continuous creep law, the creep strain is
            $epsilon_c (t) = (Z\\/E) (sigma_0 - sigma(t))$, the relation that R5 uses to
            obtain the creep strain of a dwell from its stress drop [@ainsworth2006]. For
            Norton creep $f = A sigma^n$ with $A > 0$, $n > 1$, a constant $Z$ and
            $sigma_0 > 0$, the dwell is @eq:norton.""",
        ),
        tb.equation("sigma(t) = (sigma_0^(1-n) + (n - 1) (E A)/Z t)^(-1/(n-1))", label="eq:norton"),
        n.brief(
            "ordering",
            """Of two dwells of the same length, the one with the smaller follow-up factor at
            every instant, the lower start stress and the faster creep law has the lower
            stress throughout.""",
        ),
        n.brief(
            "follow-up",
            """Let $f(0) = 0$ and $sigma_0 >= 0$. For constant factors $Z_1 <= Z_2$ and the
            same start stress, $sigma_1 <= sigma_2$ throughout and
            $integral_0^T h(sigma_1) dif t <= integral_0^T h(sigma_2) dif t$ for every $h$
            that is non-decreasing on $[0, sigma_0]$: the creep strain of the dwell
            ($h = f$), and its creep damage ($h = D$) provided the damage rate does not fall
            with stress. A factor that varies between $Z_"lo"$ and $Z_"hi"$ gives a stress,
            and integrals, between those of the two constant factors. Every such integral is
            at most $T h(sigma_0)$, its value when the stress does not relax. This is the
            published guidance in exact form.""",
        ),
        n.brief(
            "primary",
            """For a dwell with a primary load, @eq:floor, with $sigma_"ss" <= sigma_0$: the
            stress is non-increasing, stays in $[sigma_"ss", sigma_0]$, and tends to
            $sigma_"ss"$ in a dwell without end if $f$ is strictly increasing. For continuous
            $f$ the creep strain is $f(sigma_"ss") t + (Z_s\\/E) (sigma_0 - sigma(t))$,
            forward creep at the primary stress plus the strain of relaxation. Stress, creep
            strain and (if $D$ is non-decreasing) creep damage are non-decreasing in $Z_s$,
            and the stress is non-decreasing in the primary stress and in the start stress.
            If $f(0) = 0$ and $sigma_"ss" >= 0$, relaxing the stress as if there were no
            primary load and then holding it at $sigma_"ss"$ under-estimates the stress for
            the same factor, and with it the creep strain and (if $D$ is non-decreasing) the
            damage.""",
        ),
        n.brief(
            "stress-integral",
            """For a constant $Z$, a continuous creep law with $f(0) = 0$ and a ductility
            whose reciprocal is continuous along the dwell, the damage of the dwell is
            @eq:e1. For Norton creep with $n > 1$ and the ductility @eq:smde without shelves
            it is @eq:closed, with $q = 1 + m_1 - n n_1$ and $sigma_T$ from @eq:norton. For a
            constant ductility $epsilon_L$, @eq:e1 is the lower-shelf estimate of R5,
            $d_c = Z (sigma_0 - sigma_T) \\/ (E epsilon_L)$ [@ainsworth2006, Eq. 39].""",
        ),
        tb.equation(
            "d_c = Z/E integral_(sigma_T)^(sigma_0) (dif s)/(epsilon_f (f(s), s))", label="eq:e1"
        ),
        tb.equation(
            "d_c = Z/(E C A^(n_1)) (sigma_0^q - sigma_T^q)/q quad (q != 0), quad quad "
            "d_c = Z/(E C A^(n_1)) ln(sigma_0 / sigma_T) quad (q = 0)",
            label="eq:closed",
        ),
        n.brief(
            "direction",
            """For Norton creep with $n > 0$ and the ductility @eq:smde, the damage rate is
            $D(sigma) = (A^(1 - n_1) \\/ C) sigma^p$ with $p = n(1 - n_1) + m_1$. It is
            non-decreasing in stress exactly when $p >= 0$, that is when
            $n_1 <= 1 + m_1 \\/ n$. The creep damage of a dwell is then non-decreasing in the
            follow-up factor, for the ductility with constant shelves and for the R5 form,
            with a primary load or without one. The condition is sharp: for $n > 1$ and the
            ductility without shelves, the damage is non-decreasing in $Z$ only if
            $p >= 0$.""",
        ),
        n.brief(
            "bounding-cycle",
            """Let $f(0) = 0$. $N$ dwells with constant factors of at most $overline(Z)$,
            start stresses between zero and $overline(sigma)$ and lengths of at most
            $overline(T)$ accumulate at most $N$ times the damage of the one dwell with
            those three values, when the damage rate is non-decreasing and non-negative on
            $[0, overline(sigma)]$.""",
        ),
        n.brief(
            "hardening",
            """Let the creep law harden, @eq:sh, with a rate $F(sigma, e)$ that is
            non-decreasing in stress, zero at zero stress and non-increasing in creep strain.
            A larger constant follow-up factor then gives at least as much creep strain and
            at least as high a stress at every instant. The damage is non-decreasing in $Z$
            if the ductility depends on stress only and does not rise with it. With a
            ductility that depends on strain rate it is non-decreasing in $Z$ for a separable
            law $F = a(sigma) \\/ c(e)$ with $a' \\/ a$ and $c' \\/ c$ non-increasing, which
            power laws satisfy, primary creep restarted included, and a damage rate that is
            non-decreasing in creep rate and in stress. For a general hardening law with a
            rate-dependent ductility the conclusion fails: in the counterexample of the
            appendix, relaxation at fixed strain gives more damage than $Z = 2$, which gives
            more than no relaxation at all.""",
        ),
        n.brief(
            "proportional",
            f"""For constant factors $Z_1 <= Z_2$, a continuous creep law without hardening
            and no primary load, $d_c (Z_2) \\/ Z_2 <= d_c (Z_1) \\/ Z_1$. With
            {n.name("follow-up")}, $d_c (Z_1) <= d_c (Z_2) <= (Z_2 \\/ Z_1) d_c (Z_1)$
            whenever the damage rate does not fall with stress: a follow-up factor that is
            too large by a factor $r$ over-estimates the damage of a dwell by a factor of at
            most $r$. This is a few lines from @eq:e1; it was not found stated in the
            literature reviewed.""",
        ),
        n.brief(
            "conversion",
            f"""With a primary load, the follow-up factor defined on the whole creep strain,
            $Z_"tot" (t) = E epsilon_c (t) \\/ (sigma_0 - sigma(t))$, and the factor $Z_s$ of
            @eq:floor are related by @eq:conv. R5 has both definitions [@ainsworthkim2020];
            the first is never below the second and grows at least linearly with the length
            of the dwell, so a value of it belongs to one dwell length. This too is a few
            lines, from the creep strain of {n.name("primary")}, and was not found stated in the
            literature reviewed.""",
        ),
        tb.equation(
            'Z_"tot" (t) = Z_s + (E f(sigma_"ss") t)/(sigma_0 - sigma(t)) >= '
            'Z_s + (E f(sigma_"ss") t)/(sigma_0 - sigma_"ss")',
            label="eq:conv",
        ),
    ]
