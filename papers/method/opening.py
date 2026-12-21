"""The method of the series, in two lengths.

Every paper carries one paragraph between its abstract and its introduction: what Lean is, what
"proved" and "computed" mean, and where the full account is.

    import opening
    BODY = (front, opening, introduction, ...)

It has no heading, so the numbering of a paper's sections does not change. It cites
`demoura2021` and `mathlib2020`, which each paper's refs.bib must hold.

The research note carries the full account, built from `TOOL`, `method()`, `CAPTION` and `TRUST`
(with `WHY` and `LEAN` to hand); it also cites `hubert2025` and `wikiopenai2026`.
"""

from __future__ import annotations

import tabard as tb
from figure import method  # noqa: F401  (the research note takes it from here)

NOTE_URL = (
    "https://github.com/jcakstins/two-material-creep/blob/main/papers/"
    "two-bar-redistribution/research-note.pdf"
)
SHORT = (
    "**The method of this series.** Each paper of the series takes one simplifying assumption "
    "of creep assessment and asks under which conditions it holds. The theorems are proved in "
    "Lean, a proof assistant [@demoura2021; @mathlib2020]. A statement and its proof are "
    "written in a formal language, and a small, fixed program checks every step. An AI model "
    "wrote the proofs, and only a proof that Lean accepts is counted. A result called "
    "*proved* is therefore true for the model exactly as it is stated. A result called "
    "*computed* or *observed* rests on computer algebra, a numerical solver or test data, "
    "each of which can be wrong. Lean proves statements about the model and not about the "
    "material: whether the model fits the steel, and whether a result is new, stay matters "
    f"of judgement. The [research note of the series]({NOTE_URL}) describes the method in "
    "full, with a diagram of its steps."
)
WHY = (
    "**The method of this series.** Assessment procedures such as R5 and R6 rely on "
    "simplifying assumptions. A structure's response is represented by a reference stress. "
    "The constraint on a relaxing region is represented by one elastic follow-up factor. A "
    "hardened surface layer is represented by a uniform material or by a lower ductility. "
    "Each assumption rests on argument, experience and test. This series takes one "
    "assumption at a time and asks two questions. Under exactly which conditions is it true? "
    "What happens outside those conditions? The examples so far come from R5 as it is "
    "described in the sources cited."
)
LEAN = (
    "**What Lean is.** Lean is a proof assistant [@demoura2021]. It is free, open-source "
    "software, first released by Microsoft Research in 2013. A mathematical statement and "
    "its proof are typed into it in a precise formal language. A small, fixed program then "
    "checks every step of the proof against the rules of logic. If one step does not follow, "
    "Lean rejects the proof. Mathematicians use Lean to check proofs that are too long to "
    "referee by hand. Its shared library, Mathlib [@mathlib2020], holds the standard results "
    "of analysis and algebra, already checked, and new proofs build on them. A theorem that "
    "Lean accepts does not depend on the care of whoever wrote the proof."
)
TOOL = (
    "**Why it suits this work.** In this series an AI model writes the Lean proofs, and Lean "
    "checks them. Only a proof that Lean accepts is counted, so the AI model does not have "
    "to be trusted [@hubert2025]. AI laboratories now use this approach on open problems in "
    "mathematics. In October 2026 OpenAI released 722 manuscripts that claim solutions to "
    "long-standing problems. They include partial results on three Millennium Prize "
    "problems: the Riemann hypothesis, the Birch and Swinnerton-Dyer conjecture and the "
    "Hodge conjecture. A month earlier OpenAI had claimed a solution to a form of a fourth, "
    "the Navier-Stokes problem. About half of the manuscripts came with proofs checked by "
    "Lean [@wikiopenai2026]. Mathematicians are still assessing these claims, and OpenAI "
    "vouches only for the results that Lean checked. Even for those, people must confirm "
    "that each formal statement says what its paper claims, and some statements say less. "
    "The mathematics of creep assessment is far simpler than these problems. The hard part "
    "is the same: the assumptions have to be stated exactly, and the method forces that."
)
CAPTION = (
    "The procedure of the series. Dashed lines show where the work goes back to an earlier "
    "step. If the answer at step 12 is no, the work returns to step 2."
)
TRUST = (
    "**How far to trust each step.** The steps differ in how far they can be trusted. A "
    "theorem (steps 7 and 8) is true for the model exactly as it is stated, and each "
    "statement can be read in its Lean text in the repository. Computer algebra, numerical "
    "solvers and test data (steps 3, 4, 6, 9 and 10) can each be wrong, so anything that "
    "rests on them is labelled *computed* or *observed* and never *proved*. Judgement "
    "(steps 1, 2, 5 and 12) stays with the engineer. Lean proves statements about the model "
    "and not about the material. It cannot settle whether a creep law fits the steel, "
    "whether a formal statement means what an engineer would take it to mean, or whether a "
    "result is new."
)


def notice(what: str = "paper") -> tb.Note:
    """The notice, in red under the title block, that the document was produced with AI."""
    return tb.note(
        f"**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
        f"code and the text of this {what}. The author guided the work and has reviewed it. "
        "A computer program checked the proofs. It did not check the assumptions, which are "
        "listed under Limits and need review by a specialist.",
        kind="warning",
    )


def section(paper=None) -> list:
    """The opening of a paper, as blocks to add to a report."""
    return [SHORT]
