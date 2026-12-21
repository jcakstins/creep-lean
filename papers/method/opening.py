"""The opening on method that every paper of the series carries between its abstract and its
introduction: why assessment simplifications are tested this way, what Lean is, the twelve
steps as a figure, and how far each kind of step can be trusted.

    import opening
    BODY = (front, opening, introduction, ...)

It has no heading, so the numbering of a paper's sections does not change. It cites
`demoura2021`, `mathlib2020`, `hubert2025` and `wikiopenai2026`, which each paper's refs.bib
must hold.
"""

from __future__ import annotations

from collections.abc import Sequence

import tabard as tb
from figure import method

WHY = (
    "**The method of this series.** Assessment procedures such as R5 and R6 work because "
    "they simplify: a structure's response becomes a reference stress, the constraint on a "
    "relaxing region one elastic follow-up factor, a hardened surface layer a uniform "
    "material or a lower ductility. Each simplification rests on argument, experience and "
    "test. This series asks of one simplification at a time: under exactly which conditions "
    "is it true, and what happens outside them? Its examples so far come from R5 as "
    "described in the sources cited."
)
LEAN = (
    "**What Lean is.** Lean is a proof assistant [@demoura2021]: free, open-source software, "
    "first released by Microsoft Research in 2013, in which a mathematical statement and its "
    "proof are typed in a precise formal language. A small, fixed program then checks every "
    "step of the proof against the rules of logic, and if one step does not follow, the "
    "proof is rejected. Mathematicians use it to check proofs too long to referee by hand, "
    "and its shared library, Mathlib [@mathlib2020], holds the standard results of analysis "
    "and algebra, already checked, for new proofs to build on. A theorem that Lean accepts "
    "does not rest on the care of whoever wrote the proof."
)
TOOL = (
    "**Why it suits this question.** Here an AI model writes the Lean proofs. Lean rejects "
    "whatever does not follow, and only a proof it accepts counts, so the model need not be "
    "trusted [@hubert2025]. AI laboratories now work this way on open problems that "
    "mathematicians had not solved. In October 2026 OpenAI released 722 manuscripts claiming "
    "solutions to long-standing problems, among them partial results on three Millennium "
    "Prize problems (the Riemann hypothesis, the Birch and Swinnerton-Dyer conjecture and the "
    "Hodge conjecture), a month after claiming a solution of a form of a fourth, the "
    "Navier-Stokes problem; about half came with proofs checked by Lean [@wikiopenai2026]. "
    "Mathematicians are still assessing them, and OpenAI vouches only for the results that "
    "Lean checked. Even there, people must confirm that each formal statement says what its "
    "paper claims; some say less. The mathematics of creep assessment is far simpler. What is "
    "hard here is the same: stating the assumptions exactly, which is what the method forces."
)
CAPTION = (
    "The procedure of the series. Dashed lines are returns. A no at step 12 sends the work "
    "back to step 2."
)
TRUST = (
    "**How far to trust each step.** A theorem (steps 7 and 8) holds for the model exactly "
    "as stated, and each statement can be read in the repository in its Lean text. Computer "
    "algebra, solvers and test data (3, 4, 6, 9, 10) can each be wrong: what rests on them is "
    "labelled computed or observed, never proved. Judgement (1, 2, 5, 12) stays with the "
    "engineer. Lean proves the model, not the material: whether a creep law fits the steel, "
    "whether the formal statement means what an engineer would take it to mean, and whether "
    "a result is new are not things it can settle."
)


def notice(assumptions: Sequence[str], what: str = "paper") -> tb.Note:
    """The notice, in red under the title block, that the document was produced with AI, with
    the assumptions that most need a specialist's review."""
    listed = "\n".join(f"- {assumption}" for assumption in assumptions)
    return tb.note(
        f"Claude, an AI model made by Anthropic, wrote the proofs, the code, the numerical "
        f"study and the text of this {what}, under the author's careful guidance. The author "
        "has reviewed it. Lean checks that each theorem follows from its assumptions. It "
        "cannot check the assumptions themselves, and these need careful review by "
        f"someone who knows the subject:\n\n{listed}",
        kind="warning",
        title="Produced with AI under the author's guidance, and reviewed by the author",
    )


def section(paper=None) -> list:
    """The opening, as blocks to add to a report."""
    return [WHY, LEAN, TOOL, tb.figure(method(), caption=CAPTION), TRUST]
