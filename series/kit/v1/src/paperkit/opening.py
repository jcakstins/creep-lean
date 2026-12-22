"""What every paper opens with: the notice that it was produced with AI, and one paragraph on
the method of the series.

`opening` can stand in a paper's list of sections. It has no heading, so the numbering of the
paper's sections does not change. It cites `demoura2021` and `mathlib2020`, which each paper's
refs.bib must hold.
"""

from __future__ import annotations

import tabard as tb

NOTE_URL = (
    "https://github.com/jcakstins/two-material-creep/blob/main/papers/"
    "two-bar-redistribution/research-note.pdf"
)
METHOD = (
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
    """The paragraph on method, as blocks to add to a report."""
    return [METHOD]
