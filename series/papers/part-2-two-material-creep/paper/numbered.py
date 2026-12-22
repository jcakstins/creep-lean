"""The paper's numbered results: a lemma, propositions and theorems.

They are declared once, in the order they appear. Three known results carry the proofs
(Section 2); the three theorems are the paper's claims (Section 3); four more statements of the
same model are known or immediate (Appendix A). From that one list come the numbers
("Theorem 4"), the statement blocks, and the list in Appendix B that ties each result to the
Lean statements behind it. The build stops if a Lean statement is cited that does not exist
or is not proved, or if a statement of the Lean development is cited nowhere.
"""

from __future__ import annotations

import paperkit
from paperkit import Result

# In order of appearance.
DECLARED = (
    Result(
        "comparison",
        "Lemma",
        "Comparison principle",
        (),
        "Machine-checked in the earlier project (its statement O1) and used from there.",
    ),
    Result("reduction", "Proposition", "One relaxation equation", ("R1", "R2")),
    Result("one-way", "Proposition", "The stresses move one way", ("S1", "S6", "S7")),
    Result(
        "strain-bound",
        "Theorem",
        "Two bars: creep strain within one follow-up strain of the steady-state line",
        ("S2",),
        standing="new",
    ),
    Result(
        "many-bars",
        "Theorem",
        "Many bars: everything within the spread of the start",
        ("M1", "M2", "M3"),
        standing="new",
    ),
    Result(
        "upper-bound",
        "Theorem",
        "The single-point equation with primary load is an upper bound",
        ("S3", "S4"),
        standing="new",
    ),
    Result("partner", "Proposition", "A partner that creeps faster", ("S5",)),
    Result(
        "norton",
        "Proposition",
        "Norton creep: steady state, matching condition, time constant",
        ("N1", "N2", "N3", "M4"),
        "Part (iii), the time constant, is derived with the computer-algebra system and "
        "checked against the solver. It is not in Lean.",
    ),
    Result(
        "displacement",
        "Proposition",
        "No load",
        ("N4", "N5"),
        "That the damage of bar 2 falls as the partner creeps faster is derived by hand "
        "(Appendix A), with the derivative identity checked by the computer-algebra system "
        "and the conclusion checked against the solver. It is not in Lean.",
    ),
    Result(
        "uniform-equivalent",
        "Proposition",
        "A uniform layer in place of a graded one",
        ("G1", "G2", "G3", "G4"),
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
    by_hand_mark = "*[See Appendix B]*"

    def line(self, key: str, sentence: str) -> str:
        """A result that is known or immediate, in running text."""
        _, result = self._results[key]
        mark = f" *[Lean: {self.lean(key)}]*" if result.lean else ""
        return f"**{self.name(key)} ({result.title}).** {' '.join(sentence.split())}{mark}"
