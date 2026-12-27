"""The paper's numbered results: a lemma, propositions and theorems.

They are declared once, in the order they appear. Three known results carry the proofs
(Section 2); the three theorems are the paper's claims (Section 3); the other statements of the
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
        ("R0",),
    ),
    Result("reduction", "Proposition", "One relaxation equation", ("R1", "R2")),
    Result("one-way", "Proposition", "The stresses move one way", ("S1", "S6", "S7")),
    Result(
        "strain-bound",
        "Theorem",
        "Two bars: creep strain within one follow-up strain of the steady-state line",
        ("S2", "S2a", "S2b", "S2c"),
        standing="new",
    ),
    Result(
        "many-bars",
        "Theorem",
        "Many bars: everything within the spread of the start",
        ("M1", "M2", "M3", "M5", "M6", "M7"),
        standing="new",
    ),
    Result(
        "upper-bound",
        "Theorem",
        "The single-point equation with primary load is a bound",
        ("S3", "S4", "S10", "S4a", "S8", "S9", "S9a"),
        standing="new",
    ),
    Result("partner", "Proposition", "A partner that creeps faster", ("S5", "S5a", "S5b")),
    Result(
        "norton",
        "Proposition",
        "Norton creep: steady state, matching condition, time constant",
        ("N1", "N2", "N6", "M4", "M4a", "M8", "N3", "N3a", "N7", "N8", "N8a", "N8b"),
    ),
    Result(
        "displacement",
        "Proposition",
        "No load",
        ("N4", "N5", "N9"),
    ),
    Result(
        "uniform-equivalent",
        "Proposition",
        "A uniform layer in place of a graded one",
        ("G1", "G5", "G2", "G3", "G4"),
    ),
    Result("layer", "Proposition", "A layer on a bulk", ("L1", "L1a", "L1b", "L2", "L2a", "L3")),
    Result(
        "energy",
        "Proposition",
        "The energy theorems, for bars in parallel",
        ("U1", "U2", "U2a", "U2b", "U3", "U4", "U5", "U5a"),
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED

    def line(self, key: str, sentence: str) -> str:
        """A result that is known or immediate, in running text."""
        _, result = self._results[key]
        mark = f" *[Lean: {self.lean(key)}]*" if result.lean else ""
        return f"**{self.name(key)} ({result.title}).** {' '.join(sentence.split())}{mark}"
