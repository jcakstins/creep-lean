"""The paper's numbered results: a lemma, propositions and theorems.

They are declared once, in the order they appear. Three known results are used in the proofs
(Section 2); the three theorems are the contribution of the paper (Section 3); the other statements
of the same model are known or immediate (Appendix A). From that one list come the numbers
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
    Result("reduction", "Proposition", "Single relaxation equation for two bars", ("R1", "R2")),
    Result(
        "one-way", "Proposition", "Monotonic stress redistribution in two bars", ("S1", "S6", "S7")
    ),
    Result(
        "strain-bound",
        "Theorem",
        "Bounds on the creep strain of two bars",
        ("S2", "S2a", "S2b", "S2c"),
        standing="new",
    ),
    Result(
        "many-bars",
        "Theorem",
        "Bounds on the creep strain, total strain and stress of any number of bars",
        ("M1", "M2", "M3", "M5", "M6", "M7"),
        standing="new",
    ),
    Result(
        "upper-bound",
        "Theorem",
        "Bounds for each of two bars from the single-point relaxation equation with primary load",
        ("S3", "S4", "S10", "S4a", "S8", "S9", "S9a"),
        standing="new",
    ),
    Result(
        "partner",
        "Proposition",
        "Effect of the creep rate of one of two bars on the stress of the other",
        ("S5", "S5a", "S5b"),
    ),
    Result(
        "norton",
        "Proposition",
        "Steady state and time constant for Norton creep with a common exponent",
        ("N1", "N2", "N6", "M4", "M4a", "M8", "N3", "N3a", "N7", "N8", "N8a", "N8b"),
    ),
    Result(
        "displacement",
        "Proposition",
        "Relaxation and creep damage of two Norton bars without external load",
        ("N4", "N5", "N9"),
    ),
    Result(
        "uniform-equivalent",
        "Proposition",
        "Uniform layer equivalent to a graded layer in steady Norton creep",
        ("G1", "G5", "G2", "G3", "G4"),
    ),
    Result(
        "layer",
        "Proposition",
        "Creep rate and redistribution allowance of a section with a layer",
        ("L1", "L1a", "L1b", "L2", "L2a", "L3"),
    ),
    Result(
        "energy",
        "Proposition",
        "Energy theorems for bars in parallel",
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
