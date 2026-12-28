"""The paper's numbered results: lemmas, propositions, theorems and corollaries.

They are declared once, in the order they appear, and each has a standing. A *new* result is a
principal result: it was not found in the sources consulted, the body states it and Appendix A
proves it. A *setting* result is known, or a short consequence of what is known:
Appendix A states it in a line or two with a citation or the idea of its proof. From the one
list come the numbers ("Theorem 2"), the statement blocks and the list in Appendix C that ties
each result to the Lean statements behind it. The build stops if a Lean statement is cited
that does not exist or is not proved, or if a statement of the Lean development is cited
nowhere.
"""

from __future__ import annotations

import paperkit
from paperkit import Result

# In order of appearance: the principal results in the order of the body, then the supporting
# results in the order of Appendix A.
DECLARED = (
    Result(
        "master-curve", "Theorem", "Master curve of dwell damage", ("F9", "F9a"), standing="new"
    ),
    Result(
        "worst-case",
        "Theorem",
        "Maximum of the dwell damage with respect to the creep coefficient",
        ("F3", "F4", "F5", "F10"),
        standing="new",
    ),
    Result(
        "shelves",
        "Corollary",
        "Bounds for a ductility with shelves",
        ("F11", "F12", "F13", "F14", "E12"),
        standing="new",
    ),
    Result(
        "clock",
        "Proposition",
        "Sensitivity of dwell damage to the creep rate",
        (
            *("F0", "F0a", "F1", "F2", "F6", "F6a", "F6b", "F6c", "F7", "F8"),
            *("F18", "F18a", "F18b"),
        ),
        standing="new",
    ),
    Result(
        "conservative-law",
        "Corollary",
        "Conservative creep law for three types of ductility model",
        ("F15", "F16", "F16a", "F17"),
        "Part (ii) is {clock}(ii) and (iv).",
        standing="new",
    ),
    Result(
        "constraint",
        "Theorem",
        "Dwell damage under a non-relaxing mean stress",
        ("H1", "H4", "H4a", "H5", "H2", "H3", "H6"),
        standing="new",
    ),
    Result(
        "direction",
        "Proposition",
        "Monotonicity of the dwell damage in the follow-up factor",
        ("E4", "E5", "E5a", "E5b", "E5c", "E5d", "E6", "E8", "E9", "E10"),
        standing="new",
    ),
    Result(
        "proportional",
        "Proposition",
        "Upper limit on the increase of the dwell damage with the follow-up factor",
        ("E11",),
        standing="new",
    ),
    Result(
        "primary-hardening",
        "Proposition",
        "Effect of the follow-up factor under strain hardening",
        ("G11", "G11a", "G12", "G12a", "G12b", "G12c", "G8", "G9", "G10"),
        standing="new",
    ),
    Result("comparison", "Lemma", "Comparison principle", ("O1", "O2")),
    Result(
        "basics",
        "Proposition",
        "Basic properties of a dwell and the solution for Norton creep",
        ("A7", "A7a", "A7b", "A1", "A2", "A2b", "A3", "A4", "A5", "A6"),
    ),
    Result("ordering", "Proposition", "Ordering of two dwells", ("B0",)),
    Result(
        "follow-up",
        "Corollary",
        "Effect of the follow-up factor on stress, creep strain and damage",
        ("B1", "B2", "B3", "B4", "B5", "C1", "C2"),
    ),
    Result(
        "primary",
        "Proposition",
        "Relaxation under a primary load",
        ("D1", "D2", "D2b", "D3", "D4", "D4a", "D5", "D6", "D7", "D8"),
    ),
    Result(
        "stress-integral", "Proposition", "Damage as an integral over stress", ("E1", "E2", "E3")
    ),
    Result("bounding-cycle", "Corollary", "Bounding cycle", ("E7",)),
    Result(
        "hardening",
        "Proposition",
        "Follow-up factor and strain hardening without a primary load",
        ("G0", "G0a", "G1", "G2", "G3", "G4", "G4a", "G5", "G5b", "G6", "G6a", "G7"),
    ),
    Result(
        "records",
        "Proposition",
        "Relaxation records and rupture times",
        ("R1", "R2", "R3"),
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED

    def anchor(self, key: str) -> str:
        """The id of the heading in Appendix A under which a new result is proved."""
        if self._results[key][1].standing != "new":
            raise KeyError(f"{key} has no proof section of its own in Appendix A")
        return f"proof-{key}"

    def brief(self, key: str, *lines: str) -> str:
        """A supporting result as Appendix A gives it: its number and title, what it says, the
        citation or the idea of its proof, and its Lean statements."""
        _, result = self._results[key]
        said = " ".join(" ".join(line.split()) for line in lines)
        return f"**{self.name(key)} ({result.title}).** {said} *[Lean: {self.lean(key)}]*"

    def files(self, key: str) -> list[str]:
        """The Lean files that hold a result's statements, in the order of first use."""
        files = [self._statements[sid].file for sid in self._results[key][1].lean]
        return list(dict.fromkeys(files))
