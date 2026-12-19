"""The paper's numbered results: lemmas, propositions, theorems and corollaries.

They are declared once, in the order they appear, and each has a standing. A *setting* result
is a rule that assessments already rely on, or a short consequence of one: the body states it
in brief, and Appendix A gives its full statement and proof under the same number. A *new*
result is a finding of the paper: the body states and proves it. From the one list come the
numbers ("Theorem 4"), the statement blocks, the links into Appendix A, and the table in
Appendix B that ties each result to the Lean statements behind it. The build stops if a Lean
statement is cited that does not exist or is not proved, or if a statement of the Lean
development is cited nowhere.
"""

from __future__ import annotations

from dataclasses import dataclass

from sources import Statement


@dataclass(frozen=True)
class Result:
    key: str
    kind: str  # "Lemma", "Proposition", "Theorem" or "Corollary"
    title: str
    lean: tuple[str, ...]  # IDs of the Lean statements it rests on; empty if derived by hand
    by_hand: str = ""  # what, if anything, is derived in the paper and not in Lean
    standing: str = "setting"  # "setting": stated in brief, proved in Appendix A; or "new"


SETTING, NEW = "setting", "new"

# The numerical sections that follow the setting results in Appendix A, in order.
STUDIES = ("study-follow-up", "study-stepped-bar")

# In order of appearance. The setting results come first, so that the number of each is also
# the number of its subsection of Appendix A; the new results follow and are proved in the body.
DECLARED = (
    Result("comparison", "Lemma", "Comparison principle", ("O1", "O2")),
    Result(
        "calculus",
        "Lemma",
        "Three consequences",
        (),
        "Standard facts; the Lean proofs call the corresponding results of Mathlib.",
    ),
    Result(
        "basics",
        "Proposition",
        "Uniqueness, bounds, creep strain, Norton creep",
        ("A1", "A2", "A2b", "A3", "A4", "A5", "A6"),
    ),
    Result("ordering", "Theorem", "Ordering of two dwells", ("B0",)),
    Result(
        "follow-up",
        "Corollary",
        "A larger follow-up factor",
        ("B1", "B2", "B3", "B4", "C1", "C2"),
        "Part (iii), the bound by the dwell without relaxation, follows from {basics}(ii) by hand.",
    ),
    Result(
        "primary",
        "Theorem",
        "Primary load",
        ("D1", "D2", "D2b", "D3", "D4", "D5", "D6", "D7", "D8"),
    ),
    Result(
        "stress-integral", "Proposition", "Damage as an integral over stress", ("E1", "E2", "E3")
    ),
    Result(
        "direction",
        "Theorem",
        "When a larger follow-up factor is the conservative choice",
        ("E4", "E5", "E5a", "E5b", "E5c", "E5d", "E6", "E8", "E9", "E10"),
    ),
    Result("bounding-cycle", "Theorem", "Bounding cycle", ("E7",)),
    Result(
        "hardening",
        "Theorem",
        "Strain hardening",
        ("G0", "G1", "G2", "G3", "G4", "G4a", "G5", "G5b"),
        "The counterexample that follows the theorem is checked in exact arithmetic by "
        "the statement checker, not in Lean.",
    ),
    Result(
        "proportional",
        "Theorem",
        "Damage grows at most in proportion to the follow-up factor",
        ("E11",),
    ),
    Result(
        "conversion",
        "Proposition",
        "The two definitions of the follow-up factor",
        (),
        "Derived by hand from {primary}(iii), which is Lean statement D4.",
    ),
    Result(
        "clock",
        "Proposition",
        "Scatter in creep rate: the creep clock",
        ("F0", "F0a", "F1", "F2", "F6", "F7", "F8"),
        standing=NEW,
    ),
    Result("master-curve", "Theorem", "Master curve of dwell damage", ("F9",), standing=NEW),
    Result(
        "worst-case",
        "Theorem",
        "Worst-case relaxation ratio and a bound without a creep coefficient",
        ("F3", "F4", "F5", "F10"),
        standing=NEW,
    ),
    Result(
        "shelves",
        "Corollary",
        "Shelves and the working bound",
        ("F11", "F12"),
        "Part (iii) combines parts (i) and (ii) with {worst_case} by hand, and part (iv) "
        "compares its two terms.",
        standing=NEW,
    ),
    Result(
        "constraint",
        "Theorem",
        "A mean stress that does not relax",
        ("H1", "H4", "H2", "H3"),
        "The derivation of the ductility of the dwell from a multiaxial ductility factor.",
        standing=NEW,
    ),
)


class Numbered:
    """The declared results with their numbers, checked against Lean's list of statements."""

    def __init__(self, statements: dict[str, Statement]) -> None:
        self._results = {result.key: (index, result) for index, result in enumerate(DECLARED, 1)}
        self._statements = statements
        cited = [sid for result in DECLARED for sid in result.lean]
        unknown = sorted(set(cited) - set(statements))
        unproved = sorted(sid for sid in set(cited) & set(statements) if not statements[sid].proved)
        uncited = sorted(set(statements) - set(cited))
        repeated = sorted({sid for sid in cited if cited.count(sid) > 1})
        problems = [
            f"{what}: {', '.join(ids)}"
            for what, ids in (
                ("cited but not in Lean's list", unknown),
                ("cited but not proved", unproved),
                ("in Lean's list but cited by no result", uncited),
                ("cited by more than one result", repeated),
            )
            if ids
        ]
        if problems:
            raise SystemExit("the paper and the Lean statements disagree. " + "; ".join(problems))
        standings = [result.standing for result in DECLARED]
        if set(standings) - {SETTING, NEW} or standings != sorted(standings, reverse=True):
            raise SystemExit("every setting result must be declared before the first new one")

    def __iter__(self):
        return (result for _, result in self._results.values())

    def number(self, key: str) -> int:
        return self._results[key][0]

    def name(self, key: str) -> str:
        """How the text refers to a result: "Theorem 4"."""
        index, result = self._results[key]
        return f"{result.kind} {index}"

    def setting(self) -> list[Result]:
        """The results that set the scene: stated in brief, proved in Appendix A."""
        return [result for result in self if result.standing == SETTING]

    def findings(self) -> list[Result]:
        """The new results, which the body states and proves."""
        return [result for result in self if result.standing == NEW]

    def anchor(self, key: str) -> str:
        """The id of the heading of a setting result in Appendix A."""
        return f"proof-{key}"

    def proof(self, key: str) -> str:
        """A link to the full statement and proof of a setting result: "Appendix A.4"."""
        if self._results[key][1].standing != SETTING:
            raise KeyError(f"{key} is proved in the body, not in Appendix A")
        return f"[Appendix A.{self.number(key)}](#{self.anchor(key)})"

    def heading(self, key: str) -> str:
        """The heading of a setting result in Appendix A."""
        _, result = self._results[key]
        return f"### A.{self.number(key)} {self.name(key)}: {result.title} {{#{self.anchor(key)}}}"

    def _study_number(self, key: str) -> int:
        return len(self.setting()) + 1 + STUDIES.index(key)

    def study(self, key: str) -> str:
        """A link to a numerical section of Appendix A: "Appendix A.13"."""
        return f"[Appendix A.{self._study_number(key)}](#{key})"

    def study_heading(self, key: str, title: str) -> str:
        return f"### A.{self._study_number(key)} {title} {{#{key}}}"

    def brief(self, key: str, *lines: str) -> str:
        """A setting result in brief, for the body: its number and title, what it says, and
        where its Lean statements, its full statement and its proof are."""
        _, result = self._results[key]
        lean = f"Lean: {self.lean(key)}" if result.lean else "By hand"
        said = " ".join(" ".join(line.split()) for line in lines)
        return f"**{self.name(key)} ({result.title}).** {said} *[{lean}; {self.proof(key)}]*"

    def lean(self, key: str) -> str:
        """The Lean statements behind a result, as the statement block names them."""
        ids = self._results[key][1].lean
        return ", ".join(ids) if ids else "derived by hand"

    def statement(self, key: str, *paragraphs: str) -> str:
        """The statement block: a block quote that opens with the result's number and title
        and closes with the Lean statements that it rests on."""
        _, result = self._results[key]
        head = f"**{self.name(key)} ({result.title}).**"
        tail = f"*[Lean: {self.lean(key)}]*" if result.lean else "*[By hand; see Appendix B]*"
        body = [" ".join(paragraph.split()) for paragraph in paragraphs]
        body[0] = f"{head} {body[0]}"
        body[-1] = f"{body[-1]} {tail}"
        return "\n>\n".join("> " + paragraph for paragraph in body)

    def by_hand(self, key: str) -> str:
        """What the paper derives for a result without Lean, with the results it names."""
        names = {k.replace("-", "_"): self.name(k) for k in self._results}
        return self._results[key][1].by_hand.format(**names)

    def files(self, key: str) -> list[str]:
        """The Lean files that hold a result's statements, in the order of first use."""
        files = [self._statements[sid].file for sid in self._results[key][1].lean]
        return list(dict.fromkeys(files))

    def theorem_names(self, key: str) -> list[tuple[str, str]]:
        """(statement ID, Lean theorem name) for each statement behind a result."""
        return [(sid, self._statements[sid].name) for sid in self._results[key][1].lean]
