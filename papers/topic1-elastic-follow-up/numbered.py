"""The paper's numbered results: lemmas, propositions, theorems and corollaries.

They are declared once, in the order they appear, and each has a standing. A *new* result is
one the paper leads with: it was not found in the sources read, the body states it and
Appendix A proves it. A *setting* result is known, or a short consequence of what is known:
Appendix A states it in a line or two with a citation or the idea of its proof. From the one
list come the numbers ("Theorem 2"), the statement blocks and the list in Appendix C that ties
each result to the Lean statements behind it. The build stops if a Lean statement is cited
that does not exist or is not proved, or if a statement of the Lean development is cited
nowhere.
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
    standing: str = "setting"  # "new": led with and proved in Appendix A; or "setting"


SETTING, NEW = "setting", "new"

# In order of appearance: the results the paper leads with, in the order of the body, then
# the setting results in the order of Appendix A.
DECLARED = (
    Result("master-curve", "Theorem", "Master curve of dwell damage", ("F9",), standing=NEW),
    Result(
        "worst-case",
        "Theorem",
        "One maximum over all creep rates, and a bound without a creep coefficient",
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
        "clock",
        "Proposition",
        "Sensitivity of dwell damage to the creep rate",
        ("F0", "F0a", "F1", "F2", "F6", "F7", "F8"),
        standing=NEW,
    ),
    Result(
        "conservative-law",
        "Corollary",
        "The conservative creep law depends on the ductility model",
        (),
        "Part (i) is {worst_case}(ii) and part (ii) is {clock}(ii) and (iv), both in Lean. "
        "Part (iii) is derived by hand, from {clock}(iii) for Norton creep and from "
        "{ordering} for a general creep law. Part (iv) is read off the closed form of "
        "{stress_integral} (Lean E2). The proof is in Appendix A.",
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
    Result(
        "direction",
        "Proposition",
        "When a larger follow-up factor is the conservative choice",
        ("E4", "E5", "E5a", "E5b", "E5c", "E5d", "E6", "E8", "E9", "E10"),
        standing=NEW,
    ),
    Result(
        "proportional",
        "Proposition",
        "Damage grows at most in proportion to the follow-up factor",
        ("E11",),
        standing=NEW,
    ),
    Result("comparison", "Lemma", "Comparison principle", ("O1", "O2")),
    Result(
        "basics",
        "Proposition",
        "Uniqueness, bounds, creep strain, Norton creep",
        ("A1", "A2", "A2b", "A3", "A4", "A5", "A6"),
    ),
    Result("ordering", "Proposition", "Ordering of two dwells", ("B0",)),
    Result(
        "follow-up",
        "Corollary",
        "A larger follow-up factor",
        ("B1", "B2", "B3", "B4", "C1", "C2"),
        "The bound by the dwell without relaxation follows from {basics} by hand.",
    ),
    Result(
        "primary",
        "Proposition",
        "Primary load",
        ("D1", "D2", "D2b", "D3", "D4", "D5", "D6", "D7", "D8"),
    ),
    Result(
        "stress-integral", "Proposition", "Damage as an integral over stress", ("E1", "E2", "E3")
    ),
    Result("bounding-cycle", "Corollary", "Bounding cycle", ("E7",)),
    Result(
        "hardening",
        "Proposition",
        "Strain hardening",
        ("G0", "G1", "G2", "G3", "G4", "G4a", "G5", "G5b"),
        "The counterexample that follows it is checked in exact arithmetic by the statement "
        "checker, not in Lean.",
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
        if set(standings) - {SETTING, NEW} or standings != sorted(standings):
            raise SystemExit("every new result must be declared before the first setting one")

    def __iter__(self):
        return (result for _, result in self._results.values())

    def number(self, key: str) -> int:
        return self._results[key][0]

    def name(self, key: str) -> str:
        """How the text refers to a result: "Theorem 4"."""
        index, result = self._results[key]
        return f"{result.kind} {index}"

    def setting(self) -> list[Result]:
        """The known results and their short consequences, stated in Appendix A."""
        return [result for result in self if result.standing == SETTING]

    def findings(self) -> list[Result]:
        """The results the paper leads with: stated in the body, proved in Appendix A."""
        return [result for result in self if result.standing == NEW]

    def anchor(self, key: str) -> str:
        """The id of the heading in Appendix A under which a new result is proved."""
        if self._results[key][1].standing != NEW:
            raise KeyError(f"{key} has no proof section of its own in Appendix A")
        return f"proof-{key}"

    def brief(self, key: str, *lines: str) -> str:
        """A setting result as Appendix A gives it: its number and title, what it says, the
        citation or the idea of its proof, and its Lean statements."""
        _, result = self._results[key]
        lean = f"Lean: {self.lean(key)}" if result.lean else "By hand"
        said = " ".join(" ".join(line.split()) for line in lines)
        return f"**{self.name(key)} ({result.title}).** {said} *[{lean}]*"

    def lean(self, key: str) -> str:
        """The Lean statements behind a result, as the statement block names them."""
        ids = self._results[key][1].lean
        return ", ".join(ids) if ids else "derived by hand"

    def statement(self, key: str, *paragraphs: str) -> str:
        """The statement block: a block quote that opens with the result's number and title
        and closes with the Lean statements that it rests on."""
        _, result = self._results[key]
        head = f"**{self.name(key)} ({result.title}).**"
        tail = (
            f"*[Lean: {self.lean(key)}]*"
            if result.lean
            else "*[By hand from the results named; proof in Appendix A]*"
        )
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
