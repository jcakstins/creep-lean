"""The numbered results of a paper.

A paper declares its results once, in the order they appear. From that one list come the numbers
("Proposition 5"), the statement blocks, and the list that ties each result to the Lean
statements behind it. The build stops if a Lean statement is cited that does not exist or is
not proved, or if a statement of the paper's Lean library is cited nowhere.
"""

from __future__ import annotations

from dataclasses import dataclass

from .sources import Statement


@dataclass(frozen=True)
class Result:
    key: str
    kind: str  # "Lemma", "Proposition", "Theorem" or "Corollary"
    title: str
    lean: tuple[str, ...]  # IDs of the Lean statements it rests on; empty if derived by hand
    by_hand: str = ""  # what, if anything, is derived in the paper and not in Lean
    standing: str = "setting"  # known, stated with its sources; or "new": not found in the sources

    def __post_init__(self) -> None:
        if self.standing not in ("setting", "new"):
            raise ValueError(f"{self.key}: standing is 'setting' or 'new'")


class Numbered:
    """A paper's results with their numbers, checked against Lean's list of statements.

    A paper subclasses it with its own list:

        class Numbered(paperkit.Numbered):
            declared = DECLARED
    """

    declared: tuple[Result, ...] = ()
    by_hand_mark = "*[See Appendix A]*"  # what follows a result that has no Lean statement

    def __init__(self, statements: dict[str, Statement]) -> None:
        self._results = {
            result.key: (index, result) for index, result in enumerate(self.declared, 1)
        }
        self._statements = statements
        cited = [sid for result in self.declared for sid in result.lean]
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

    def __iter__(self):
        return (result for _, result in self._results.values())

    def standing(self, standing: str) -> list[Result]:
        """The results of one standing, "setting" or "new", in order."""
        return [result for result in self if result.standing == standing]

    def number(self, key: str) -> int:
        return self._results[key][0]

    def name(self, key: str) -> str:
        """How the text refers to a result: "Proposition 4"."""
        index, result = self._results[key]
        return f"{result.kind} {index}"

    def lean(self, key: str) -> str:
        """The Lean statements behind a result, as the statement block names them."""
        ids = self._results[key][1].lean
        return ", ".join(ids) if ids else "derived by hand"

    def statement(self, key: str, *paragraphs: str) -> str:
        """The statement block: a block quote that opens with the result's number and title
        and closes with the Lean statements that it rests on."""
        _, result = self._results[key]
        head = f"**{self.name(key)} ({result.title}).**"
        tail = f"*[Lean: {self.lean(key)}]*" if result.lean else self.by_hand_mark
        body = [" ".join(paragraph.split()) for paragraph in paragraphs]
        body[0] = f"{head} {body[0]}"
        body[-1] = f"{body[-1]} {tail}"
        return "\n>\n".join("> " + paragraph for paragraph in body)

    def line(self, key: str, sentence: str) -> str:
        """A known result as one paragraph: its number and title, the statement with its
        sources, and the Lean statements that check it here."""
        _, result = self._results[key]
        tail = f"*[Lean: {self.lean(key)}]*" if result.lean else self.by_hand_mark
        return f"**{self.name(key)} ({result.title}).** {' '.join(sentence.split())} {tail}"

    def by_hand(self, key: str) -> str:
        """What the paper derives for a result without Lean, with the results it names."""
        names = {k.replace("-", "_"): self.name(k) for k in self._results}
        names |= {f"{k.replace('-', '_')}_n": self.number(k) for k in self._results}
        return self._results[key][1].by_hand.format(**names)

    def theorem_names(self, key: str) -> list[tuple[str, str]]:
        """(statement ID, Lean theorem name) for each statement behind a result."""
        return [(sid, self._statements[sid].name) for sid in self._results[key][1].lean]
