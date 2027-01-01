"""Check that every numbered result of a paper has been reviewed as it stands now.

    python3 tools/reviews.py                  # every paper: fail on a missing or an old review
    python3 tools/reviews.py 8                # Part VIII only
    python3 tools/reviews.py 8 --sheet tube   # what a referee compares: the printed text, and Lean
    python3 tools/reviews.py 8 --blind tube   # only the printed text, for the first pass
    python3 tools/reviews.py 8 --seal tube    # after a review: seal its entry in reviews.toml
    python3 tools/reviews.py book             # the labels "proved" of the textbook, in the same way

Lean checks that a statement is proved. Whether it says what the paper says is a question that no
program settles, so a referee answers it, as `docs/verification.md` describes. This script keeps
the answer. A paper's `reviews.toml` has a `[[review]]` for every numbered result, with

- `result`: its key in `paper/numbered.py`;
- `verdict`: "holds"; or "error" (it is false or the proof is), "gap" (a step is not justified),
  "omission" (the text leaves out what the reader needs) or "incomplete" (not fully checked). Only
  "holds" passes;
- `tried`: how the referee tried to break the printed statement, before seeing the Lean one;
- `compared`: what each printed condition and conclusion is in Lean, and every difference;
- `unchecked`: what the referee did not check, if anything;
- `untried`: only where no test can try the printed statement, why not;
- `by` and `date`: who reviewed it, and when;
- `person`: the date on which a person read the printed statement beside the Lean one, if one has;
- `words` and `lean`: the seals, a fingerprint of the printed statement and proof, and one of the
  Lean statements with every definition they rest on. When one side changes, its seal no longer
  fits, and the changed side is compared again with the other. The comments in Lean are in neither
  seal: they explain the code and are no part of a result.

Every result also needs a test `test_<key>` in `numerics/tests/test_statements.py`. It draws cases
from the conditions as they are printed, no more and no fewer, and tries to break the conclusion.

A paper may say that its author has reviewed it only when every review has a `person`.

A paper whose status is "in progress" may have problems. A finished paper may not.

In the textbook of `drafts/textbook` a result is a label "proved". Its key is the page and the
heading above the label, the printed text is what the label stands for, and the Lean statements are
those that it names, from `data/lean.json`. It needs no random test.

Standard library only, so it runs with any Python from 3.11.
"""

import argparse
import ast
import hashlib
import json
import re
import sys
import tomllib
from abc import ABC, abstractmethod
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field
from pathlib import Path

import book
from links import called, equations, tree
from papers import REPOSITORY, Paper, papers

VERDICTS = ("holds", "error", "gap", "omission", "incomplete")
NEEDED = ("result", "verdict", "tried", "compared", "by", "date", "words", "lean")
SEALED = {
    "words": "the printed words have changed since the review",
    "lean": "the Lean statement or a definition has changed since the review",
}
OPTIONAL = ("unchecked", "untried", "person")
PRINTED = ("statement", "line", "brief")
EQUATION = re.compile(r"@(eq:[\w-]+)")
RESTS_ON = re.compile(r"^Rests on: (.*)\.$", re.M)
CODE = re.compile(r"^```lean\n(.*?)^```$", re.M | re.S)
LEAD = re.compile(r"(\*+)(.+?)\1")
# The notice of the kits up to v2 says it as well. JOINT is between two strings of one sentence.
READ_BY_AUTHOR = re.compile(r"\bauthor\b[^.]*\bhas\s+reviewed\b|\bopening\.notice\(")
JOINT = re.compile(r"\"\s*,?\s*f?\"")


@dataclass
class Printed:
    """What a paper prints for one numbered result, and the IDs of its Lean statements."""

    lean: tuple[str, ...]
    head: list[str]
    statement: list[str] = field(default_factory=list)
    proof: list[str] = field(default_factory=list)
    equations: list[str] = field(default_factory=list)
    stated: int = 0  # how often a section states it
    elsewhere: list[str] = field(default_factory=list)  # names in it whose text stands elsewhere

    @property
    def texts(self) -> list[str]:
        proof = self.proof or ["(The paper prints no proof or derivation.)"]
        return [*self.head, *self.statement, *proof, *self.equations]


class Labelled(Printed):
    """What a label of the textbook stands for. Its proof stands on the page, in steps."""

    @property
    def texts(self) -> list[str]:
        return self.statement


def _text(node: ast.expr) -> str:
    """An argument as the reader sees it. What the code puts in stays as code, in braces."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return " ".join(node.value.split())
    if isinstance(node, ast.JoinedStr):
        parts = [
            p.value if isinstance(p, ast.Constant) else "{" + ast.unparse(p.value) + "}"
            for p in node.values
        ]
        return " ".join("".join(parts).split())
    return "{" + ast.unparse(node) + "}"


def _elsewhere(node: ast.expr) -> list[str]:
    """What the code puts into a statement, other than the name of a result. The seal would hold the
    name of such a text and not the text."""
    parts = node.values if isinstance(node, ast.JoinedStr) else [node]
    values = [p.value if isinstance(p, ast.FormattedValue) else p for p in parts]
    return [
        ast.unparse(value)
        for value in values
        if not isinstance(value, ast.Constant) and called(value) not in ("name", "number")
    ]


def _literal(node: ast.expr) -> object:
    """The value of a literal. Unlike `ast.literal_eval` it reads a tuple with a `*(...)` in it."""
    if isinstance(node, ast.Tuple):
        return tuple(
            value
            for item in node.elts
            for value in (
                _literal(item.value) if isinstance(item, ast.Starred) else [_literal(item)]
            )
        )
    return ast.literal_eval(node)


def _keyword(call: ast.Call, name: str) -> ast.expr | None:
    return next((k.value for k in call.keywords if k.arg == name), None)


def printed(paper: Paper) -> dict[str, Printed]:
    """What the paper prints for each numbered result: its title, its statement, the proof, and the
    equations that these cite. A proof belongs to the result that its `head` names, or else to the
    statement before it. A paragraph that opens with the name of a result in italics or bold is a
    derivation of it, and so is what follows a heading that is made from its key."""
    found: dict[str, Printed] = {}
    for node in ast.walk(tree(paper.folder / "paper" / "numbered.py")):
        if called(node) == "Result":
            by_hand = _keyword(node, "by_hand")
            key, kind, title, lean = (_literal(argument) for argument in node.args[:4])
            others = [*node.args[4:], *([by_hand] * bool(by_hand))]
            head = f"{kind}: {title}. Lean: {', '.join(lean) or 'none'}"
            found[key] = Printed(tuple(lean), [head, *map(_text, others)])
    for path in sorted((paper.folder / "paper").rglob("*.py")):
        for block in ast.walk(tree(path)):
            if isinstance(block, ast.List):
                _read_block(_content(block.elts), found)
    labelled = {label: " ".join(text.split()) for label, text in equations(paper) if label}
    for result in found.values():
        cited = dict.fromkeys(EQUATION.findall(" ".join(result.texts)))
        result.equations = [f"{label}: {labelled[label]}" for label in cited if label in labelled]
    return found


def _content(items: Iterable[ast.expr]) -> Iterator[ast.expr]:
    """What a list of a section prints, in order, with the results inside `bullets(...)` or another
    such frame taken out of it."""
    for item in items:
        inside = item.args if isinstance(item, ast.Call) else []
        framed = any(called(argument) in (*PRINTED, "proof") for argument in inside)
        yield from _content(inside) if framed else [item]


def _named(node: ast.expr) -> list[str]:
    """The keys of the results that a text names."""
    return [_literal(n.args[0]) for n in ast.walk(node) if called(n) in ("name", "number")]


def _derived(item: ast.expr, keys: Iterable[str]) -> list[str]:
    """The results that an item opens a derivation of: a paragraph names them in a lead in italics
    or bold, and a call that makes a heading takes their keys."""
    if called(item) == "text":
        lead = LEAD.match(" ".join(_text(argument) for argument in item.args))
        return _named(ast.parse("f" + repr(lead[2]), mode="eval").body) if lead else []
    given = item.args if isinstance(item, ast.Call) else []
    return [a.value for a in given if isinstance(a, ast.Constant) and a.value in keys]


def _read_block(items: Iterable[ast.expr], found: dict[str, Printed]) -> None:
    """Add what a list of a section prints. A proof that is opened with `end=False` runs on, over
    text and equations, to its `closing`, and a derivation to that of another result, the next
    heading or the next statement."""
    last, proving, runs_on = None, [], False
    for item in items:
        name = called(item)
        if name in PRINTED:
            last, runs_on = _literal(item.args[0]), False
            said = [*item.args[1:], *(k.value for k in item.keywords)]
            found[last].statement += [_text(argument) for argument in said]
            found[last].elsewhere += [name for argument in said for name in _elsewhere(argument)]
            found[last].stated += 1
            continue
        derived = _derived(item, found.keys())
        if name == "proof":
            named = _named(_keyword(item, "head") or ast.Constant(""))
            proving = [key for key in named or [last] if key in found]
            runs_on = isinstance(end := _keyword(item, "end"), ast.Constant) and not end.value
        elif derived:
            proving, runs_on = list(dict.fromkeys(derived)), True
        elif not runs_on or _text(item).startswith("#"):
            runs_on = False
            continue
        words = item.args if isinstance(item, ast.Call) else [item]
        for key in proving:
            found[key].proof.append(
                "Proof. " * (name == "proof") + " ".join(_text(argument) for argument in words)
            )
        runs_on = runs_on and name != "closing"


def lean_record(paper: Paper) -> tuple[dict[str, str], list[str]]:
    """The entries of statements.md: of a numbered statement by its ID, of a definition by its
    name. An ID that several statements share has one entry with all of them. The second answer
    names those: a paper would list only one of them."""
    entries: dict[str, str] = {}
    shared = []
    page = paper.folder / "statements.md"
    for section in re.split(r"^(?=###? )", page.read_text(encoding="utf-8"), flags=re.M):
        head = re.match(r"### (?:(\w+): )?`([^`]+)`", section)
        if head:
            key = head[1] or head[2]
            text = re.sub(r"^(?:Applied in|Conditions:) .*\n\n", "", section, flags=re.M).strip()
            if key in entries:
                shared.append(key)
            entries[key] = f"{entries[key]}\n\n{text}" if key in entries else text
    return entries, shared


class Reviews(ABC):
    """The reviews in one folder, and what each of them is about. `printed` has the results by their
    keys."""

    finished = False  # a finished work may have no problems
    printed: dict[str, Printed]

    def __init__(self, folder: Path) -> None:
        self.folder = folder
        self.path = folder / "reviews.toml"
        self.entries = (
            tomllib.loads(self.path.read_text(encoding="utf-8")).get("review", [])
            if self.path.exists()
            else []
        )

    @abstractmethod
    def compared(self, key: str) -> str:
        """The Lean statements of a result, and every definition that they rest on, as `CODE`, each
        with its comment."""

    def untested(self, key: str) -> Iterator[str]:
        """What is wrong with the random test of a result."""
        return iter(())

    def seals(self, key: str) -> dict[str, str]:
        """The fingerprints of the two sides of a comparison, by the keys of `SEALED`."""
        sides = {"words": self.printed[key].texts, "lean": CODE.findall(self.compared(key))}
        return {
            name: hashlib.sha256("\n".join(side).encode()).hexdigest()[:16]
            for name, side in sides.items()
        }

    def problems(self) -> Iterator[str]:
        reviewed = [entry.get("result") for entry in self.entries]
        for key in self.printed:
            if reviewed.count(key) != 1:
                yield f"{key!r} has {reviewed.count(key)} reviews instead of one"
        for entry in self.entries:
            yield from (f"{entry.get('result')!r}: {problem}" for problem in self._wrong(entry))

    def _wrong(self, entry: dict) -> Iterator[str]:
        key = entry.get("result")
        missing = [field for field in NEEDED if not entry.get(field)]
        unknown = sorted(set(entry) - set(NEEDED) - set(OPTIONAL))
        if missing or unknown:
            yield f"fields missing: {missing}, unknown: {unknown}"
        if key not in self.printed:
            yield "there is no such numbered result"
            return
        if entry.get("verdict") not in VERDICTS:
            yield f"the verdict is one of {', '.join(VERDICTS)}"
        elif entry["verdict"] != "holds":
            yield f"the referee's verdict is {entry['verdict']!r}: {entry.get('compared')}"
        yield from (SEALED[name] for name, s in self.seals(key).items() if entry.get(name) != s)
        if not entry.get("untried"):
            yield from self.untested(key)

    def write_seals(self, key: str) -> None:
        """Put the seals into the review of one result."""
        if not self.printed[key].stated:
            sys.exit(f"the statement of {key!r} is not in the paper, so there is nothing to seal")
        text = self.path.read_text(encoding="utf-8")
        blocks = re.split(r"^(?=\[\[review\]\])", text, flags=re.M)
        for index, block in enumerate(blocks):
            if re.search(rf"^result = [\"']{re.escape(key)}[\"']$", block, re.M):
                block = re.sub(rf"^(?:{'|'.join(SEALED)}) = .*\n", "", block, flags=re.M)
                seals = [f'{name} = "{seal}"' for name, seal in self.seals(key).items()]
                blocks[index] = "\n".join([block.rstrip("\n"), *seals, ""])
                if index < len(blocks) - 1:
                    blocks[index] += "\n"
                self.path.write_text("".join(blocks), encoding="utf-8")
                return
        sys.exit(f"write a [[review]] with result = {key!r} in {self.path} first")

    def blind(self, key: str) -> str:
        """The printed text of a result. It says so if the paper prints no proof of it."""
        return "\n\n".join(self.printed[key].texts)

    def sheet(self, key: str) -> str:
        return f"# As printed\n\n{self.blind(key)}\n\n# As Lean has it\n\n{self.compared(key)}"


class PaperReviews(Reviews):
    """The reviews of the numbered results of a paper."""

    def __init__(self, paper: Paper) -> None:
        super().__init__(paper.folder)
        self.finished = paper.status == "finished"
        self.printed = printed(paper)
        self.lean, self.shared = lean_record(paper)
        tests = paper.folder / "numerics" / "tests" / "test_statements.py"
        nodes = ast.walk(tree(tests)) if tests.exists() else ()
        self.tests = {n.name: n for n in nodes if isinstance(n, ast.FunctionDef)}

    def compared(self, key: str) -> str:
        statements = [
            self.lean.get(i, f"{i} is not in statements.md") for i in self.printed[key].lean
        ]
        named = {
            name
            for statement in statements
            for line in RESTS_ON.findall(statement)
            for name in re.findall(r"`([^`]+)`", line)
        }
        return "\n\n".join([*statements, *(self.lean[name] for name in sorted(named))])

    def problems(self) -> Iterator[str]:
        yield from (f"two Lean statements have the ID {name}" for name in self.shared)
        for key, result in self.printed.items():
            if result.stated != 1:
                yield f"{key!r} is stated {result.stated} times in the text, not once"
            elif not result.proof:
                yield f"{key!r} has no proof or derivation in the text"
            for name in result.elsewhere:
                yield f"{key!r}: write the text of {name!r} into the statement. No seal can hold it"
        yield from super().problems()
        if not (self.entries and all(entry.get("person") for entry in self.entries)):
            for path in sorted((self.folder / "paper").rglob("*.py")):
                if READ_BY_AUTHOR.search(JOINT.sub(" ", path.read_text(encoding="utf-8"))):
                    yield f"{path.name} says that the author has reviewed it, and no review does"

    def untested(self, key: str) -> Iterator[str]:
        if self.test(key) not in self.tests:
            yield f"no {self.test(key)} in numerics/tests/test_statements.py tries to break it"
        elif not self.asserts(self.test(key)):
            yield f"{self.test(key)} asserts nothing"

    def asserts(self, name: str) -> bool:
        """Whether a test asserts something, itself or through functions of its file."""
        seen, ahead = {name}, [name]
        while ahead:
            inside = list(ast.walk(self.tests[ahead.pop()]))
            if any(isinstance(node, ast.Assert) for node in inside):
                return True
            new = {called(node) for node in inside} & set(self.tests) - seen
            seen |= new
            ahead += new
        return False

    @staticmethod
    def test(key: str) -> str:
        return "test_" + key.replace("-", "_")


class BookReviews(Reviews):
    """The reviews of the labels "proved" of the textbook."""

    def __init__(self) -> None:
        super().__init__(book.BOOK)
        labels, _ = book.claims()
        self.printed = {
            label.key: Labelled(label.theorems, [], [label.text], stated=1) for label in labels
        }
        self.lean = json.loads(book.STORE.read_text(encoding="utf-8"))

    def compared(self, key: str) -> str:
        theorems = [self.lean[name] for name in self.printed[key].lean]
        below = sorted({name for theorem in theorems for name in theorem["rests"]})
        return "\n\n".join(
            f"{said['doc']}\n\n```lean\n{said['statement']}\n```"
            for said in (*theorems, *(self.lean[name] for name in below))
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("works", nargs="*", help="numbers of papers, or book; default all")
    parser.add_argument("--sheet", metavar="KEY", help="print the text and the Lean statements")
    parser.add_argument("--blind", metavar="KEY", help="print only the text")
    parser.add_argument(
        "--seal", metavar="KEY", nargs="+", help="seal the reviews of these results"
    )
    options = parser.parse_args()
    works = {str(p.number): lambda p=p: PaperReviews(p) for p in papers()} | {"book": BookReviews}
    if unknown := set(options.works) - set(works):
        sys.exit(f"no such work: {unknown}. There are {', '.join(works)}")
    chosen = [works[name] for name in options.works or works]
    keys = [*(options.seal or []), *filter(None, [options.sheet, options.blind])]
    if keys:
        if len(chosen) != 1:
            sys.exit("name the one work that has this result")
        reviews = chosen[0]()
        if unknown := set(keys) - set(reviews.printed):
            sys.exit(f"no such result: {unknown}. There are {', '.join(reviews.printed)}")
        if options.sheet:
            print(reviews.sheet(options.sheet))
        elif options.blind:
            print(reviews.blind(options.blind))
        else:
            for key in options.seal:
                reviews.write_seals(key)
        return
    failed = False
    for work in chosen:
        reviews = work()
        problems = list(reviews.problems())
        failed |= bool(problems) and reviews.finished
        by_person = sum(bool(entry.get("person")) for entry in reviews.entries)
        print(
            f"{reviews.folder.relative_to(REPOSITORY)}: {len(reviews.printed)} results, "
            f"{len(reviews.entries)} reviewed, {by_person} of them read by a person; "
            f"{len(problems)} problems"
        )
        print("".join(f"  {problem}\n" for problem in problems), end="")
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
