"""Check that every numbered result of a paper has been reviewed as it stands now.

    python3 tools/reviews.py                  # every paper: fail on a missing or an old review
    python3 tools/reviews.py 8                # Part VIII only
    python3 tools/reviews.py 8 --sheet tube   # what a referee compares: the printed text, and Lean
    python3 tools/reviews.py 8 --blind tube   # only the printed text, for the first pass
    python3 tools/reviews.py 8 --seal tube    # after a review: seal its entry in reviews.toml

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
- `seal`: a fingerprint of all that was compared: the printed statement and proof, the Lean
  statements, and every definition they rest on. When one of them changes, the seal no longer fits
  and the result has to be reviewed again.

Every result also needs a test `test_<key>` in `numerics/tests/test_statements.py`. It draws cases
from the conditions as they are printed, no more and no fewer, and tries to break the conclusion.

A paper whose status is "in progress" may have problems. A finished paper may not.

Standard library only, so it runs with any Python from 3.11.
"""

import argparse
import ast
import hashlib
import re
import sys
import tomllib
from collections.abc import Iterator

from links import called, equations, tree
from papers import PAPERS, Paper, papers

VERDICTS = ("holds", "error", "gap", "omission", "incomplete")
NEEDED = ("result", "verdict", "tried", "compared", "by", "date", "seal")
OPTIONAL = ("unchecked", "untried", "person")
PRINTED = ("statement", "line")
EQUATION = re.compile(r"@(eq:[\w-]+)")
RESTS_ON = re.compile(r"^Rests on: (.*)\.$", re.M)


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


def printed(paper: Paper) -> dict[str, list[str]]:
    """What the paper prints for each numbered result: its title, its statement, the proof, and the
    equations that these cite. A proof belongs to the result that its `head` names, or else to the
    statement before it."""
    found: dict[str, list[str]] = {}
    for node in ast.walk(tree(paper.folder / "paper" / "numbered.py")):
        if called(node) == "Result":
            by_hand = _keyword(node, "by_hand")
            key, kind, title, lean = (_literal(field) for field in node.args[:4])
            found[key] = [f"{kind}: {title}. Lean: {', '.join(lean) or 'none'}"]
            found[key] += [_text(field) for field in [*node.args[4:], *([by_hand] * bool(by_hand))]]
    for path in sorted((paper.folder / "paper").rglob("*.py")):
        for block in ast.walk(tree(path)):
            if isinstance(block, ast.List):
                _read_block(block, found)
    labelled = {label: " ".join(text.split()) for label, text in equations(paper) if label}
    for texts in found.values():
        cited = dict.fromkeys(EQUATION.findall(" ".join(texts)))
        texts += [f"{label}: {labelled[label]}" for label in cited if label in labelled]
    return found


def _read_block(block: ast.List, found: dict[str, list[str]]) -> None:
    """Add what a list of a section prints. A proof that is opened with `end=False` runs on, over
    text and equations, to its `closing`."""
    last, proving, open_proof = None, [], False
    for item in block.elts:
        name = called(item)
        if name in PRINTED:
            last, open_proof = _literal(item.args[0]), False
            found[last] += [_text(argument) for argument in item.args[1:]]
            continue
        if name == "proof":
            named = [
                _literal(node.args[0])
                for node in ast.walk(_keyword(item, "head") or ast.Constant(""))
                if called(node) in ("name", "number")
            ]
            proving = [key for key in named or [last] if key in found]
            open_proof = isinstance(end := _keyword(item, "end"), ast.Constant) and not end.value
        elif not open_proof:
            continue
        words = item.args if isinstance(item, ast.Call) else [item]
        for key in proving:
            found[key].append("Proof. " * (name == "proof") + " ".join(_text(a) for a in words))
        open_proof = open_proof and name != "closing"


def lean_record(paper: Paper) -> dict[str, str]:
    """The entries of statements.md: of a numbered statement by its ID, of a definition by its
    name. An ID that several statements share has one entry with all of them."""
    entries: dict[str, str] = {}
    page = paper.folder / "statements.md"
    for section in re.split(r"^(?=###? )", page.read_text(encoding="utf-8"), flags=re.M):
        head = re.match(r"### (?:(\w+): )?`([^`]+)`", section)
        if head:
            key = head[1] or head[2]
            text = re.sub(r"^Applied in .*\n\n", "", section, flags=re.M).strip()
            entries[key] = f"{entries[key]}\n\n{text}" if key in entries else text
    return entries


class Reviews:
    """The reviews of one paper, and what each of them is about."""

    def __init__(self, paper: Paper) -> None:
        self.paper = paper
        self.path = paper.folder / "reviews.toml"
        self.entries = (
            tomllib.loads(self.path.read_text(encoding="utf-8")).get("review", [])
            if self.path.exists()
            else []
        )
        self.printed = printed(paper)
        self.lean = lean_record(paper)
        tests = paper.folder / "numerics" / "tests" / "test_statements.py"
        self.tests = (
            {n.name for n in ast.walk(tree(tests)) if isinstance(n, ast.FunctionDef)}
            if tests.exists()
            else set()
        )

    def lean_ids(self, key: str) -> list[str]:
        ids = self.printed[key][0].rpartition("Lean: ")[2]
        return [] if ids == "none" else ids.split(", ")

    def compared(self, key: str) -> str:
        """The Lean statements of a result, and every definition that they rest on."""
        statements = [self.lean.get(i, f"{i} is not in statements.md") for i in self.lean_ids(key)]
        named = {
            name
            for statement in statements
            for line in RESTS_ON.findall(statement)
            for name in re.findall(r"`([^`]+)`", line)
        }
        return "\n\n".join([*statements, *(self.lean[name] for name in sorted(named))])

    def seal(self, key: str) -> str:
        everything = "\n".join([*self.printed[key], self.compared(key)])
        return hashlib.sha256(everything.encode()).hexdigest()[:16]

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
        if entry.get("seal") != self.seal(key):
            yield "the text, the Lean statement or a definition has changed since the review"
        if self.test(key) not in self.tests and not entry.get("untried"):
            yield f"no {self.test(key)} in numerics/tests/test_statements.py tries to break it"

    @staticmethod
    def test(key: str) -> str:
        return "test_" + key.replace("-", "_")

    def write_seal(self, key: str) -> None:
        """Put the seal into the review of one result."""
        text = self.path.read_text(encoding="utf-8")
        blocks = re.split(r"^(?=\[\[review\]\])", text, flags=re.M)
        for index, block in enumerate(blocks):
            if re.search(rf"^result = [\"']{re.escape(key)}[\"']$", block, re.M):
                block = re.sub(r"^seal = .*\n", "", block, flags=re.M).rstrip("\n")
                last = "\n" if index == len(blocks) - 1 else "\n\n"
                blocks[index] = f'{block}\nseal = "{self.seal(key)}"{last}'
                self.path.write_text("".join(blocks), encoding="utf-8")
                return
        sys.exit(f"write a [[review]] with result = {key!r} in {self.path} first")

    def blind(self, key: str) -> str:
        return "\n\n".join(self.printed[key])

    def sheet(self, key: str) -> str:
        return f"# As printed\n\n{self.blind(key)}\n\n# As Lean has it\n\n{self.compared(key)}"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("numbers", nargs="*", type=int)
    parser.add_argument("--sheet", metavar="KEY", help="print the text and the Lean statements")
    parser.add_argument("--blind", metavar="KEY", help="print only the text")
    parser.add_argument(
        "--seal", metavar="KEY", nargs="+", help="seal the reviews of these results"
    )
    options = parser.parse_args()
    chosen = [p for p in papers() if not options.numbers or p.number in options.numbers]
    keys = [*(options.seal or []), *filter(None, [options.sheet, options.blind])]
    if keys:
        if len(chosen) != 1:
            sys.exit("name the one paper that has this result")
        reviews = Reviews(chosen[0])
        if unknown := set(keys) - set(reviews.printed):
            sys.exit(f"no such result: {unknown}. There are {', '.join(reviews.printed)}")
        if options.sheet:
            print(reviews.sheet(options.sheet))
        elif options.blind:
            print(reviews.blind(options.blind))
        else:
            for key in options.seal:
                reviews.write_seal(key)
        return
    failed = False
    for paper in chosen:
        reviews = Reviews(paper)
        problems = list(reviews.problems())
        failed |= bool(problems) and paper.status == "finished"
        by_person = sum(bool(entry.get("person")) for entry in reviews.entries)
        print(
            f"{paper.folder.relative_to(PAPERS)}: {len(reviews.printed)} results, "
            f"{len(reviews.entries)} reviewed, {by_person} of them read by a person; "
            f"{len(problems)} problems"
        )
        print("".join(f"  {problem}\n" for problem in problems), end="")
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
