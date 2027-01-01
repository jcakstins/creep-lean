"""Report what Lean has proved, and write it down as Lean reads it.

Run after `lake build`, from anywhere:

    python3 tools/statements.py                 # every paper: a status table
    python3 tools/statements.py 6               # Part VI only
    python3 tools/statements.py --write         # also rewrite each paper's statements.md
    python3 tools/statements.py --all-proved    # fail unless every theorem is proved
    python3 tools/statements.py --all-applied   # fail unless each finished paper applies its own
    python3 tools/statements.py --current       # fail unless statements.md is what Lean says now

A theorem counts as proved when it rests on nothing but Lean's three standard axioms (propext,
Classical.choice, Quot.sound). If `sorryAx` appears, the theorem, or something it uses, still
contains `sorry`. Any other axiom (one declared in this project, or the compiler-trusting axioms
behind `native_decide`) also counts as not proved and is named. This is Lean's own account of what
has been checked, so it cannot be fooled by a proof that merely compiles.

A theorem says nothing if its hypotheses contradict each other. So a paper's `Example` namespace
holds written-out cases, and every numbered statement with a hypothesis on a function, on all values
of something or on a condition of the series has to be used by one of them, directly or through
another theorem. An example has no such hypothesis itself, so it shows that the statement's
hypotheses can all hold at once.

A paper's statements.md is the record of what its Lean statements say. It gives each numbered
statement as Lean reads it, not as the file writes it, so nothing stays hidden in a `variable` line
or an implicit argument. It gives every definition of the series that a statement rests on, and
names the functions in a statement to which Lean gives a value where mathematics has none. Reviews
work from this file (`docs/verification.md`). It is generated: edit the Lean files, not that file.

`declarations.lean` reads all of this from Lean. Standard library only, so this script runs with
any Python from 3.11.
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

from papers import ROOT, Paper, lean_modules, papers

READER = Path(__file__).parent / "declarations.lean"
AXIOMS, DECLARATION = "axioms|", "json|"  # how its lines begin
# A numbered statement's docstring starts with its ID in bold, for example `**B4.**`.
STATEMENT_ID = re.compile(r"\s*\*\*([A-Z]\d+[a-z]?)\b")


@dataclass(frozen=True)
class Declaration:
    """What Lean says of one declaration of the series. Those that Lean derives by itself, such as
    the projections of a structure, have no `kind` and no text."""

    name: str  # "Part7.Solid.exists_history"
    module: str  # "Part7.Existence". Empty for what a test has planted
    conditions: bool  # a hypothesis could contradict another one unseen
    uses: tuple[str, ...]  # declarations of the series, and axioms beyond Lean's three, it names
    kind: str = ""  # "theorem", "def", "structure" or "inductive"
    line: int = 0
    doc: str = ""
    statement: str = ""  # as Lean reads it, without a proof
    needs: tuple[str, ...] = ()  # every condition in the statement, also those in its conclusion
    mentions: tuple[str, ...] = ()  # declarations of the series that the statement names
    traps: tuple[str, ...] = ()  # functions that have a value in Lean where mathematics has none
    inside: bool = False  # such a hypothesis stands inside the conclusion
    named: tuple[str, ...] = ()  # theorems that it uses without giving them their conditions

    @property
    def root(self) -> str:
        """The root module of its library."""
        return self.module.partition(".")[0]

    @property
    def needs_case(self) -> bool:
        """Whether nobody can see that its conditions can all hold at once."""
        return self.conditions or self.inside

    @property
    def applies(self) -> bool:
        """Whether it stands in an `Example` namespace, where the cases with numbers are."""
        return "Example" in self.name.split(".")[:-1]

    @property
    def id(self) -> str | None:
        """The ID of a numbered statement."""
        numbered = STATEMENT_ID.match(self.doc) if self.kind == "theorem" else None
        return numbered[1] if numbered else None


class Record:
    """Everything Lean says of some libraries and of those that they build on. `axioms` are those
    beyond Lean's own three that some theorem rests on. What a test plants has no module."""

    def __init__(
        self, roots: Iterable[str], declarations: Iterable[Declaration], axioms: Iterable[str]
    ) -> None:
        self.roots = {*roots, ""}
        self.declarations = {declaration.name: declaration for declaration in declarations}
        self.examples = self._applied()
        self.beyond = {axiom: self._resting_on(axiom) for axiom in axioms}
        if outside := [axiom for axiom, names in self.beyond.items() if not names]:
            sys.exit(f"Mathlib rests on {', '.join(outside)}")

    def axioms(self, theorem: Declaration) -> list[str]:
        """The axioms beyond Lean's own three that a theorem rests on. A proved one has none."""
        return [axiom for axiom, names in self.beyond.items() if theorem.name in names]

    def _resting_on(self, axiom: str) -> set[str]:
        """Every declaration that names an axiom, or names one that does, and so on."""
        users = defaultdict(set)
        for declaration in self.declarations.values():
            for name in declaration.uses:
                users[name].add(declaration.name)
        found, ahead = set(), [axiom]
        while ahead:
            new = users[ahead.pop()] - found
            found |= new
            ahead += new
        return found

    @property
    def theorems(self) -> list[Declaration]:
        """The theorems of these libraries, in the order of their files."""
        own = [
            d for d in self.declarations.values() if d.kind == "theorem" and d.root in self.roots
        ]
        return sorted(own, key=lambda d: (d.module, d.line))

    def _applied(self) -> dict[str, str]:
        """Every declaration that an example uses, with the first such example."""
        found = {}
        for example in self.theorems:
            if not example.applies or example.conditions:
                continue
            ahead = [example.name]
            while ahead:
                user = self.declarations[ahead.pop()]
                for name in user.uses:
                    if name in self.declarations and name not in (*found, *user.named):
                        found[name] = example.name
                        ahead.append(name)
        return found

    def definitions(self, statement: Declaration) -> list[Declaration]:
        """Every definition of the series that a statement rests on, in the order of the files."""
        found, ahead = {}, [statement]
        while ahead:
            for mentioned in ahead.pop().mentions:
                # a constructor or a projection stands for its structure
                name = mentioned
                while name and not (name in self.declarations and self.declarations[name].kind):
                    name = name.rpartition(".")[0]
                if not name:
                    sys.exit(f"{statement.name} rests on {mentioned}, which has no text")
                if name not in found and self.declarations[name].kind != "theorem":
                    found[name] = self.declarations[name]
                    ahead.append(found[name])
        return sorted(found.values(), key=lambda d: (d.module, d.line))


class PaperRecord(Record):
    """The record of one paper, and its statements.md."""

    def __init__(self, paper: Paper, *said: Iterable) -> None:
        super().__init__([paper.library], *said)
        self.paper = paper

    @property
    def numbered(self) -> list[Declaration]:
        return [theorem for theorem in self.theorems if theorem.id]

    def proved(self) -> int:
        """How many numbered statements are proved."""
        return sum(not self.axioms(statement) for statement in self.numbered)

    def page(self) -> str:
        """The paper's statements.md."""
        numbered = self.numbered
        lines = [
            f"# {self.paper.title}: numbered statements (generated)",
            "",
            "Generated by `python3 tools/statements.py --write`. Do not edit: change the Lean",
            "files and regenerate. Each entry gives a statement's description and what Lean has",
            "checked, as Lean reads it, with every variable and every hypothesis.",
            "",
            f"{self.proved()} of {len(numbered)} numbered statements are machine-checked. *Applied "
            "in* names an",
            "example that uses the statement on a written-out case, so its hypotheses can all hold",
            "at once. *Look at* names functions to which Lean gives a value where mathematics has",
            "none, such as a division by zero. *Rests on* names the definitions that the statement",
            "uses. They are at the end. *Conditions* repeats every condition in the statement, and",
            "`tools/claims.py` reads it.",
            "",
        ]
        definitions = {}
        file = None
        for statement in numbered:
            if statement.module != file:
                file = statement.module
                lines += [f"## `lean/{file.replace('.', '/')}.lean`", ""]
            used = self.definitions(statement)
            definitions |= {d.name: d for d in used}
            lines += [*self._entry(statement, used), ""]
        lines += ["## Definitions", ""]
        for definition in sorted(definitions.values(), key=lambda d: (d.module, d.line)):
            lines += [f"### `{definition.name}`", ""]
            lines += [definition.doc.strip(), ""] if definition.doc else []
            lines += _look_at(definition)
            lines += ["```lean", definition.statement, "```", ""]
        return "\n".join(line.rstrip() for line in lines).rstrip() + "\n"

    def _entry(self, statement: Declaration, used: list[Declaration]) -> list[str]:
        name = statement.name.partition(".")[2]
        verdict = "**not proved**" if self.axioms(statement) else "proved"
        lines = [f"### {statement.id}: `{name}` ({verdict})", "", statement.doc.strip(), ""]
        if example := self.examples.get(statement.name):
            lines += [f"Applied in `{example}`.", ""]
        lines += _look_at(statement)
        if used:
            lines += ["Rests on: " + ", ".join(f"`{d.name}`" for d in used) + ".", ""]
        if needs := dict.fromkeys(" ".join(need.split()) for need in statement.needs):
            lines += ["Conditions: " + "; ".join(f"`{need}`" for need in needs) + ".", ""]
        return [*lines, "```lean", statement.statement, "```"]


def _look_at(declaration: Declaration) -> list[str]:
    return [f"Look at: {', '.join(declaration.traps)}.", ""] if declaration.traps else []


def read(paper: Paper, planted: str = "") -> PaperRecord:
    """Ask Lean about a paper."""
    return PaperRecord(paper, *ask([paper.library], planted))


def ask(roots: Iterable[str], planted: str = "") -> tuple[list[Declaration], list[str]]:
    """What Lean says of the declarations of some libraries, and the axioms beyond its own three.
    `planted` is Lean code to add to them, for the tests of this script."""
    imports = "\n".join(f"import {root}" for root in roots)
    names = ", ".join(f"`{module}" for module in lean_modules())
    modules = f"def Reader.modules : List Lean.Name := [{names}]"
    source = f"{imports}\n{planted}\n{modules}\n{READER.read_text(encoding='utf-8')}"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8") as query:
        query.write(source)
        query.flush()
        lean = subprocess.run(
            ["lake", "env", "lean", query.name], cwd=ROOT, capture_output=True, text=True
        )
    said = lean.stdout.splitlines()
    if lean.returncode != 0:
        errors = "\n".join(line for line in said if not line.startswith((AXIOMS, DECLARATION)))
        sys.exit(f"Lean failed:\n{errors[-4000:]}{lean.stderr}")
    declarations, axioms = [], None
    for line in said:
        if line.startswith(AXIOMS):
            axioms = json.loads(line.removeprefix(AXIOMS))
        elif line.startswith(DECLARATION):
            fields = json.loads(line.removeprefix(DECLARATION))
            lists = {key: tuple(value) for key, value in fields.items() if isinstance(value, list)}
            declarations.append(Declaration(**(fields | lists)))
    if axioms is None:
        sys.exit("Lean did not say which axioms the theorems rest on")
    return declarations, axioms


@dataclass(frozen=True)
class Report:
    """What is wrong with one paper, by the option that forbids it."""

    unproved: list[str]
    never_applied: list[str]
    outdated: bool


def report(record: PaperRecord, write: bool) -> Report:
    """Print the status of one paper and say what is wrong with it."""
    theorems, numbered = record.theorems, record.numbered
    print(f"== {record.paper.folder.name}: {len(theorems)} theorems")
    for statement in numbered:
        beyond = ", ".join(record.axioms(statement))
        name = statement.name.partition(".")[2]
        verdict = f"NOT PROVED (rests on {beyond})" if beyond else "proved"
        print(f"{statement.id:4s} {name:46s} {verdict}")
    never = [s.id for s in numbered if s.needs_case and s.name not in record.examples]
    print(
        f"numbered statements: {sum(not record.axioms(s) for s in numbered)}/{len(numbered)} proved"
    )
    print("not applied in an example: " + (" ".join(never) or "none"))
    page, text = record.paper.folder / "statements.md", record.page()
    if write:
        page.write_text(text, encoding="utf-8")
        print(f"wrote {page.relative_to(ROOT)}")
    return Report(
        unproved=[theorem.id or theorem.name for theorem in theorems if record.axioms(theorem)],
        never_applied=never,
        outdated=not page.exists() or page.read_text(encoding="utf-8") != text,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("numbers", type=int, nargs="*", help="the parts to report; default all")
    parser.add_argument("--write", action="store_true", help="rewrite each statements.md")
    parser.add_argument("--all-proved", action="store_true", help="fail unless all are proved")
    parser.add_argument("--all-applied", action="store_true", help="fail unless all are applied")
    parser.add_argument("--current", action="store_true", help="fail if a statements.md is old")
    options = parser.parse_args()
    wrong = []
    for paper in papers():
        if options.numbers and paper.number not in options.numbers:
            continue
        found = report(read(paper), options.write)
        if options.all_proved and found.unproved:
            wrong.append(f"Part {paper.number}: not proved: {', '.join(found.unproved)}")
        if options.all_applied and found.never_applied and paper.status == "finished":
            wrong.append(f"Part {paper.number}: never applied: {', '.join(found.never_applied)}")
        if options.current and found.outdated:
            wrong.append(f"Part {paper.number}: statements.md is not what Lean says now")
    if wrong:
        sys.exit("\n".join(wrong))


if __name__ == "__main__":
    main()
