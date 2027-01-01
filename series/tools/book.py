"""Write down what Lean says of every declaration that the textbook shows, and check its labels.

    python3 tools/book.py             # fail on a label without a proof or a case, or an old record
    python3 tools/book.py --write     # rewrite drafts/textbook/data/lean.json first

The textbook in `drafts/textbook` shows statements and definitions of the drafts, and a label
"proved" names its theorems. `lib/claims.js` there reads both from the pages. This script asks Lean
about them, in the same way as `statements.py` for a paper. The pages take their Lean text from
`data/lean.json`, so that a page shows a statement as Lean reads it, with every condition, also one
from a `variable` line.

Every theorem that a label names has to be proved. If its hypotheses could contradict each other
unseen, a case with numbers in an `Example` namespace has to use it, as in a paper.

Run it after `lake build`. It needs node. Standard library only, so it runs with any Python from
3.11.
"""

import argparse
import json
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

from papers import DRAFTS, REPOSITORY, lean_modules
from statements import Declaration, Record, ask

BOOK = DRAFTS / "textbook"
STORE = BOOK / "data" / "lean.json"


@dataclass(frozen=True)
class Label:
    """A label "proved" of a page: its place, the printed text and the theorems that it names."""

    key: str  # "one-step-bound: Theorem 1"
    text: str
    theorems: tuple[str, ...]


def claims() -> tuple[list[Label], list[str]]:
    """The labels of the book, and the names of all declarations that its pages show."""
    run = subprocess.run(
        ["node", BOOK / "lib" / "claims.js"], capture_output=True, text=True, check=False
    )
    if run.returncode:
        sys.exit(run.stderr)
    said = json.loads(run.stdout)
    labels = [Label(e["key"], e["text"], tuple(e["theorems"])) for e in said["labels"]]
    return labels, said["shown"]


def read() -> Record:
    """Ask Lean about every library of the project: a page can show a theorem of a paper."""
    roots = list(lean_modules())
    return Record(roots, *ask(roots))


def entry(record: Record, declaration: Declaration) -> dict:
    """What the book keeps of one declaration."""
    root = Path(*declaration.module.split(".")).with_suffix(".lean")
    file = (lean_modules()[declaration.root] / root).relative_to(REPOSITORY)
    return {
        "kind": declaration.kind,
        "file": str(file),
        "line": declaration.line,
        "doc": declaration.doc.strip(),
        "statement": declaration.statement,
        "rests": [d.name for d in record.definitions(declaration) if d is not declaration],
        "needs": list(dict.fromkeys(" ".join(need.split()) for need in declaration.needs)),
        "traps": list(declaration.traps),
        "example": record.examples.get(declaration.name, ""),
    }


def store(record: Record, shown: list[str]) -> str:
    """The text of lean.json: what the pages show, every definition that this rests on, and the
    examples that apply it."""
    chosen = {name: record.declarations[name] for name in shown}
    for name in shown:
        chosen |= {d.name: d for d in record.definitions(chosen[name])}
        if example := record.examples.get(name):
            chosen[example] = record.declarations[example]
    entries = {name: entry(record, chosen[name]) for name in sorted(chosen)}
    return json.dumps(entries, ensure_ascii=False, indent=1) + "\n"


def outdated(text: str) -> str:
    """The first difference between lean.json and what Lean says now, or nothing."""
    stored = STORE.read_text(encoding="utf-8") if STORE.exists() else "{}"
    if stored == text:
        return ""
    old, new = json.loads(stored), json.loads(text)
    for name in sorted({*old, *new}):
        was, now = old.get(name, {}), new.get(name, {})
        for field in {**was, **now}:
            if was.get(field) != now.get(field):
                return f"{name}, {field}: {was.get(field)!r} is now {now.get(field)!r}"
    return "its layout has changed"


def problems(record: Record, labels: list[Label]) -> list[str]:
    """What is wrong with the theorems behind the labels."""
    found = []
    for label in labels:
        for name in label.theorems:
            theorem = record.declarations[name]
            if theorem.kind != "theorem":
                found.append(f"{label.key}: {name} is a {theorem.kind} and proves nothing")
            elif axioms := record.axioms(theorem):
                found.append(f"{label.key}: {name} rests on {', '.join(axioms)}")
            elif theorem.needs_case and name not in record.examples:
                found.append(f"{label.key}: no example applies {name}")
    return found


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--write", action="store_true", help="rewrite lean.json")
    options = parser.parse_args()
    labels, shown = claims()
    record = read()
    written = {n for n, d in record.declarations.items() if d.kind}
    named = {name for label in labels for name in label.theorems}
    if unknown := sorted({*shown, *named} - written):
        sys.exit("Lean knows no declaration " + ", ".join(unknown))
    wrong, text = problems(record, labels), store(record, shown)
    if options.write:
        STORE.write_text(text, encoding="utf-8")
        print(f"wrote {STORE.relative_to(REPOSITORY)}")
    elif old := outdated(text):
        wrong.append(f"lean.json is not what Lean says now: python3 tools/book.py --write\n  {old}")
    print(f"{len(labels)} labels, {len(named)} theorems, {len(wrong)} problems")
    if wrong:
        sys.exit("\n".join(wrong))


if __name__ == "__main__":
    main()
