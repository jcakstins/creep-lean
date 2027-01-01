"""Check that every result, equation and formula of a paper names what stands behind it.

    python3 tools/links.py              # every paper: fail on a missing or a broken link
    python3 tools/links.py 8            # Part VIII only
    python3 tools/links.py --write      # also rewrite each paper's links.md
    python3 tools/links.py 8 --missing  # print entries to fill in, for what has none

The numbered results of a paper name their Lean statements in `paper/numbered.py`, its build checks
that they are proved, and `tools/statements.py --all-applied` that they are not empty. This script
does the same for the rest of the mathematics. A paper's `links.toml` has

- a `[[result]]` for every numbered result. `id` is its key in `paper/numbered.py`. It names what
  confirms the result apart from Lean: computer algebra, or a test against the solver;
- an `[[equation]]` for every displayed equation outside a numbered result. `id` is its label, or
  its opening words if it has none;
- a `[[claim]]` for a mathematical claim that is made in a sentence;
- a `[[code]]` for a function that computes a formula of the paper. `id` is its name in the
  package, such as `growing.Growing.bound`, and it needs a test.

Each entry says in `what` what it is, and names its sources:

- `lean`: theorems or definitions of this paper or an earlier one;
- `algebra`: steps of the computer algebra, as "file.py: title of the step";
- `test`: tests or checks, as "file.py: name of the test";
- `study`: keys of `paper/results.json`;
- `given`: the words "definition", "assumption", "data" or "known", and why. Something known
  names its citation.

A result needs `algebra` or `test`. An equation or a claim needs a source other than a test. Every
step of the computer algebra has to be the source of something, so that no derivation is left
without a place in the paper. A paper whose status is "in progress" may have problems. A finished
paper may not.

Standard library only, so it runs with any Python from 3.11.
"""

import argparse
import ast
import json
import re
import sys
import tomllib
from collections.abc import Iterator
from pathlib import Path

from gate import code
from papers import PAPERS, Paper, papers

KINDS = ("result", "equation", "claim", "code")
SOURCES = ("lean", "algebra", "test", "study", "given")
GIVEN = ("definition", "assumption", "data", "known")
CITATION = re.compile(r"\[@[\w-]+|arXiv:\d|https://")
STEPS = ("step", "check")
LEAN_NAME = re.compile(
    r"^(?:noncomputable )?(?:theorem|def|structure|abbrev) (?P<name>[^\s:({\[]+)", re.M
)
NAMESPACE = re.compile(r"^namespace (\S+)", re.M)


def tree(path: Path) -> ast.Module:
    """The syntax tree of a Python file."""
    return ast.parse(path.read_text(encoding="utf-8"))


def called(node: ast.AST) -> str:
    """The name of the function that a node calls, "" if it is no call."""
    if not isinstance(node, ast.Call):
        return ""
    return node.func.attr if isinstance(node.func, ast.Attribute) else getattr(node.func, "id", "")


def _words(equation: str) -> str:
    return " ".join(equation.split())


def equations(paper: Paper) -> Iterator[tuple[str, str]]:
    """The label ("" if it has none) and the text of every displayed equation, in order, apart from
    those inside a numbered statement."""
    for path in sorted((paper.folder / "paper").rglob("*.py")):
        file = tree(path)
        inside = {
            id(node)
            for call in ast.walk(file)
            if called(call) in ("statement", "line")
            for node in ast.walk(call)
        }
        for node in ast.walk(file):
            if called(node) == "equation":
                label = next((k.value for k in node.keywords if k.arg == "label"), None)
                yield (ast.literal_eval(label) if label else ""), ast.literal_eval(node.args[0])
            elif (
                isinstance(node, ast.Constant)
                and isinstance(node.value, str)
                and "display(" in node.value
                and id(node) not in inside
            ):
                yield "", node.value


def results(paper: Paper) -> list[str]:
    """The keys of the numbered results, in order."""
    return [
        ast.literal_eval(node.args[0])
        for node in ast.walk(tree(paper.folder / "paper" / "numbered.py"))
        if called(node) == "Result"
    ]


def lean_names(paper: Paper) -> set[str]:
    """Every theorem, definition and structure of a paper, without the name of its library:
    `Example.forming` for `forming` in the namespace `Part8.Example`."""
    names = set()
    for path in (paper.folder / "lean").rglob("*.lean"):
        text = code(path.read_text(encoding="utf-8"))
        for match in LEAN_NAME.finditer(text):
            spaces = NAMESPACE.findall(text, 0, match.start())
            inside = spaces[-1].partition(".")[2] if spaces else ""
            names.add(f"{inside}.{match['name']}" if inside else match["name"])
    return names


def _title(argument: ast.expr) -> str:
    """The title of a step. What a loop puts into it stays as it stands in the code, in braces."""
    if isinstance(argument, ast.Constant) and isinstance(argument.value, str):
        return argument.value
    if isinstance(argument, ast.JoinedStr):
        return "".join(
            part.value if isinstance(part, ast.Constant) else "{" + ast.unparse(part.value) + "}"
            for part in argument.values
        )
    return "{" + ast.unparse(argument) + "}"


def algebra_steps(paper: Paper) -> set[str]:
    """Every step of the computer algebra, as "file.py: title"."""
    steps = set()
    for path in sorted((paper.folder / "numerics" / "symbolic").glob("*.py")):
        for node in ast.walk(tree(path)):
            if called(node) in STEPS:
                steps.add(f"{path.name}: {_title(node.args[0])}")
    return steps


def functions(folder: Path) -> set[str]:
    """Every function below a folder, as "module.function" or "module.Class.method"."""
    found = set()
    for path in sorted(folder.rglob("*.py")):
        for node in tree(path).body:
            members = node.body if isinstance(node, ast.ClassDef) else [node]
            prefix = (
                f"{path.stem}.{node.name}." if isinstance(node, ast.ClassDef) else f"{path.stem}."
            )
            found |= {prefix + m.name for m in members if isinstance(m, ast.FunctionDef)}
    return found


class Links:
    """The links of one paper, and everything they may point to."""

    def __init__(self, paper: Paper) -> None:
        self.paper = paper
        path = paper.folder / "links.toml"
        self.entries = tomllib.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
        numerics = paper.folder / "numerics"
        tests = functions(numerics / "tests") | functions(numerics / "checks")
        study = paper.folder / "paper" / "results.json"
        self.known = {
            "lean": {
                name
                for one in (paper, *(p for p in papers() if p.number < paper.number))
                for name in lean_names(one)
            },
            "algebra": algebra_steps(paper),
            "test": {name.replace(".", ".py: ", 1) for name in tests},
            "study": set(json.loads(study.read_text("utf-8"))) if study.exists() else set(),
        }
        self.code = {name for name in functions(numerics / "src")}
        self.results = results(paper)
        self.equations = [(label, _words(text)) for label, text in equations(paper)]

    def equation(self, entry: dict) -> list[int]:
        """Which equations an entry stands for: one, if all is well."""
        name = _words(entry["id"])
        return [
            index
            for index, (label, text) in enumerate(self.equations)
            if name == label or (not label and text.startswith(name))
        ]

    def missing(self) -> Iterator[tuple[str, str, str]]:
        """The kind, the id and the text of every result and equation without an entry."""
        named = {entry.get("id") for entry in self.entries.get("result", [])}
        yield from (("result", key, "") for key in self.results if key not in named)
        linked = {i for entry in self.entries.get("equation", []) for i in self.equation(entry)}
        for index, (label, text) in enumerate(self.equations):
            if index not in linked:
                yield "equation", label or text[:60], text

    def problems(self) -> Iterator[str]:
        for kind in self.entries:
            if kind not in KINDS:
                yield f"[[{kind}]] is none of {', '.join(KINDS)}"
        used = set()
        for kind in KINDS:
            for entry in self.entries.get(kind, []):
                name = f"{kind} {entry.get('id', entry.get('what', '?'))!r}"
                yield from (f"{name}: {problem}" for problem in self._wrong(kind, entry))
                used |= set(entry.get("algebra", []))
        for kind, name, _ in self.missing():
            yield f"no entry for the {kind} {name!r}"
        for title in sorted(self.known["algebra"] - used):
            yield f"the step {title!r} is the source of nothing"

    def _wrong(self, kind: str, entry: dict) -> Iterator[str]:
        unknown = set(entry) - {"id", "what", *SOURCES}
        if unknown:
            yield f"unknown keys {', '.join(sorted(unknown))}"
        if not entry.get("what"):
            yield "`what` says what it is"
        for source, known in self.known.items():
            for name in entry.get(source, []):
                if name not in known:
                    yield f"there is no {source} {name!r}"
        given = entry.get("given", "")
        if given and given.split(":")[0] not in GIVEN:
            yield f"`given` begins with one of {', '.join(GIVEN)} and a colon"
        if given.startswith("known") and not CITATION.search(given):
            yield "something known names its citation: [@key], an arXiv number or an address"
        if kind == "result":
            if entry.get("id") not in self.results:
                yield "there is no such numbered result"
            if not entry.get("algebra") and not entry.get("test"):
                yield "nothing but Lean confirms it"
        elif kind == "code":
            if entry.get("id") not in self.code:
                yield "there is no such function in the package"
            if not entry.get("test"):
                yield "no test covers it"
        elif not any(entry.get(source) for source in SOURCES if source != "test"):
            yield "no proof, derivation or reason stands behind it"
        if kind == "equation" and len(self.equation(entry)) != 1:
            yield f"it fits {len(self.equation(entry))} equations"

    def table(self) -> str:
        """The page links.md."""
        heads = {"result": "Numbered results", "equation": "Equations"}
        heads |= {"claim": "Claims in the text", "code": "Code"}
        lines = [
            f"# {self.paper.title}: what stands behind the mathematics (generated)",
            "",
            "Generated by `python3 tools/links.py --write` from `links.toml`. The Lean statements",
            "of the numbered results are in the paper and in `statements.md`. Here is what",
            "confirms them apart from Lean, and what stands behind everything else.",
        ]
        for kind in KINDS:
            entries = self.entries.get(kind, [])
            if entries:
                lines += ["", f"## {heads[kind]}", "", "| | What it is | Source |", "|---|---|---|"]
                lines += [self._row(entry) for entry in entries]
        return "\n".join(lines) + "\n"

    @staticmethod
    def _row(entry: dict) -> str:
        names = {"lean": "Lean", "algebra": "computer algebra", "test": "test", "study": "study"}
        parts = [entry["given"]] if entry.get("given") else []
        for source, name in names.items():
            if entry.get(source):
                parts.append(f"{name}: " + ", ".join(f"`{item}`" for item in entry[source]))
        cells = (f"`{entry['id']}`" if entry.get("id") else "", entry["what"], "; ".join(parts))
        return "| " + " | ".join(cell.replace("|", "\\|") for cell in cells) + " |"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("numbers", nargs="*", type=int)
    parser.add_argument("--write", action="store_true", help="rewrite links.md")
    parser.add_argument("--missing", action="store_true", help="print entries to fill in")
    options = parser.parse_args()
    failed = False
    for paper in papers():
        if options.numbers and paper.number not in options.numbers:
            continue
        links, name = Links(paper), paper.folder.relative_to(PAPERS)
        if options.missing:
            for kind, key, text in links.missing():
                print(f"\n[[{kind}]]\nid = {key!r}\n# {text}\nwhat = ''")
            continue
        problems = list(links.problems())
        page = paper.folder / "links.md"
        if options.write and not problems:
            page.write_text(links.table(), encoding="utf-8")
        elif not problems and (not page.exists() or page.read_text("utf-8") != links.table()):
            problems.append("links.md is out of date: run tools/links.py --write")
        failed |= bool(problems) and paper.status == "finished"
        counts = ", ".join(f"{len(links.entries.get(kind, []))} {kind}" for kind in KINDS)
        print(f"{name}: {counts}; {len(problems)} problems")
        print("".join(f"  {problem}\n" for problem in problems), end="")
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
