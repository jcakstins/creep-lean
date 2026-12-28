"""Where every fact in a paper comes from. Nothing is typed into the text by hand:

numbers             paper/results.json, written by paper/study.py
statements          statements.md, written by tools/statements.py from Lean's own report of
                    what it has proved
claims              claims.md, written by tools/claims.py from the one place where each claim is
                    worded and tied to the conditions of its Lean statements
counts of checks    a fresh run of the derivations in numerics/symbolic, of the unit tests,
                    and of numerics/checks if the paper has any
tool versions       the files that pin them
repository state    git, in the checkout the paper is built from; or, for a paper whose first
                    version came from another layout, the commit that paper.toml records
"""

from __future__ import annotations

import json
import math
import re
import subprocess
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

URL = "https://github.com/jcakstins/creep-lean"
COUNTED = "(counted by the build)"  # stands in printed.md for what only a full build knows


@dataclass(frozen=True)
class Statement:
    """One numbered statement of the paper's Lean library."""

    id: str  # "B0"
    name: str  # the Lean theorem, "dwell_mono"
    file: str  # "lean/Part1/Relaxation.lean"
    proved: bool


@dataclass(frozen=True)
class Repository:
    url: str
    commit: str | None  # None outside a git checkout
    modified: bool  # sources differ from that commit


@dataclass(frozen=True)
class Sources:
    folder: Path
    settings: dict  # paper.toml
    results: dict
    statements: dict[str, Statement]
    claims: dict[str, str]  # each claim of claims.md, in its one wording
    versions: dict[str, str]
    steps: int | str  # steps of the computer-algebra derivations that held just now
    tests: int | str  # unit tests that passed just now
    checks: int | str  # numerical checks of the Lean statements that passed just now
    repository: Repository

    def earlier(self, number: int) -> dict:
        """The stored results of an earlier part, for the numbers a paper takes from it."""
        if number >= self.settings["number"]:
            raise ValueError(f"Part {number} is not earlier than this paper")
        (stored,) = self.folder.parent.glob(f"part-{number}-*/paper/results.json")
        return json.loads(stored.read_text(encoding="utf-8"))


def number(value: float | str) -> float:
    """A number from results.json, where infinity is stored as the string "inf"."""
    return math.inf if value == "inf" else float(value)


def load(folder: Path, checked: bool = True) -> Sources:
    """Everything the paper in `folder` states. The build stops if any check fails. Without
    `checked` nothing is run, and each count and the commit stand as `COUNTED`."""
    settings = tomllib.loads((folder / "paper.toml").read_text(encoding="utf-8"))
    numerics = folder / "numerics"
    return Sources(
        folder=folder,
        settings=settings,
        results=json.loads((folder / "paper" / "results.json").read_text(encoding="utf-8")),
        statements=_statements(folder / "statements.md"),
        claims=_claims(folder / "claims.md"),
        versions=_versions(folder, settings),
        steps=_symbolic_steps(numerics) if checked else COUNTED,
        tests=_tests(numerics) if checked else COUNTED,
        checks=_checks(numerics) if checked else COUNTED,
        repository=_repository(folder, settings) if checked else Repository(URL, COUNTED, False),
    )


def _claims(listed: Path) -> dict[str, str]:
    """The claims of claims.md: a heading with the key, and the claim in a block quote."""
    if not listed.exists():
        return {}
    entry = re.compile(r"^### `(\S+)`\n\n((?:> .*\n)+)", re.M)
    found = entry.findall(listed.read_text(encoding="utf-8"))
    return {key: " ".join(quote.replace("\n> ", " ")[2:].split()) for key, quote in found}


def _statements(listed: Path) -> dict[str, Statement]:
    entry = re.compile(
        r"^## `(?P<file>[^`]+)`$"
        r"|^### (?P<id>\S+): `(?P<name>\S+)` \((?P<status>proved|\*\*not proved\*\*)\)$",
        re.M,
    )
    statements, file = {}, None
    for match in entry.finditer(listed.read_text(encoding="utf-8")):
        if match["file"]:
            file = match["file"]
        else:
            statements[match["id"]] = Statement(
                match["id"], match["name"], file, match["status"] == "proved"
            )
    return statements


def _versions(folder: Path, settings: dict) -> dict[str, str]:
    """Tool versions, each read from the file that pins it."""
    root, numerics = folder.parents[1], folder / "numerics"
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    lock = tomllib.loads((numerics / "uv.lock").read_text(encoding="utf-8"))
    packages = {p["name"]: p["version"] for p in lock["package"]}
    versions = {
        "lean": toolchain.split(":v")[-1],
        "mathlib": mathlib["rev"],
        "python": (numerics / ".python-version").read_text(encoding="utf-8").strip(),
        **{name: packages[name] for name in ("scipy", "numpy", "sympy") if name in packages},
    }
    if part_one := settings.get("first_version", {}).get("part_one"):
        versions["creep_lean"] = part_one
    return versions


def _run(numerics: Path, arguments: list[str]) -> str:
    run = subprocess.run([sys.executable, *arguments], cwd=numerics, capture_output=True, text=True)
    if run.returncode != 0:
        raise SystemExit(f"{' '.join(arguments)} failed:\n{run.stdout[-2000:]}{run.stderr[-2000:]}")
    return run.stdout


def _symbolic_steps(numerics: Path) -> int:
    """How many steps of the computer-algebra derivations hold. Each script prints one line
    that starts with "ok" for a step that holds, and ends with "all ... steps hold"."""
    steps = 0
    for script in sorted((numerics / "symbolic").glob("*.py")):
        output = _run(numerics, [str(script)])
        if not re.search(r"all (symbolic )?steps hold", output):
            raise SystemExit(f"{script} failed:\n{output[-2000:]}")
        steps += len(re.findall(r"^ok ", output, re.M))
    return steps


def _checks(numerics: Path) -> int:
    return sum(
        _passed(numerics, [str(script)], r"(\d+)/(\d+) checks passed")
        for script in sorted((numerics / "checks").glob("*.py"))
    )


def _tests(numerics: Path) -> int:
    if not any((numerics / "tests").glob("test_*.py")):
        return 0
    return _passed(numerics, ["-m", "pytest"], r"(\d+) passed")


def _passed(numerics: Path, arguments: list[str], count: str) -> int:
    """Run a checker and return how many checks it reports as passed."""
    output = _run(numerics, arguments)
    found = re.findall(count, output)
    if not found:
        raise SystemExit(f"{' '.join(arguments)} reported no checks:\n{output[-2000:]}")
    last = found[-1]
    if isinstance(last, tuple) and last[0] != last[1]:
        raise SystemExit(f"{' '.join(arguments)}: only {last[0]} of {last[1]} checks passed")
    return int(last[0] if isinstance(last, tuple) else last)


def _repository(folder: Path, settings: dict) -> Repository:
    if first := settings.get("first_version"):
        return Repository(first["repository"], first["commit"], False)

    def git(*arguments: str) -> str | None:
        run = subprocess.run(["git", *arguments], cwd=folder, capture_output=True, text=True)
        return run.stdout.strip() if run.returncode == 0 else None

    # The PDF is left out, so that a paper names the commit of its sources even after the PDF
    # is committed on top of them.
    sources = [".", ":(exclude)*.pdf"]
    commit = git("log", "-1", "--format=%H", "--", *sources)
    modified = bool(git("status", "--porcelain", "--", *sources))
    return Repository(URL, commit or None, modified)
