"""Have two other programs check the proofs that Lean has compiled.

    python3 tools/kernels.py                   # every library, those of the drafts as well
    python3 tools/kernels.py Part7 CrackLife   # these only

Lean's own kernel checks each proof while it compiles. A fault in that kernel, or a program that
tampers with the compiled files, would go unseen. So this script hands the compiled files to two
checkers that were written separately from it and come with Lean: `con-leche` and `con-ron`. Each
reads every declaration of the series from the files and checks it again from the rules of the
logic, with no knowledge of how it was proved. Both have to accept all of them.

Mathlib's own declarations are taken as they are in its published build: both checkers read their
statements and trust their proofs. `docs/verification.md` says what that leaves open.

Run it after `lake build`. Standard library only, so it runs with any Python from 3.11.
"""

import argparse
import os
import re
import subprocess
import sys
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from papers import ROOT, lean_modules

CHECKERS = ("con-leche", "con-ron")
AT_ONCE = 2  # each needs up to 1.5 GB
ACCEPTED = re.compile(r"accepted (\d+) declarations")
MINUTES = 10
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
IMPORT = re.compile(r"module|(?:public )?(?:meta )?import (?:all )?[\w.]+")


def only_imports(source: str) -> bool:
    """Whether a Lean file has nothing but imports and comments, and so nothing to check."""
    lines = (line.strip() for line in COMMENT.sub("", source).splitlines())
    return all(IMPORT.fullmatch(line) for line in lines if line)


def modules(root: str, folder: Path) -> Iterator[str]:
    """The modules of a library that hold declarations. A checker has to accept some in each."""
    for path in sorted([folder / f"{root}.lean", *(folder / root).rglob("*.lean")]):
        if not only_imports(path.read_text(encoding="utf-8")):
            yield ".".join(path.relative_to(folder).with_suffix("").parts)


def _lake(*command: str) -> str:
    run = subprocess.run(["lake", *command], cwd=ROOT, capture_output=True, text=True, check=True)
    return run.stdout.strip()


def accepted(checker: Path, module: str, search_path: str) -> tuple[int, str]:
    """How many declarations of a module a checker accepts, and what it said. 0 if it refuses."""
    command = [checker, "--olean", f"--search-path={search_path}", "--module", module]
    try:
        run = subprocess.run(command, capture_output=True, text=True, timeout=60 * MINUTES)
    except subprocess.TimeoutExpired:
        return 0, f"no answer in {MINUTES} minutes"
    said = (run.stdout + run.stderr).strip()
    found = ACCEPTED.search(said)
    return (int(found[1]) if found and run.returncode == 0 else 0), said


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("roots", nargs="*", help="root modules of libraries; default all")
    options = parser.parse_args()
    search_path = _lake("env", "printenv", "LEAN_PATH")
    programs = Path(_lake("env", "lean", "--print-prefix")) / "bin"
    # the library Checks proves nothing. It is what `lake test` runs
    libraries = {root: folder for root, folder in lean_modules().items() if root != "Checks"}
    if unknown := set(options.roots) - set(libraries):
        sys.exit(f"no such library: {unknown}. There are {', '.join(libraries)}")
    work = [
        (checker, module)
        for root in options.roots or libraries
        for module in modules(root, libraries[root])
        for checker in CHECKERS
    ]
    refused = []
    totals = dict.fromkeys(CHECKERS, 0)
    with ThreadPoolExecutor(min(AT_ONCE, os.cpu_count() or 1)) as pool:
        answers = pool.map(lambda job: accepted(programs / job[0], job[1], search_path), work)
        for (checker, module), (count, said) in zip(work, answers, strict=True):
            totals[checker] += count
            if not count:
                refused.append(f"{checker} does not accept {module}:\n{said[-1500:]}")
    for checker, count in totals.items():
        print(f"{checker}: accepted {count} declarations")
    if refused:
        sys.exit("\n".join(refused))


if __name__ == "__main__":
    main()
