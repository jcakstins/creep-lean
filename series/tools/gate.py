"""The one gate that every agent and every commit goes through.

    python3 tools/gate.py          # seconds, without Lean: before every commit
    python3 tools/gate.py --full   # everything that CI runs, about half an hour: before a merge

The quick gate looks for what a proof may not contain, checks the format of the Python code, the
rules of the series, the links between the text and its sources, and the reviews. The full one also
has Lean check every proof, two more kernels check them again, and runs every derivation, test and
study. `docs/verification.md` says what each check is for, and what none of them can find.

The git hook in `tools/hooks` runs the quick gate at every commit. The hooks in `.claude` call this
script as well: `--hook session` turns the git hook on, `--hook edit` looks at a file that is about
to be written or has just been written, `--hook command` at a command, and `--hook stop` at the
work that is left when an agent stops.

Standard library only, so it runs with any Python from 3.11.
"""

import argparse
import json
import re
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path

from papers import ROOT

RUFF = ("uvx", "--quiet", "ruff@0.17.8")
HOOKS = "series/tools/hooks"
GENERATED = {"statements.md": "statements.py", "links.md": "links.py"}

# Words that let a file compile without a proof, or that change how a statement is read or shown.
FORBIDDEN = {
    "sorry": "a missing proof",
    "admit": "a missing proof",
    "axiom": "an assumption that no theorem shows",
    "native_decide": "it trusts the compiler",
    "ofReduceBool": "it trusts the compiler",
    "implemented_by": "it trusts the compiler",
    "extern": "it trusts the compiler",
    "unsafe": "the kernel does not check it",
    "partial": "the kernel does not check it",
    "opaque": "it hides what a name stands for",
    "set_option": "it may switch a check off",
    **dict.fromkeys(
        [
            "macro",
            "macro_rules",
            "syntax",
            "elab",
            "elab_rules",
            "notation",
            "infix",
            "infixl",
            "infixr",
            "prefix",
            "postfix",
            "app_unexpander",
            "app_delab",
            "initialize",
            "run_cmd",
            "run_meta",
            "run_elab",
            "simproc",
        ],
        "it changes how Lean reads or shows a statement",
    ),
}
WORD = re.compile(rf"\b({'|'.join(FORBIDDEN)})\b")
LEAN_NOT_CODE = re.compile(r'--[^\n]*|"(?:\\.|[^"\\])*"')

QUICK = (
    (*RUFF, "check", "."),
    (*RUFF, "format", "--check", "."),
    (sys.executable, "tools/papers.py", "check"),
    (sys.executable, "tools/wording.py"),
    (sys.executable, "tools/links.py"),
    (sys.executable, "tools/reviews.py"),
)
FULL = (
    (sys.executable, "-m", "unittest", "discover", "tools/tests"),
    ("lake", "build"),
    (sys.executable, "tools/statements.py", "--all-proved", "--all-applied", "--current"),
    (sys.executable, "tools/kernels.py"),
    (sys.executable, "tools/papers.py", "verify"),
)


def _code(text: str) -> str:
    """Lean code with its comments and strings blanked out, line by line."""
    blank = re.compile(r"[^\n]")
    depth, start, pieces, last = 0, 0, [], 0
    for mark in re.finditer(r"/-|-/", text):
        if mark[0] == "/-":
            if depth == 0:
                start = mark.start()
            depth += 1
        elif depth:
            depth -= 1
            if depth == 0:
                pieces += [text[last:start], blank.sub(" ", text[start : mark.end()])]
                last = mark.end()
    pieces.append(text[last:] if depth == 0 else text[last:start])
    return LEAN_NOT_CODE.sub(lambda found: blank.sub(" ", found[0]), "".join(pieces))


def forbidden(path: Path, text: str) -> Iterator[str]:
    """Every word in a Lean file of a paper that a proof may not contain."""
    for number, line in enumerate(_code(text).splitlines(), 1):
        for word in WORD.findall(line):
            yield f"{path}:{number}: `{word}` is not allowed: {FORBIDDEN[word]}"


def lean_problems() -> list[str]:
    files = sorted((*ROOT.glob("papers/*/lean/**/*.lean"), *ROOT.glob("headline/**/*.lean")))
    return [
        problem
        for path in files
        for problem in forbidden(path.relative_to(ROOT), path.read_text(encoding="utf-8"))
    ]


def run(commands: tuple[tuple[str, ...], ...]) -> list[str]:
    """Run the commands one after the other, and return what the failing ones said."""
    failed = []
    for command in commands:
        done = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        said = (done.stdout + done.stderr).strip()
        name = " ".join(command).replace(sys.executable, "python3")
        print(f"{'ok    ' if done.returncode == 0 else 'FAILED'} {name}", flush=True)
        if done.returncode != 0:
            failed.append(f"{name}\n{said[-6000:]}")
    return failed


def gate(full: bool) -> list[str]:
    return [*lean_problems(), *run(QUICK), *(run(FULL) if full else [])]


# ------------------------------------------------------------------------- the hooks of an agent


def _session(_: dict) -> str:
    """Turn the git hooks on in this clone."""
    subprocess.run(["git", "config", "core.hooksPath", HOOKS], cwd=ROOT, check=True)
    return ""


def _edit(event: dict) -> str:
    """What is wrong with a file that is about to be written, or has just been written."""
    path = Path(event["tool_input"].get("file_path", ""))
    if ROOT not in path.parents:
        return ""
    if event["hook_event_name"] == "PreToolUse":
        tool = GENERATED.get(path.name)
        if tool and "papers" in path.relative_to(ROOT).parts:
            return f"{path.name} is generated. Change its sources and run tools/{tool} --write."
        return ""
    if path.suffix == ".lean" and "papers" in path.relative_to(ROOT).parts:
        return "\n".join(forbidden(path, path.read_text(encoding="utf-8")))
    if path.suffix == ".py":
        return "\n".join(run_quietly((*RUFF, "check", str(path))))
    return ""


def run_quietly(command: tuple[str, ...]) -> list[str]:
    done = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    return [] if done.returncode == 0 else [(done.stdout + done.stderr).strip()[-4000:]]


def _command(event: dict) -> str:
    """Whether a command goes around the gate."""
    # what stands in quotes, such as a commit message, is not an option
    command = re.sub(r"\"(?:\\.|[^\"\\])*\"|'[^']*'", '""', event["tool_input"].get("command", ""))
    if re.search(r"\bgit\b", command) and re.search(
        r"--no-verify|core\.hooksPath|\bcommit\b[^|;&]*\s-[a-zA-Z]*n[a-zA-Z]*\b(?!=)", command
    ):
        return "The gate may not be skipped. Fix what it finds, or set the paper to in progress."
    return ""


def _stop(event: dict) -> str:
    """What the quick gate finds in the work that an agent leaves. It asks once, not for ever."""
    if event.get("stop_hook_active"):
        return ""
    changed = subprocess.run(
        ["git", "status", "--porcelain", "--", "."], cwd=ROOT, capture_output=True, text=True
    )
    if not changed.stdout.strip():
        return ""
    found = [*lean_problems(), *(said for c in QUICK for said in run_quietly(c))]
    return (
        "The quick gate fails. Fix it, or say what is left.\n" + "\n\n".join(found) if found else ""
    )


EVENTS = {"session": _session, "edit": _edit, "command": _command, "stop": _stop}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--full", action="store_true", help="also Lean, the kernels and the tests")
    parser.add_argument("--hook", choices=EVENTS, help="answer a hook of Claude Code")
    options = parser.parse_args()
    if options.hook:
        # exit code 2 gives the message to the agent, and stops what it was about to do
        problem = EVENTS[options.hook](json.load(sys.stdin))
        if problem:
            print(problem, file=sys.stderr)
            sys.exit(2)
        return
    problems = gate(options.full)
    if problems:
        sys.exit("\n\n" + "\n\n".join(problems))


if __name__ == "__main__":
    main()
