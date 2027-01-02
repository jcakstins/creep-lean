"""The one gate that every agent and every commit goes through.

    python3 tools/gate.py          # seconds, without Lean: before every commit
    python3 tools/gate.py --full   # everything that CI runs, about half an hour: before a merge

The quick gate looks for what a proof may not contain, checks the format of the Python code, the
rules of the series, the links between the text and its sources, and the reviews. It also prints
what the two aids for the text list (`claims.py`, `readings.py`), which stops nothing. A paper in
progress may have open problems. The gate then passes and counts them. The full one also has Lean
check every proof, two more kernels check them again, and runs every derivation, test and study.
`docs/verification.md` says what each check is for, and what none of them can find.

The git hook in `tools/hooks` runs the quick gate at every commit. The hooks in `.claude` call this
script as well: `--hook session` turns the git hook on, `--hook edit` looks at a file that is about
to be written or has just been written, `--hook command` at a command, and `--hook stop` at the
work that is left when an agent stops. A change to the checks themselves is put to the person at the
keyboard.

Standard library only, so it runs with any Python from 3.11.
"""

import argparse
import json
import re
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path

from papers import DRAFTS, PAPERS, ROOT

RUFF = ("uvx", "--quiet", "ruff@0.17.8")
HOOKS = "series/tools/hooks"
GENERATED = {
    "statements.md": "tools/statements.py --write",
    "links.md": "tools/links.py --write",
    "claims.md": "tools/claims.py --write",
    "printed.md": "tools/papers.py text",
    "readings.toml": "tools/readings.py",
    "lean.json": "tools/book.py --write",
}
# a change in these folders, or of these files, needs a person's yes, here and in ci.yml
CHECKS = [
    "series/tools",
    "series/checks",
    "series/kit",
    ".github",
    ".claude",
    "drafts/textbook/lib",
    "AGENTS.md",
    "CLAUDE.md",
    "series/docs/verification.md",
    "series/ruff.toml",
    "series/lakefile.toml",
    "series/lakefile.lean",
    "series/lake-manifest.json",
    "series/lean-toolchain",
    "drafts/textbook/build.js",
    "drafts/textbook/check.js",
    "drafts/textbook/test.js",
    "drafts/textbook/package.json",
    "drafts/textbook/package-lock.json",
]
OPEN = re.compile(r"^\S.*\b[1-9]\d* (?:problems|things open)\b.*$", re.M)
LONGEST = 6000  # characters of what a failing command said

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
# A number that a text gives to a result. The text names the Lean theorem, and never the reverse, so
# that it can be reworded and numbered anew without a change of a Lean file.
CITED = re.compile(
    r"\b(?:Theorem|Proposition|Lemma|Corollary|Statement)s?\s+(?:[A-Z]?\d+|[A-Z]\b)|\bREADME\b"
)
# What Lean reads as one piece, from left to right: a `/-` in a line comment opens nothing.
LEAN_PIECE = re.compile(
    r"""--[^\n]*|/-|«[^»\n]*»|(?<!\w)r(#*)".*?"\1|"(?:\\.|[^"\\])*"|(?<![\w'])'(?:\\.|[^\\])'""",
    re.S,
)
LEAN_COMMENT = re.compile(r"/-|-/")

QUICK = (
    (*RUFF, "check", ".", str(DRAFTS)),
    (*RUFF, "format", "--check", ".", str(DRAFTS)),
    (sys.executable, "tools/papers.py", "check"),
    (sys.executable, "tools/wording.py"),
    (sys.executable, "tools/links.py"),
    (sys.executable, "tools/claims.py"),
    (sys.executable, "tools/reviews.py"),
    (sys.executable, "tools/readings.py"),
)
FULL = (
    (sys.executable, "-m", "unittest", "discover", "tools/tests"),
    ("lake", "build", "--wfail"),
    ("lake", "test"),
    (sys.executable, "tools/statements.py", "--all-proved", "--all-applied", "--current"),
    (sys.executable, "tools/book.py"),
    (sys.executable, "tools/kernels.py"),
    (sys.executable, "tools/papers.py", "text", "--check"),
    (sys.executable, "tools/papers.py", "verify"),
)


def code(text: str) -> str:
    """Lean code with its comments and strings blanked out, line by line."""
    pieces, last = [], 0
    while piece := LEAN_PIECE.search(text, last):
        start, end = piece.span()
        depth = piece[0] == "/-"
        while depth:
            mark = LEAN_COMMENT.search(text, end)
            end = mark.end() if mark else len(text)
            depth += 1 if mark and mark[0] == "/-" else -1 if mark else -depth
        name = piece[0].startswith("«")
        pieces += [text[last:start], piece[0] if name else re.sub(r"[^\n]", " ", text[start:end])]
        last = end
    return "".join([*pieces, text[last:]])


def forbidden(path: Path, text: str) -> Iterator[str]:
    """Every word in a Lean file of a paper or a draft that a proof may not contain."""
    for number, line in enumerate(code(text).splitlines(), 1):
        for word in WORD.findall(line):
            yield f"{path}:{number}: `{word}` is not allowed: {FORBIDDEN[word]}"


def cited(path: Path, text: str) -> Iterator[str]:
    """Every place where a Lean file names a result by its number in a text, or names a page."""
    for found in CITED.finditer(text):
        number = text.count("\n", 0, found.start()) + 1
        words = " ".join(found[0].split())
        yield f"{path}:{number}: `{words}` belongs to a text: name the Lean theorem instead"


def lean_problems() -> list[str]:
    places = (
        (PAPERS, "*/lean/**/*.lean"),
        (ROOT, "headline/**/*.lean"),
        (DRAFTS, "**/*.lean"),
    )
    files = sorted(path for folder, pattern in places for path in folder.glob(pattern))
    return [
        problem
        for path in files
        for check in (forbidden, cited)
        for problem in check(path.relative_to(ROOT.parent), path.read_text(encoding="utf-8"))
    ]


def run(commands: tuple[tuple[str, ...], ...]) -> list[str]:
    """Run the commands one after the other, and return what the failing ones said. What is open in
    a paper in progress is printed."""
    failed = []
    for command in commands:
        done = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        said = (done.stdout + done.stderr).strip()
        name = " ".join(command).replace(sys.executable, "python3")
        print(f"{'ok    ' if done.returncode == 0 else 'FAILED'} {name}", flush=True)
        if done.returncode != 0:
            failed.append(f"{name}\n{_end(said)}")
        else:
            print("".join(f"         open: {line}\n" for line in OPEN.findall(said)), end="")
    return failed


def _end(said: str) -> str:
    """The end of a long output, with a word on what is left out."""
    left_out = len(said) - LONGEST
    return f"[{left_out} characters left out] ...{said[-LONGEST:]}" if left_out > 0 else said


def gate(full: bool) -> list[str]:
    return [*lean_problems(), *run(QUICK), *(run(FULL) if full else [])]


# ------------------------------------------------------------------------- the hooks of an agent


class Ask(str):
    """Something for a person to decide, and not a refusal."""


def _session(_: dict) -> str:
    """Turn the git hooks on in this clone."""
    subprocess.run(["git", "config", "core.hooksPath", HOOKS], cwd=ROOT, check=True)
    return ""


def _edit(event: dict) -> str:
    """What is wrong with a file that is about to be written, or has just been written."""
    path = Path(event["tool_input"].get("file_path", "")).resolve()
    before = event["hook_event_name"] == "PreToolUse"
    if before and any(path.is_relative_to(ROOT.parent / place) for place in CHECKS):
        return Ask(f"{path.name} is part of the checks that every paper has to pass.")
    research = PAPERS in path.parents or DRAFTS in path.parents
    if before:
        command = GENERATED.get(path.name) if research else None
        return f"{path.name} is generated. Change its sources and run {command}." if command else ""
    if path.suffix == ".lean" and research:
        return "\n".join(forbidden(path, path.read_text(encoding="utf-8")))
    if path.suffix == ".py" and (research or ROOT in path.parents):
        return "\n".join(run_quietly((*RUFF, "check", str(path))))
    return ""


def run_quietly(command: tuple[str, ...]) -> list[str]:
    done = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    return [] if done.returncode == 0 else [_end((done.stdout + done.stderr).strip())]


def _command(event: dict) -> str:
    """Whether a command goes around the gate."""
    # what stands in quotes, such as a commit message, is not an option, unless it is one word
    command = re.sub(
        r"\"(?:\\.|[^\"\\])*\"|'[^']*'",
        lambda quoted: '""' if re.search(r"\s", quoted[0]) else quoted[0][1:-1],
        event["tool_input"].get("command", ""),
    )

    # the one command that turns the gate on names the same setting as those that turn it off
    command = re.sub(rf"\bgit config core\.hooksPath {re.escape(HOOKS)}(?=\s|$)", "", command)
    if re.search(r"\bgit\b", command) and re.search(
        r"--no-v|core\.(?i:hooksPath)|\bcommit\b[^|;&]*\s-[a-zA-Z]*n[a-zA-Z]*\b(?!=)", command
    ):
        return "The gate may not be skipped. Fix what it finds, or set the paper to in progress."
    return ""


def _stop(event: dict) -> str:
    """What the quick gate finds in the work that an agent leaves. It asks once, not for ever."""
    if event.get("stop_hook_active"):
        return ""
    changed = subprocess.run(
        ["git", "status", "--porcelain", "--", ".", str(DRAFTS)],
        cwd=ROOT,
        capture_output=True,
        text=True,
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
        if isinstance(problem, Ask):
            decision = {
                "hookEventName": "PreToolUse",
                "permissionDecision": "ask",
                "permissionDecisionReason": problem,
            }
            print(json.dumps({"hookSpecificOutput": decision}))
        elif problem:
            print(problem, file=sys.stderr)
            sys.exit(2)
        return
    problems = gate(options.full)
    if problems:
        sys.exit("\n\n" + "\n\n".join(problems))


if __name__ == "__main__":
    main()
