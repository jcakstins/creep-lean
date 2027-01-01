"""Look for faults of typing and of style that a paper prints and that no other check sees.

    python3 tools/wording.py          # every paper; the quick gate runs it

The text of a paper stands in Python strings, and a long sentence is made of several of them. Four
faults compile and pass every test:

- two strings that follow each other without a space, so that two words run together in print;
- a field such as `{sig(x)}` in a string without its `f`, so that the paper prints the code;
- a comma between two halves of a sentence of a statement or of a list, so that it is printed as
  two paragraphs or as two items;
- a name that gets a second value in the same section, so that a sentence above prints the number
  that belongs to a sentence below.

`docs/style.md` says how a paper is written. Four of its rules can be seen by a program:

- a paper stands alone: it speaks of no series, no "Part VII" and no "earlier parts";
- a heading is a noun phrase: not a question, not "What is claimed", not "How to use it". The same
  holds for the bold words that open a paragraph, for titles of papers and theorems, and for the
  column heads of tables;
- the text is impersonal: no "we", "our" or "us";
- no contractions.

Standard library only, so it runs with any Python from 3.11.
"""

import ast
import io
import re
import sys
import tokenize
from collections.abc import Iterator
from itertools import pairwise
from typing import NamedTuple

from papers import ROOT, Paper, papers

SERIES = re.compile(
    r"\bParts?\s+[IVX]+\b|\b(?:this|the)\s+series\b(?!\s+of)"
    r"|\b(?:this|earlier|previous|later|other)\s+parts?\b(?!\s+of)"
)
IMPERSONAL = re.compile(r"\b(?:[Ww]e|[Oo]urs?|us)\b")
CONTRACTION = re.compile(r"\b\w+n['’]t\b|\b(?:[Ii]t|[Tt]hat|[Tt]here)['’]s\b")
LEAD = re.compile(r"(?:#+\s+|\*\*)([^*{]+)")
ONE_LINE = 52  # characters of a title; the second line would run into the subtitle
NOT_A_NAME = re.compile(
    r"^(?:\([a-z]\)\s*)?(?:What|How|Why|When|Where|Which|Who|Whose|Do|Does|Is|Are|Can|Should|If)\b"
    r"|\?|\b(?:claimed|the question|the idea|place in)\b",
    re.IGNORECASE,
)
# what is printed: the sections, and these files beside them
PRINTED = ("paper.py", "numbered.py", "tables.py", "figures.py", "schematic.py")
FIELD = re.compile(r"(?<!\{)\{[a-z_]\w*(?:\.\w|\(|\[)[^{}]*\}")
STRING = re.compile(r"([a-zA-Z]*)(\"\"\"|'''|\"|')(.*)\2", re.DOTALL)
SPACED = re.compile(r"(?:\s|\\n)$")
# from Python 3.12 on, a string with fields is several tokens
OPENS, MIDDLE, CLOSES = (
    getattr(tokenize, f"FSTRING_{name}", None) for name in ("START", "MIDDLE", "END")
)

# what is inside these has names of its own
OWN_NAMES = (
    ast.FunctionDef,
    ast.Lambda,
    ast.ClassDef,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


class Piece(NamedTuple):
    """One string of the source: its text, or its two ends, its line, and its tokens."""

    first: str
    last: str
    line: int
    begins: int
    ends: int


def _pieces(tokens: list[tokenize.TokenInfo]) -> Iterator[Piece]:
    at = 0
    while at < len(tokens):
        token, begins = tokens[at], at
        if token.type == tokenize.STRING:
            body = STRING.fullmatch(token.string)[3]
            yield Piece(body, body, token.start[0], at, at)
        elif token.type == OPENS:
            depth = 1
            while depth:
                at += 1
                depth += (tokens[at].type == OPENS) - (tokens[at].type == CLOSES)
            first, last = tokens[begins + 1], tokens[at - 1]
            yield Piece(
                first.string if first.type == MIDDLE else "{",
                last.string if last.type == MIDDLE else "}",
                token.start[0],
                begins,
                at,
            )
        at += 1


def _paragraph(node: ast.expr) -> str:
    """The text of one argument of a statement, or nothing for a displayed equation and for code."""
    match node:
        case ast.Constant(value=str(text)):
            pass
        case ast.JoinedStr(values=parts):
            text = "".join(
                str(p.value) if isinstance(p, ast.Constant) else _put_in(p) for p in parts
            )
        case _:
            return ""
    return "" if text.lstrip().startswith("$display") else text.strip()


def _put_in(value: ast.expr) -> str:
    """What stands for a value in a text: a number, or a claim, which is a whole sentence."""
    call = getattr(value, "value", None)
    return "0." if getattr(getattr(call, "func", None), "attr", "") == "claim" else "0"


def _cut_sentences(name: str, text: str) -> Iterator[str]:
    """Every argument of a statement is a paragraph, so it ends a sentence unless a displayed
    equation follows. Every argument of a list is an item, which ends a sentence as well."""
    for call in ast.walk(ast.parse(text)):
        if not isinstance(call, ast.Call):
            continue
        if getattr(call.func, "attr", "") == "statement":
            for one, two in pairwise(call.args[1:]):
                end, start = _paragraph(one), _paragraph(two)
                if end and start and end[-1] not in ".:":
                    yield f"{name}:{two.lineno}: a new paragraph in a sentence: `{start[:24]}`"
        elif getattr(call.func, "id", "") in ("bullets", "steps"):
            for item in call.args:
                words = _paragraph(item)
                if words and words[-1] not in ".:?!)":
                    yield f"{name}:{item.lineno}: an item ends in a sentence: `{words[-24:]}`"


def _string(node: ast.expr) -> str | None:
    """The text of a string, with a 0 for each field in it, or None for other code."""
    match node:
        case ast.Constant(value=str(text)):
            return text
        case ast.JoinedStr(values=parts):
            return "".join(str(p.value) if isinstance(p, ast.Constant) else "0" for p in parts)
    return None


def _docstrings(module: ast.Module) -> set[int]:
    kinds = (ast.Module, ast.FunctionDef, ast.ClassDef)
    first = (node.body[0] for node in ast.walk(module) if isinstance(node, kinds) and node.body)
    return {id(node.value) for node in first if isinstance(node, ast.Expr)}


def _names(node: ast.AST) -> Iterator[tuple[int, str]]:
    """The titles that stand in the code without a mark: of the paper, of a theorem, of a column."""
    match node:
        case ast.Assign(targets=[ast.Name(id="TITLE" | "SUBTITLE")], value=value):
            yield node.lineno, _string(value) or ""
        case ast.Call(func=ast.Name(id="Result"), args=[_, _, title, *_]):
            yield title.lineno, _string(title) or ""
        case ast.Call(func=ast.Name(id=str(called)), args=args) if "table" in called:
            for argument in args:
                if isinstance(argument, ast.Tuple):
                    yield from ((item.lineno, _string(item) or "") for item in argument.elts)


def style(name: str, text: str) -> Iterator[str]:
    """What a program can see of `docs/style.md` in one Python file of a paper."""
    module = ast.parse(text)
    skipped = _docstrings(module)
    said: dict[str, int] = {}
    for node in ast.walk(module):
        # the arguments of a call are one paragraph, or stand beside each other
        parts = node.args if isinstance(node, ast.Call) else [node]
        words = [_string(p) for p in parts if isinstance(p, ast.expr) and id(p) not in skipped]
        paragraph = " ".join(" ".join(word.split()) for word in words if word)
        for rule, pattern in (
            ("a paper stands alone", SERIES),
            ("the text is impersonal", IMPERSONAL),
            ("a contraction", CONTRACTION),
        ):
            for found in pattern.finditer(paragraph):
                near = paragraph[max(0, found.start() - 24) : found.end() + 16]
                said.setdefault(f"{rule}: `{near}`", node.lineno)
        titles = list(_names(node))
        if len(words) == 1 and words[0] and not isinstance(node, ast.Call):
            titles += [(node.lineno, m[1]) for m in [LEAD.match(words[0].lstrip())] if m]
        match node:
            case ast.Assign(targets=[ast.Name(id="TITLE")], value=ast.Constant(value=str(title))):
                if len(title) > ONE_LINE:
                    said.setdefault(f"the title fills more than one line: `{title}`", node.lineno)
        for line, title in titles:
            if NOT_A_NAME.search(title):
                said.setdefault(f"a heading names its content: `{title.strip()}`", line)
        # both print the words of the series that stand in the kits up to v2
        if isinstance(node, ast.alias) and node.name in ("SERIES", "opening"):
            said.setdefault(f"a paper stands alone: `{node.name}` of the kit", node.lineno)
    for problem, line in sorted(said.items(), key=lambda item: item[1]):
        yield f"{name}:{line}: {problem}"


def problems(name: str, text: str) -> Iterator[str]:
    """What is wrong in the strings of one Python file."""
    yield from _cut_sentences(name, text)
    skipped = (tokenize.NL, tokenize.COMMENT)
    lines = io.StringIO(text).readline
    tokens = [t for t in tokenize.generate_tokens(lines) if t.type not in skipped]
    for token in tokens:
        if token.type == tokenize.STRING:
            prefix, _, body = STRING.fullmatch(token.string).groups()
            code = None if "f" in prefix.lower() else FIELD.search(body)
            if code:
                line = token.start[0] + body[: code.start()].count("\n")
                yield f"{name}:{line}: `{code[0]}` is printed as it stands"
    for one, two in pairwise(_pieces(tokens)):
        joined = one.ends + 1 == two.begins and one.line != two.line and one.last and two.first
        if joined and not SPACED.search(one.last) and not two.first[0].isspace():
            words = f"{one.last[-12:]}{two.first[:12]}"
            yield f"{name}:{two.line}: no space between two strings: `{words}`"


def _given(function: ast.FunctionDef) -> Iterator[ast.Name]:
    """The names that get a value in a function itself, not in a loop inside brackets."""
    waiting: list[ast.AST] = [*function.body]
    while waiting:
        node = waiting.pop()
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            yield node
        elif isinstance(node, ast.AugAssign):
            waiting.append(node.value)
        elif not isinstance(node, OWN_NAMES):
            waiting += ast.iter_child_nodes(node)


def second_values(name: str, text: str) -> Iterator[str]:
    """Names of a section that stand for two things. The text is put together after the last of them
    has got its value, so that every sentence prints the second."""
    for function in ast.walk(ast.parse(text)):
        if isinstance(function, ast.FunctionDef):
            lines: dict[str, int] = {}
            for node in sorted(_given(function), key=lambda node: node.lineno):
                first = lines.setdefault(node.id, node.lineno)
                if first != node.lineno and node.id != "_":
                    yield f"{name}:{node.lineno}: `{node.id}` has a value from line {first}"


def _style(paper: Paper) -> Iterator[str]:
    for path in sorted((paper.folder / "paper").rglob("*.py")):
        if path.parent.name == "sections" or path.name in PRINTED:
            yield from style(str(path.relative_to(ROOT)), path.read_text(encoding="utf-8"))
    sources = paper.folder / "paper" / "refs.bib"
    if sources.is_file():
        notes = re.findall(r"(?m)^\s*note\s*=.*$", sources.read_text(encoding="utf-8"))
        for fault in SERIES.finditer("\n".join(notes)):
            yield f"{sources.relative_to(ROOT)}: a paper stands alone: `{fault[0]}`"


def main() -> None:
    found = [
        problem
        for paper in papers()
        for path in sorted((paper.folder / "paper").rglob("*.py"))
        for problem in problems(str(path.relative_to(ROOT)), path.read_text(encoding="utf-8"))
    ]
    for paper in papers():
        for path in sorted((paper.folder / "paper" / "sections").glob("*.py")):
            found += second_values(str(path.relative_to(ROOT)), path.read_text(encoding="utf-8"))
        faults = list(_style(paper))
        if paper.status == "finished":
            found += faults
        elif faults:
            print(f"{paper.folder.name} is in progress: {len(faults)} faults of style are left")
    if found:
        sys.exit("\n".join(found))
    print("no slip of typing, and the style of docs/style.md as far as a program sees it")


if __name__ == "__main__":
    main()
