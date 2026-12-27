"""Look for faults of typing that a paper prints and that no other check sees.

    python3 tools/wording.py          # every paper; the quick gate runs it

The text of a paper stands in Python strings, and a long sentence is made of several of them. Three
faults compile and pass every test:

- two strings that follow each other without a space, so that two words run together in print;
- a field such as `{sig(x)}` in a string without its `f`, so that the paper prints the code;
- a comma between two halves of a sentence of a statement or of a list, so that it is printed as
  two paragraphs or as two items.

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

from papers import ROOT, papers

FIELD = re.compile(r"(?<!\{)\{[a-z_]\w*(?:\.\w|\(|\[)[^{}]*\}")
STRING = re.compile(r"([a-zA-Z]*)(\"\"\"|'''|\"|')(.*)\2", re.DOTALL)
SPACED = re.compile(r"(?:\s|\\n)$")
# from Python 3.12 on, a string with fields is several tokens
OPENS, MIDDLE, CLOSES = (
    getattr(tokenize, f"FSTRING_{name}", None) for name in ("START", "MIDDLE", "END")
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
            text = "".join(str(p.value) if isinstance(p, ast.Constant) else "0" for p in parts)
        case _:
            return ""
    return "" if text.lstrip().startswith("$display") else text.strip()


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


def main() -> None:
    found = [
        problem
        for paper in papers()
        for path in sorted((paper.folder / "paper").rglob("*.py"))
        for problem in problems(str(path.relative_to(ROOT)), path.read_text(encoding="utf-8"))
    ]
    if found:
        sys.exit("\n".join(found))
    print("no words run together, no cut sentence, and no code that is printed as text")


if __name__ == "__main__":
    main()
