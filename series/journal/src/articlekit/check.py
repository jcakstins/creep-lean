"""What a program can check in the words of an article: that its figures, tables, sections, formal
statements and references to the supplement are counted right, and the rules of style."""

from __future__ import annotations

import re
import subprocess
import sys
from collections.abc import Iterable, Iterator

from .part import SERIES

sys.path.append(str(SERIES / "tools"))
from wording import CONTRACTION, IMPERSONAL, NOT_A_NAME
from wording import SERIES as OF_THE_SERIES

KINDS = "Theorem|Proposition|Corollary|Lemma|Definition"
IN_SUPPLEMENT = r"(?! of the [Ss]upplement| in the [Ss]upplement|\d|\.\d)"
CITATION = re.compile(r"\[[^\[\]]*@[^\[\]]*\]")
# What pandoc 3.1.3 writes wrongly for the PDF, without a remark.
MISPRINTED = re.compile(r"\\(?:bar\{|[bB]igg?[lr]?\b|lVert|rVert)|(?<!left)(?<!right)\\\|")
TYPED = re.compile(r"(?<![\w.{:^-])\d+(?:[ \u00a0]\d{3})*(?:\.\d+)?(?![\w}])")


def problems(draft: str, text: str, results: Iterable[str]) -> Iterator[str]:
    """Every fault in an article. `draft` is what was written, `text` the same with its numbers and
    equations. `results` are the names of the results that the supplement states ("Theorem S3")."""
    body = re.sub(r"\{>>.*?<<\}", "", text, flags=re.S)
    body = CITATION.sub("", body)
    flat = " ".join(body.split())
    for kind, short in (("Fig.", r"Figs?\."), ("Table", r"Tables?")):
        made = [int(n) for n in re.findall(rf"\*\*{re.escape(kind)} (\d+)\.\*\*", flat)]
        if made != list(range(1, len(made) + 1)):
            yield f"the captions of {kind} count {made}"
        without = re.sub(rf"\*\*{re.escape(kind)} \d+\.\*\*", "", flat)
        used = {
            int(n)
            for n in re.findall(rf"\b{short} (\d+)(?:\([a-z]\)|[a-z])?{IN_SUPPLEMENT}", without)
        }
        if kind == "Fig.":
            used |= {int(n) for n in re.findall(rf"\bFigures? (\d+){IN_SUPPLEMENT}", without)}
        yield from (f"{kind} {n} is mentioned and does not exist" for n in sorted(used - set(made)))
        yield from (f"{kind} {n} is not mentioned in the text" for n in sorted(set(made) - used))
    yield from _sections(body, flat)
    yield from _statements(body, flat, set(results))
    if typed := re.findall(r"\bEqs?\. \(\d+\)|\bEquation \(\d+\)", draft):
        yield f"equation numbers typed by hand: {typed}"
    if wrong := sorted(set(MISPRINTED.findall(draft))):
        yield f"the PDF shows these wrongly, use \\overline, \\left and \\right: {wrong}"
    for name, rule in (
        ("not impersonal", IMPERSONAL),
        ("a contraction", CONTRACTION),
        ("names the series", OF_THE_SERIES),
    ):
        yield from (
            f"{name}: ...{flat[max(0, m.start() - 40) : m.end() + 20]}..."
            for m in rule.finditer(flat)
        )
    for head in re.findall(r"^#+ (?:[\d.]+ )?(.+?)\s*$", body, re.M):
        if NOT_A_NAME.search(head):
            yield f"not a noun phrase: the heading {head!r}"


def _sections(body: str, flat: str) -> Iterator[str]:
    top = [int(n) for n in re.findall(r"^# (\d+)\. ", body, re.M)]
    if top != list(range(1, len(top) + 1)):
        yield f"the sections count {top}"
    below = re.findall(r"^## (\d+)\.(\d+) ", body, re.M)
    for section in {a for a, _ in below}:
        count = [int(b) for a, b in below if a == section]
        if count != list(range(1, len(count) + 1)) or int(section) not in top:
            yield f"the subsections of Section {section} count {count}"
    exist = {str(n) for n in top} | {f"{a}.{b}" for a, b in below}
    used = set(re.findall(rf"\bSections? (\d+(?:\.\d+)*){IN_SUPPLEMENT}", flat))
    yield from (f"Section {n} is mentioned and does not exist" for n in sorted(used - exist))


def _statements(body: str, flat: str, results: set[str]) -> Iterator[str]:
    made = re.findall(rf"^\*\*({KINDS}) (\d+)(?: \(|\.)", body, re.M)
    if [int(n) for _, n in made] != list(range(1, len(made) + 1)):
        yield f"the formal statements count {[' '.join(pair) for pair in made]}"
    names = {" ".join(pair) for pair in made}
    for kind, number in re.findall(rf"\b({KINDS}) (S?\d+(?:\.\d+)?)", flat):
        name = f"{kind} {number}"
        if name not in (results if number.startswith("S") else names):
            yield f"{name} is mentioned and is not stated"
    numbers = {name.split()[1] for name in results}
    for number in set(re.findall(r"\bS\d+(?:\.\d+)?\b", flat)) - numbers:
        yield f"{number} is mentioned and the supplement does not state it"


def counts(text: str) -> dict[str, int]:
    """How long an article is. The words are those from the introduction to the conclusions."""
    plain = subprocess.run(
        ["pandoc", "--from=markdown", "--to=plain", "--wrap=none"],
        input=re.sub(r"\{>>.*?<<\}", "", text, flags=re.S),
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    main = re.search(r"^1\. Introduction$.*?(?=^Data availability$)", plain, re.M | re.S)
    abstract = re.search(r"^Abstract$(.*?)^Keywords", plain, re.M | re.S)
    return {
        "words in the abstract": len(abstract[1].split()) if abstract else 0,
        "words": len(main[0].split()) if main else 0,
        "figures": len(re.findall(r"\*\*Fig\. \d+\.\*\*", text)),
        "tables": len(re.findall(r"\*\*Table \d+\.\*\*", text)),
        "formal statements": len(re.findall(rf"^\*\*(?:{KINDS}) \d+(?: \(|\.)", text, re.M)),
    }


def typed_numbers(draft: str, printed: str) -> list[str]:
    """The numbers that were typed into the draft and stand in no technical paper that it uses. They
    may be right, and a reader has to see where each comes from."""
    words = CITATION.sub(
        "", re.sub(r"\{>>.*?<<\}|\{\{.*?\}\}|\{[^{}]*\}|\]\([^)]*\)", "", draft, flags=re.S)
    )
    counted = rf"(?:Section|Fig\.|Table|conclusion|{KINDS}) \d[\d.]*|^#+ [\d.]+|^\d+\. "
    words = re.sub(counted, "", words, flags=re.M)
    known = printed.replace("\u00a0", " ")
    return sorted(
        {
            n
            for n in TYPED.findall(words)
            if not re.search(rf"(?<![\d.]){re.escape(n)}(?![\d]|\.\d)", known)
        }
    )
