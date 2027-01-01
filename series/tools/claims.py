"""Check that a paper claims what Lean proves, with every condition, wherever it repeats a result.

    python3 tools/claims.py              # every paper: list the claims that leave out a condition
    python3 tools/claims.py 8            # Part VIII only
    python3 tools/claims.py 8 --write    # also rewrite claims.md and the claims in the README
    python3 tools/claims.py 8 --outside  # what the summaries say beside the claims

A numbered statement is compared with Lean by a referee. What went wrong most often is the
sentence that repeats it: in the abstract, the contributions, the conclusions, the advice to an
assessor or the README. Each of them was worded anew, and conditions were lost on the way. So such a
sentence is worded once, in the paper's `claims.toml`, and every other place takes it from there.

    [conditions."no primary load"]
    words = ["no primary load", "without a primary load"]    # any of these states it
    unless = ["with or without a primary load"]              # but not as a part of these
    lean = ["Part1.nortonRelax"]                              # what it is in the Lean statements

    [model]                                                  # said once for the whole paper
    "0 < E" = "the modulus is positive"

    [plain]                                             # sentences that only sound like a result
    "The bounds of @ainsworth1977 are" = "about the work of others"

    [[claim]]
    key = "bound"
    rests = ["F13"]                      # its Lean statements
    advice = true                        # it tells an assessor what is conservative
    text = "For Norton creep without a primary load ... at most {kappa} times ..."
    numbers.kappa = "master_curve.peak:2+"          # from results.json, to two digits, up
    without."constant shelves" = "the claim is about the case without them"

What Lean asks for in a statement is every condition listed in `statements.md`, and every definition
of the series that the statement names, because a definition holds conditions as well: "no primary
load" can stand in the equation that is solved. Each of them is linked to a condition, or left to
the model with a reason. A claim has the words of each condition of its statements, or a reason
under `without`. A claim that rests on computed cases or on tests, and not on Lean, says so: it has
a `source`, and under `also` the conditions that it has to name.

The sections take a claim with `paper.claim("bound")`. In the README it stands between two
comments, and `--write` fills it in. In the summaries of a paper (abstract, contributions,
conclusions, what it means for an assessment, README) a sentence outside the claims may not say what
is conservative, what bounds what or what always holds, unless it cites a source or stands under
`plain` with the reason why it claims nothing.

`claims.md` is generated. It shows each claim with its conditions beside their Lean form. A program
finds a condition without words. Whether the words say what Lean says, a referee has to judge.

This is an aid for the text, and no paper has to have a `claims.toml`. What it lists does not stop a
paper: the results are held by Lean, the algebra, the tests and the reviews, and not by the wording.

Standard library only, so it runs with any Python from 3.11.
"""

import argparse
import json
import re
import textwrap
import tomllib
from collections.abc import Iterator
from dataclasses import dataclass, field
from decimal import ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN, Context, Decimal

from papers import PAPERS, Paper, papers

SERIES_NAME = re.compile(r"\bPart\d+\.[\w.'₀-₉]+")
ANYTHING = "…"  # in a `lean` pattern: any text
MARKED = re.compile(r"(<!-- claim: ([\w-]+) -->\n).*?(<!-- end of claim -->)", re.S)
SUMMARY = re.compile(
    r"abstract|contributions|conclusion|implications|assessment|^README(?! / In this folder)", re.I
)
SAYS_A_RESULT = re.compile(
    r"\b(?:non-)?conservative(?:ly)?\b|\bbound(?:s|ed)\b|\b(?:upper|lower) bound\b"
    r"|\bdoes not exceed\b|\bfor (?:every|any|all)\b|\b(?:always|never|cannot)\b",
    re.I,
)
PART = re.compile(r"\n\s*\n|\n(?=\s*(?:- |\d+\. |\|))")  # a paragraph, an item or a row of a table
LEAD_IN = re.compile(r"^(?:- |\d+\. )?(?:\*\*[^*]+\*\*)?\s*")  # an item's mark and its heading
SENTENCE = re.compile(r"(?<=[.!?:])\s+(?=[*$\[(]*[A-Z0-9])")
SEE = r"(?: \([^()]*(?:\([^()]*\)[^()]*)*\))?\."  # the end of a claim: " (Theorem 2(i))."
FIELDS = {"key", "text", "rests", "advice", "numbers", "without", "source", "also"}
GREEK = (
    r"alpha|beta|gamma|delta|epsilon|zeta|eta|theta|kappa|lambda|mu|nu|xi|rho|sigma|tau|phi|chi|psi"
    r"|omega|Gamma|Delta|Theta|Lambda|Sigma|Phi|Psi|Omega"
)


@dataclass(frozen=True)
class Statement:
    """What a numbered Lean statement asks for: its conditions and the definitions it names."""

    proved: bool
    needs: tuple[str, ...]


@dataclass
class Claim:
    key: str
    text: str = ""
    rests: list[str] = field(default_factory=list)
    advice: bool = False
    numbers: dict[str, str] = field(default_factory=dict)
    without: dict[str, str] = field(default_factory=dict)  # condition: why the claim lacks it
    source: str = ""
    also: list[str] = field(default_factory=list)


def statements(paper: Paper) -> dict[str, Statement]:
    """Every numbered statement of statements.md, by its ID."""
    page = (paper.folder / "statements.md").read_text(encoding="utf-8")
    found = {}
    for section in re.split(r"^(?=###? )", page, flags=re.M):
        head = re.match(r"### (\w+): `([^`]+)` \((.*)\)\n", section)
        if not head:
            continue
        listed = re.search(r"^Conditions: (.*)\.$", section, re.M)
        conditions = re.findall(r"`([^`]+)`", listed[1]) if listed else []
        code = re.search(r"```lean\n(.*?)```", section, re.S)[1]
        names = [name for name in SERIES_NAME.findall(code)[1:]]  # the first is its own
        found[head[1]] = Statement(head[3] == "proved", tuple(dict.fromkeys(conditions + names)))
    return found


def passages(text: str, page: str = "") -> dict[str, str]:
    """The passages of a page in Markdown by their headings: "Introduction / Background". The
    abstract is one as well, although it stands under no heading."""
    found: dict[str, list[str]] = {}
    path: list[str] = []
    fenced = False
    for line in text.splitlines():
        fenced ^= line.lstrip().startswith("```")
        heading = None if fenced else re.match(r"(#+) (.*?)(?: \{#[^}]*\})?$", line)
        if heading:
            level = max(len(heading[1]) - 2, 0)
            path = [*path[:level], heading[2]] if len(heading[1]) > 1 else []
            continue
        if line.startswith("**Abstract.**"):
            path = ["Abstract"]
        elif line.startswith("**Keywords:**"):
            path = ["Keywords"]
        found.setdefault(" / ".join([*([page] if page else []), *(path or ["Title"])]), []).append(
            line
        )
    return {name: "\n".join(lines).strip() for name, lines in found.items() if "".join(lines)}


def latex(text: str) -> str:
    """The formulas of a claim as GitHub reads them. The papers write `$n_1 <= 1$`, `$x^*$`."""

    def formula(found: re.Match) -> str:
        said = found[1]
        said = re.sub(rf"(?<![\w\\])({GREEK})(?![a-z])", r"\\\1", said)
        said = re.sub(r"([_^])\(([^()]*)\)", r"\1{\2}", said)
        said = said.replace("<=", r"\le").replace(">=", r"\ge").replace("!=", r"\ne")
        return "$" + said.replace("\\/", "/").replace("^*", r"^\ast") + "$"

    return re.sub(r"\$([^$]+)\$", formula, text)


def _flat(text: str) -> str:
    return " ".join(text.split())


class Claims:
    """The claims of one paper, and what is wrong with them."""

    def __init__(self, paper: Paper) -> None:
        self.paper = paper
        path = paper.folder / "claims.toml"
        self.exists = path.exists()
        given = tomllib.loads(path.read_text(encoding="utf-8")) if self.exists else {}
        self.conditions: dict[str, dict] = given.get("conditions", {})
        self.model: dict[str, str] = given.get("model", {})
        self.plain: dict[str, str] = given.get("plain", {})
        entries = given.get("claim", [])
        self.unknown = sorted({name for entry in entries for name in entry} - FIELDS)
        self.claims = [
            Claim(**{name: value for name, value in entry.items() if name in FIELDS})
            for entry in entries
        ]
        self.lean = statements(paper)
        results = paper.folder / "paper" / "results.json"
        self.results = json.loads(results.read_text(encoding="utf-8")) if results.exists() else {}

    # ------------------------------------------------------------------- a claim and its conditions

    def needs(self, claim: Claim) -> list[str]:
        """Everything that the Lean statements of a claim ask for."""
        found = [need for i in claim.rests if i in self.lean for need in self.lean[i].needs]
        return list(dict.fromkeys(found))

    def named(self, need: str) -> list[str]:
        """The conditions that something in Lean is linked to."""
        return [
            name
            for name, condition in self.conditions.items()
            if any(_fits(pattern, need) for pattern in condition.get("lean", []))
        ]

    def left_to_model(self, need: str) -> str:
        return next((why for pattern, why in self.model.items() if _fits(pattern, need)), "")

    def asked(self, claim: Claim) -> dict[str, list[str]]:
        """Each condition that a claim has to state, with what it is in Lean."""
        found: dict[str, list[str]] = {name: [] for name in claim.also}
        for need in self.needs(claim):
            for name in self.named(need):
                found.setdefault(name, []).append(need)
        return found

    def words(self, claim: Claim, condition: str) -> str:
        """The words of a claim that state a condition, if it has any."""
        linked = self.conditions.get(condition, {})
        text = self.text(claim).lower()
        for other in linked.get("unless", []):
            text = text.replace(other.lower(), "")
        return next((words for words in linked.get("words", []) if words.lower() in text), "")

    def text(self, claim: Claim) -> str:
        """A claim with its numbers in it."""
        said = _flat(claim.text)
        for name, source in claim.numbers.items():
            said = said.replace(f"{{{name}}}", self.number(source))
        return said

    def number(self, source: str) -> str:
        """`"master_curve.peak:2"` is that entry of results.json to two significant digits. A limit
        is rounded to the side on which it stays true: `:2+` rounds up and `:2-` rounds down."""
        path, _, digits = source.partition(":")
        value = self.results
        for name in path.split("."):
            value = value[int(name) if isinstance(value, list) else name]
        rounding = {"+": ROUND_CEILING, "-": ROUND_FLOOR}.get(digits[-1], ROUND_HALF_EVEN)
        count = int(digits.rstrip("+-"))
        rounded = Context(count, rounding).create_decimal(str(float(value)))
        return f"{rounded.quantize(Decimal(1).scaleb(rounded.adjusted() + 1 - count)):f}"

    # --------------------------------------------------------------------------- what is wrong

    def problems(self) -> Iterator[str]:
        if not self.exists:
            return
        if self.unknown:
            yield f"claims.toml has unknown fields: {', '.join(self.unknown)}"
        keys = [claim.key for claim in self.claims]
        yield from (f"two claims have the key {key!r}" for key in {*keys} if keys.count(key) > 1)
        for claim in self.claims:
            yield from (f"claim {claim.key!r}: {problem}" for problem in self._wrong(claim))
        yield from self._unlinked()
        yield from self._outdated()
        yield from self._outside()

    def _wrong(self, claim: Claim) -> Iterator[str]:
        for i in claim.rests:
            if i not in self.lean:
                yield f"there is no Lean statement {i}"
            elif not self.lean[i].proved:
                yield f"{i} is not proved"
        if not claim.rests and not (claim.source and claim.also):
            yield "it rests on no Lean statement, so it needs a `source` and `also`"
        text = self.text(claim)
        if left := re.findall(r"\{\w+\}", text):
            yield f"{', '.join(left)} has no entry under `numbers`"
        if "@" in text:
            yield "a claim stands alone: say where to read more with `paper.claim(key, see=...)`"
        if not text.endswith("."):
            yield "a claim ends with a full stop"
        asked = self.asked(claim)
        for condition, needs in asked.items():
            if not self.words(claim, condition) and not claim.without.get(condition):
                where = f", which Lean has as {'; '.join(needs)}" if needs else ""
                yield f"it does not say {condition!r}{where}"
        for condition in claim.without:
            if condition not in asked:
                yield f"`without` names {condition!r}, which its statements do not ask for"
            elif self.words(claim, condition):
                yield f"`without` names {condition!r}, and the text states it"

    def _unlinked(self) -> Iterator[str]:
        """What Lean asks for and the paper does not link, and links to nothing."""
        needs = dict.fromkeys(need for claim in self.claims for need in self.needs(claim))
        for need in needs:
            if not self.named(need) and not self.left_to_model(need):
                users = [claim.key for claim in self.claims if need in self.needs(claim)]
                yield f"nothing says what `{need}` is in words (claims {', '.join(users)})"
        patterns = [p for c in self.conditions.values() for p in c.get("lean", [])]
        for pattern in (*patterns, *self.model):
            if not any(_fits(pattern, need) for need in needs):
                yield f"claims.toml links `{pattern}`, and no claim rests on it"

    def _outdated(self) -> Iterator[str]:
        page = self.paper.folder / "claims.md"
        if not page.exists() or page.read_text(encoding="utf-8") != self.page():
            yield "claims.md is old: run tools/claims.py --write"
        readme = self.paper.folder / "README.md"
        if readme.read_text(encoding="utf-8") != self.readme():
            yield "the claims in the README are old: run tools/claims.py --write"

    def summaries(self) -> dict[str, str]:
        """The passages that repeat results: of printed.md, and the whole README."""
        found = {}
        for name, page in (("printed.md", ""), ("README.md", "README")):
            path = self.paper.folder / name
            if path.exists():
                found |= passages(path.read_text(encoding="utf-8"), page)
        return {name: text for name, text in found.items() if SUMMARY.search(name)}

    def outside(self) -> Iterator[tuple[str, str]]:
        """Each sentence of the summaries that is not a claim, with the passage it stands in."""
        texts = [self.text(claim) for claim in self.claims]
        ours = sorted({*texts, *map(latex, texts)}, key=len, reverse=True)
        for name, passage in self.summaries().items():
            for part in PART.split(re.sub(r"```.*?```|<!--.*?-->", "\n\n", passage, flags=re.S)):
                rest = LEAD_IN.sub("", _flat(part))
                for claim in ours:
                    rest = re.sub(re.escape(claim.removesuffix(".")) + SEE, " ", rest)
                yield from ((name, said.strip()) for said in SENTENCE.split(rest) if said.strip())

    def _outside(self) -> Iterator[str]:
        for name, sentence in self.outside():
            allowed = "[@" in sentence or any(start in sentence for start in self.plain)
            if (said := SAYS_A_RESULT.search(sentence)) and not allowed:
                yield f"{name}: {said[0]!r} outside a claim: {textwrap.shorten(sentence, 110)}"
        shown = " ".join(_flat(text) for text in self.summaries().values())
        whole = self.paper.folder / "printed.md"
        shown += _flat(whole.read_text(encoding="utf-8")) if whole.exists() else ""
        for claim in self.claims:
            text = self.text(claim).removesuffix(".")
            if text not in shown and latex(text) not in shown:
                yield f"claim {claim.key!r} stands nowhere in the paper"

    # ----------------------------------------------------------------------- what is generated

    def page(self) -> str:
        """The paper's claims.md."""
        lines = [
            f"# {self.paper.title}: claims (generated)",
            "",
            "Generated by `python3 tools/claims.py --write` from `claims.toml` and",
            "`statements.md`. Do not edit. Every place that repeats a result takes it from here:",
            "the abstract, the contributions, the conclusions, the advice to an assessor and the",
            "README. Beside each condition stands what it is in Lean. A referee compares the two.",
            "",
        ]
        for title, chosen in (
            ("Advice to an assessor", [c for c in self.claims if c.advice]),
            ("Other claims", [c for c in self.claims if not c.advice]),
        ):
            if chosen:
                lines += [f"## {title}", "", *(line for c in chosen for line in self._entry(c))]
        used = {need for claim in self.claims for need in self.needs(claim)}
        left = {
            pattern: why
            for pattern, why in self.model.items()
            if any(_fits(pattern, need) for need in used)
        }
        if left:
            lines += ["## What the claims leave to the model", ""]
            lines += ["| In Lean | Why no claim repeats it |", "|---|---|"]
            lines += [f"| `{_cell(pattern)}` | {why} |" for pattern, why in left.items()]
        if self.plain:
            lines += ["", "## Sentences that only sound like a result", ""]
            lines += [f'- "{start} ...": {why}.' for start, why in self.plain.items()]
        return "\n".join(lines).rstrip() + "\n"

    def _entry(self, claim: Claim) -> Iterator[str]:
        yield from (f"### `{claim.key}`", "", f"> {self.text(claim)}", "")
        lean = f"Lean: {', '.join(claim.rests)}." if claim.rests else ""
        source = f"Source: {claim.source}." if claim.source else ""
        yield from (" ".join(filter(None, (lean, source))), "")
        asked = self.asked(claim)
        if asked:
            yield from ("| Condition | Its words in the claim | In Lean |", "|---|---|---|")
            for name, needs in asked.items():
                said = self.words(claim, name)
                words = f'"{_cell(said)}"' if said else f"None: {claim.without.get(name, '')}"
                in_lean = ", ".join(f"`{_cell(need)}`" for need in needs) or "None"
                yield f"| {name} | {words} | {in_lean} |"
            yield ""

    def readme(self) -> str:
        """The README with each claim as it is worded now."""
        texts = {claim.key: latex(self.text(claim)) for claim in self.claims}

        def fill(found: re.Match) -> str:
            text = texts.get(found[2], f"There is no claim {found[2]}.")
            whole = re.sub(r"\$[^$]+\$", lambda m: m[0].replace(" ", "\0"), text)  # no break in it
            lines = textwrap.fill(whole, 110, break_on_hyphens=False).replace("\0", " ")
            return f"{found[1]}{lines}\n{found[3]}"

        return MARKED.sub(fill, (self.paper.folder / "README.md").read_text(encoding="utf-8"))

    def write(self) -> None:
        (self.paper.folder / "claims.md").write_text(self.page(), encoding="utf-8")
        (self.paper.folder / "README.md").write_text(self.readme(), encoding="utf-8")


def _fits(pattern: str, need: str) -> bool:
    return bool(re.fullmatch(".*".join(map(re.escape, pattern.split(ANYTHING))), need))


def _cell(text: str) -> str:
    """Text for a cell of a table, where a bar would end it."""
    return text.replace("|", "\\|")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("numbers", nargs="*", type=int)
    parser.add_argument("--write", action="store_true", help="rewrite claims.md and the README")
    parser.add_argument("--outside", action="store_true", help="list what the summaries say beside")
    options = parser.parse_args()
    for paper in papers():
        if options.numbers and paper.number not in options.numbers:
            continue
        claims = Claims(paper)
        if options.write and claims.exists:
            claims.write()
        if options.outside:
            print("".join(f"{name}: {sentence}\n" for name, sentence in claims.outside()), end="")
            continue
        problems = list(claims.problems())
        name = paper.folder.relative_to(PAPERS)
        advice = sum(claim.advice for claim in claims.claims)
        count = f"{len(claims.claims)} claims, {advice} of them advice"
        print(f"{name}: {count}; {len(problems)} problems")
        print("".join(f"  {problem}\n" for problem in problems), end="")


if __name__ == "__main__":
    main()
