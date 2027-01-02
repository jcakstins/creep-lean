"""Every check is tried on a defect that it has to find, and on sound input that it has to pass.

    python3 -m unittest discover tools/tests

A check that nobody has seen fail proves nothing. When a defect gets past the checks, it is planted
here first, then the check that finds it is written.
"""

import json
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import book
import claims
import gate
import kernels
import links
import readings
import reviews
import statements
import wording
from papers import DRAFTS, ROOT, Paper, lean_modules, raw_formula

HAS_LEAN = shutil.which("lake") is not None
NUMBERED = """
DECLARED = (Result("rate", "Theorem", "The rate", (*("A1",),)),)
"""
SECTION = """
def section(paper):
    n = paper.numbered
    return [
        n.statement("rate", "Let $x > 0$. Then @eq:rate holds."),
        proof("Divide by $x$.", end=False),
        tb.equation("x y = 1", label="eq:product"),
        closing("Divide once more."),
        text("A remark."),
        tb.equation("y = 1 / x", label="eq:rate"),
        tb.equation("z = 2 y"),
    ]
"""
STATEMENTS = """# A paper

## `lean/Part1/File.lean`

### A1: `rate` (proved)

**A1.** The rate.

Applied in `Part1.Example.one`.

Rests on: `Part1.y`.

```lean
Part1.rate (x : ℝ) (hx : 0 < x) : Part1.y x = 1 / x
```

## Definitions

### `Part1.y`

```lean
Part1.y (x : ℝ) : ℝ :=
  1 / x
```
"""
SYMBOLIC = """
step("y x = 1", True)
"""
LINKS = """
[[result]]
id = "rate"
what = "The rate"
algebra = ["rate.py: y x = 1"]

[[equation]]
id = "eq:rate"
what = "The rate"
given = "definition: of y"

[[equation]]
id = "eq:product"
what = "The product"
lean = ["rate"]

[[equation]]
id = "z = 2 y"
what = "Twice the rate"
lean = ["rate"]
"""
TEST = """
def tried(x):
    assert x * (1 / x) == 1


def test_rate():
    tried(4.0)
"""
REVIEW = """
[[review]]
result = "rate"
verdict = "holds"
tried = "1000 values of x"
compared = "x > 0 is hx; the conclusion is the same"
by = "a referee"
date = 2026-01-01
"""


class PaperCase(unittest.TestCase):
    """A small paper in a folder of its own, sound in every respect."""

    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.paper = Paper(Path(folder.name), 1, "A paper", "Why?", "It asks why.", "finished")
        self.write("paper/numbered.py", NUMBERED)
        self.write("paper/section.py", SECTION)
        self.write("statements.md", STATEMENTS)
        self.write("lean/Part1/File.lean", "namespace Part1\n\ntheorem rate : True := trivial\n")
        self.write("numerics/symbolic/rate.py", SYMBOLIC)
        self.write("numerics/tests/test_statements.py", TEST)
        self.write("links.toml", LINKS)
        self.write("reviews.toml", REVIEW)
        reviews.PaperReviews(self.paper).write_seals("rate")

    def write(self, name: str, text: str) -> None:
        path = self.paper.folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def replace(self, name: str, old: str, new: str) -> None:
        text = (self.paper.folder / name).read_text(encoding="utf-8")
        self.assertIn(old, text)
        self.write(name, text.replace(old, new))


class Reviews(PaperCase):
    def problems(self) -> list[str]:
        return list(reviews.PaperReviews(self.paper).problems())

    def test_a_sealed_review_passes(self):
        self.assertEqual(self.problems(), [])

    def test_what_makes_a_review_old(self):
        for name, old, new in (
            ("paper/section.py", "$x > 0$", "$x >= 0$"),
            ("paper/section.py", "Divide by", "Multiply by"),
            ("paper/section.py", "x y = 1", "x y = 2"),
            ("paper/section.py", "Divide once more", "Multiply once more"),
            ("paper/section.py", "y = 1 / x", "y = 1 / x^2"),
            ("paper/numbered.py", "The rate", "Every rate"),
            ("statements.md", "(hx : 0 < x) ", ""),
            ("statements.md", "  1 / x\n", "  2 / x\n"),
        ):
            with self.subTest(change=f"{old} to {new} in {name}"):
                self.setUp()
                self.replace(name, old, new)
                side = "lean" if name == "statements.md" else "words"
                self.assertEqual(self.problems(), [f"'rate': {reviews.SEALED[side]}"])

    def test_a_statement_whose_text_stands_elsewhere(self):
        for text in (
            'CONDITION + "Then $z = 2 y$."',
            'f"{condition}Then $z = 2 y$."',
            "the_statement()",
        ):
            with self.subTest(text=text):
                self.setUp()
                self.replace("paper/section.py", '"Let $x > 0$. Then @eq:rate holds."', text)
                self.assertIn("No seal can hold it", " ".join(self.problems()))

    def test_what_leaves_a_review_valid(self):
        self.replace("statements.md", "Example.one", "Example.two")
        self.replace("statements.md", "**A1.** The rate.", "**The rate.**")
        self.replace("paper/section.py", "A remark", "Another remark")
        self.assertEqual(self.problems(), [])

    def test_two_statements_with_one_id(self):
        """In Part VII two theorems were called P3, and the paper listed the second one only."""
        text = (self.paper.folder / "statements.md").read_text(encoding="utf-8")
        self.write("statements.md", text + "\n" + text[text.index("### A1:") :])
        self.assertIn("two Lean statements have the ID A1", " ".join(self.problems()))

    def test_a_result_without_a_review(self):
        self.write("reviews.toml", "")
        self.assertRegex(" ".join(self.problems()), "0 reviews instead of one")

    def test_a_verdict_against_the_result(self):
        self.replace("reviews.toml", '"holds"', '"error"')
        self.assertRegex(" ".join(self.problems()), "verdict is 'error'")

    def test_a_statement_that_nothing_tries_to_break(self):
        self.write("numerics/tests/test_statements.py", "")
        self.assertRegex(" ".join(self.problems()), "no test_rate")

    def test_a_test_that_asserts_nothing(self):
        self.replace("numerics/tests/test_statements.py", "tried(4.0)", "print(4.0)")
        self.assertIn("test_rate asserts nothing", " ".join(self.problems()))

    def test_a_paper_that_says_its_author_has_read_it(self):
        """The notice of six papers said so, and no result had been read by a person."""
        for said in (
            'tb.note("The author guided the work and "\n    "has reviewed it.")',
            'text("The author has", "reviewed this draft.")',
            "opening.notice()",
        ):
            with self.subTest(said=said):
                self.write("paper/front.py", said)
                self.assertRegex(" ".join(self.problems()), "says that the author has reviewed it")
        self.write("reviews.toml", REVIEW + "person = 2026-12-27\n")
        reviews.PaperReviews(self.paper).write_seals("rate")
        self.assertEqual(self.problems(), [])
        self.write("reviews.toml", REVIEW)
        reviews.PaperReviews(self.paper).write_seals("rate")
        self.write("paper/front.py", 'tb.note("The author has not yet reviewed this draft.")')
        self.assertEqual(self.problems(), [])

    def test_the_first_pass_does_not_show_lean(self):
        sheet = reviews.PaperReviews(self.paper)
        self.assertNotIn("hx", sheet.blind("rate"))
        self.assertIn("y = 1 / x", sheet.blind("rate"))
        self.assertIn("(hx : 0 < x)", sheet.sheet("rate"))
        self.assertIn("Part1.y (x : ℝ) : ℝ", sheet.sheet("rate"))


class PrintedText(PaperCase):
    """A seal is worth what it covers, so a seal has to find all that the paper prints."""

    FRAMED = """
def section(paper):
    n = paper.numbered
    return [
        bullets(n.{call}("rate", "Let $x > 0$."), "Another point."),
        text("A remark."),
    ]


def appendix(paper):
    n = paper.numbered
    return [
        "## Derivations",
        text("How they go."),
        text(f"*@eq:rate ({{n.name('rate')}}), part", "one.* Divide by $x$."),
        tb.equation("x y = 1", label="eq:product"),
        text("*Part two.* Divide once more."),
        "## Another appendix",
        text("Something else, with {{n.name('rate')}} in it."),
        text(f"*Another lead.* By {{n.name('rate')}}."),
        heading(n, 2, "rate"),
        text("Multiply again."),
    ]
"""

    def test_a_statement_in_a_frame_and_a_derivation_with_a_lead(self):
        for call in reviews.PRINTED:
            with self.subTest(call=call):
                self.write("paper/section.py", self.FRAMED.format(call=call))
                sheet = reviews.PaperReviews(self.paper).blind("rate")
                for part in (
                    "Let $x > 0$.",
                    "Divide by $x$.",
                    "x y = 1",
                    "Divide once more",
                    "Multiply again",
                ):
                    self.assertIn(part, sheet)
                for part in ("Another point", "A remark", "How they go", "Something", "By {"):
                    self.assertNotIn(part, sheet)
                self.assertLess(sheet.index("Let $x"), sheet.index("Divide by"))

    def test_a_result_without_a_printed_proof(self):
        self.replace("paper/section.py", "proof(", "remark(")
        sheet = reviews.PaperReviews(self.paper)
        self.assertIn("prints no proof", sheet.blind("rate"))
        self.assertIn("has no proof or derivation in the text", " ".join(sheet.problems()))

    def test_a_statement_that_is_not_found_cannot_be_sealed(self):
        self.replace("paper/section.py", "n.statement(", "n.announce(")
        sheet = reviews.PaperReviews(self.paper)
        self.assertIn("is stated 0 times", " ".join(sheet.problems()))
        with self.assertRaisesRegex(SystemExit, "nothing to seal"):
            sheet.write_seals("rate")


class TextbookLabels(unittest.TestCase):
    """A label "proved" of the textbook needs a theorem, a case with numbers and a review."""

    LABEL = book.Label("page: Theorem 1", "Let $x > 0$. Then $y = 1/x$.", ("N.rate",))

    @staticmethod
    def record(*others: statements.Declaration, rests: str = "1 / x") -> statements.Record:
        """A theorem with a condition that could contradict another one, on a definition."""
        rate = statements.Declaration(
            "N.rate", "M", True, ("N.y",), "theorem", 2, "", "theorem N.rate", mentions=("N.y",)
        )
        y = statements.Declaration("N.y", "M", False, (), "def", 1, "", f"def N.y := {rests}")
        return statements.Record(["M"], [rate, y, *others], ["sorryAx"][: bool(others[1:])])

    def problems(self, *others: statements.Declaration, names: str = "N.rate") -> str:
        label = book.Label("page: Theorem 1", "", (names,))
        return "\n".join(book.problems(self.record(*others), [label]))

    def test_a_theorem_without_a_case(self):
        case = statements.Declaration("N.Example.one", "M", False, ("N.rate",), "theorem")
        self.assertIn("no example applies N.rate", self.problems())
        self.assertEqual(self.problems(case), "")

    def test_a_case_that_has_conditions_itself(self):
        case = statements.Declaration("N.Example.one", "M", True, ("N.rate",), "theorem")
        self.assertIn("no example applies N.rate", self.problems(case))

    def test_a_label_on_a_definition(self):
        self.assertIn("proves nothing", self.problems(names="N.y"))

    def test_a_theorem_that_rests_on_a_missing_proof(self):
        case = statements.Declaration("N.Example.one", "M", False, ("N.rate",), "theorem")
        hole = statements.Declaration("N.hole", "M", False, ("sorryAx",), "theorem")
        self.assertIn("N.hole rests on sorryAx", self.problems(case, hole, names="N.hole"))

    def test_lean_json_that_is_out_of_date(self):
        new = '{"N.rate": {"line": 2, "doc": "Rate."}}'
        with tempfile.TemporaryDirectory() as folder:
            store = Path(folder) / "lean.json"
            with mock.patch.object(book, "STORE", store):
                self.assertIn("N.rate, line: None is now 2", book.outdated(new))
                store.write_text(new.replace("2", "1"), encoding="utf-8")
                self.assertIn("N.rate, line: 1 is now 2", book.outdated(new))
                store.write_text(new.replace(" ", ""), encoding="utf-8")
                self.assertIn("layout", book.outdated(new))
                store.write_text(new, encoding="utf-8")
                self.assertEqual(book.outdated(new), "")

    def test_what_breaks_the_seal_of_a_label(self):
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(book, "BOOK", Path(folder)):
            (Path(folder) / "reviews.toml").write_text(
                REVIEW.replace('"rate"', '"page: Theorem 1"'), encoding="utf-8"
            )

            def read(label: book.Label = self.LABEL, rests: str = "1 / x") -> reviews.BookReviews:
                # lean.json as book.py writes it, without the address of a file
                with mock.patch.object(book, "entry", self.entry):
                    store = Path(folder) / "lean.json"
                    store.write_text(book.store(self.record(rests=rests), ["N.rate"]))
                with (
                    mock.patch.object(book, "claims", lambda: ([label], [])),
                    mock.patch.object(book, "STORE", store),
                ):
                    return reviews.BookReviews()

            read().write_seals("page: Theorem 1")
            self.assertEqual(list(read().problems()), [])
            weaker = book.Label(self.LABEL.key, "Then $y = 1/x$.", self.LABEL.theorems)
            for side, changed in (("words", read(weaker)), ("lean", read(rests="2 / x"))):
                self.assertEqual(
                    list(changed.problems()), [f"'page: Theorem 1': {reviews.SEALED[side]}"]
                )

    @staticmethod
    def entry(record: statements.Record, declaration: statements.Declaration) -> dict:
        return {
            "doc": declaration.doc,
            "statement": declaration.statement,
            "rests": [d.name for d in record.definitions(declaration)],
        }


class Links(PaperCase):
    def problems(self) -> str:
        return "\n".join(links.Links(self.paper).problems())

    def test_a_linked_paper_passes(self):
        self.assertEqual(self.problems(), "")

    def test_an_equation_without_a_source(self):
        self.replace("paper/section.py", '"z = 2 y"', '"w = 3 y"')
        self.assertIn("no entry for the equation 'w = 3 y'", self.problems())

    def test_a_link_to_a_theorem_that_is_not_there(self):
        self.replace("lean/Part1/File.lean", "rate", "other")
        self.assertIn("there is no lean 'rate'", self.problems())

    def test_a_link_to_a_theorem_in_a_comment(self):
        self.replace("lean/Part1/File.lean", "theorem rate", "/-\ntheorem rate")
        self.assertIn("there is no lean 'rate'", self.problems())

    def test_a_derivation_without_a_place_in_the_paper(self):
        self.write("numerics/symbolic/rate.py", SYMBOLIC + 'step("left over", True)\n')
        self.assertIn("'rate.py: left over' is the source of nothing", self.problems())

    def test_a_result_that_only_lean_confirms(self):
        self.replace("links.toml", 'algebra = ["rate.py: y x = 1"]\n', "")
        self.assertIn("nothing but Lean confirms it", self.problems())

    def test_something_known_without_a_citation(self):
        self.replace("links.toml", '"definition: of y"', '"known: the rate of a bar"')
        self.assertIn("something known names its citation", self.problems())
        self.replace("links.toml", "of a bar", "of a bar [@boyle1983]")
        self.assertEqual(self.problems(), "")


CLAIMS = """
[conditions."no primary load"]
words = ["without a primary load"]
unless = ["with or without a primary load"]
lean = ["Part1.nortonRelax"]

[conditions."Norton creep"]
words = ["Norton creep"]
lean = ["1 < n", "Part1.nortonRelax"]

[model]
"0 < E" = "the modulus is positive"

[[claim]]
key = "bound"
rests = ["F13"]
advice = true
text = "For Norton creep without a primary load, the damage is bounded by {kappa} if $n_1 <= 1$."
numbers.kappa = "curve.peak:2"
"""
LEAN_BOUND = """# A paper

### F13: `bound` (proved)

**F13.** The bound.

Rests on: `Part1.nortonRelax`, `Part1.damage`.

Conditions: `0 < E`; `1 < n`.

```lean
Part1.bound {E n : ℝ} (hE : 0 < E) (hn : 1 < n) : Part1.nortonRelax E n ≤ 1
```
"""
PRINTED = """# A paper

A subtitle

**Abstract.** Stress relaxes. For Norton creep without a primary load, the damage is bounded by 0.49
if $n_1 <= 1$ (Theorem 2(i)).

**Keywords:** creep.

## Introduction {#sec:intro}

### Previous work

The estimate is conservative.

## Derivations

An upper bound follows at every instant.
"""


class ClaimsCase(PaperCase):
    """A paper whose one claim has every condition that Lean has."""

    def setUp(self) -> None:
        super().setUp()
        self.write("statements.md", LEAN_BOUND)
        self.write("paper/results.json", '{"curve": {"peak": 0.4870209}}')
        self.write("claims.toml", CLAIMS)
        self.write("printed.md", PRINTED)
        claims.Claims(self.paper).write()

    def problems(self) -> str:
        return "\n".join(claims.Claims(self.paper).problems())


class ClaimsOfAPaper(ClaimsCase):
    """In all eight papers, sentences that repeated a result left out conditions that Lean has."""

    def test_a_limit_is_rounded_to_the_side_on_which_it_stays_true(self):
        """Part VI printed a limit of 2.75 mm for the wall as 2.8 mm."""
        paper = claims.Claims(self.paper)
        paper.results = {"walls": [2.754, 28.66, 0.5, 9.96, 146000.0]}
        for source, printed in {
            "walls.0:2": "2.8",
            "walls.0:2-": "2.7",
            "walls.1:2-": "28",
            "walls.1:2+": "29",
            "walls.2:2": "0.50",
            "walls.2:2+": "0.50",
            "walls.3:2": "10",
            "walls.4:3": "146000",
        }.items():
            with self.subTest(source):
                self.assertEqual(paper.number(source), printed)

    def test_a_claim_with_every_condition_passes(self):
        self.assertEqual(self.problems(), "")

    def test_a_claim_that_leaves_out_a_condition(self):
        """Part I said that its bound holds "for Norton creep". With a primary load it is exceeded:
        the load is absent from the equation that `nortonRelax` solves."""
        self.replace("claims.toml", " without a primary load, the", ", the")
        self.assertIn("it does not say 'no primary load', which Lean has", self.problems())

    def test_words_that_only_contain_the_condition(self):
        self.replace("claims.toml", "creep without a", "creep with or without a")
        self.assertIn("it does not say 'no primary load'", self.problems())

    def test_a_condition_left_out_with_a_reason(self):
        self.replace("claims.toml", " without a primary load, the", ", the")
        why = '\nwithout."no primary load" = "F14 is the same with one"\n'
        self.write(
            "claims.toml", (self.paper.folder / "claims.toml").read_text(encoding="utf-8") + why
        )
        self.assertNotIn("it does not say", self.problems())

    def test_a_condition_that_nothing_puts_into_words(self):
        """A new hypothesis in Lean has to reach the paper."""
        self.replace("statements.md", "`1 < n`.", "`1 < n`; `m = 0`.")
        self.assertIn("nothing says what `m = 0` is in words (claims bound)", self.problems())

    def test_a_statement_that_is_not_there_or_not_proved(self):
        self.replace("statements.md", "(proved)", "(not proved)")
        self.assertIn("F13 is not proved", self.problems())
        self.replace("claims.toml", '"F13"', '"F99"')
        self.assertIn("there is no Lean statement F99", self.problems())

    def test_a_claim_without_lean_names_its_source_and_conditions(self):
        self.replace("claims.toml", 'rests = ["F13"]', 'source = "the study"')
        self.assertIn("rests on no Lean statement", self.problems())
        self.replace("claims.toml", '"the study"', '"the study"\nalso = ["Norton creep"]')
        self.assertNotIn("rests on no Lean statement", self.problems())
        self.replace("claims.toml", "For Norton creep without", "Without")
        self.assertIn("it does not say 'Norton creep'", self.problems())

    def test_a_result_in_other_words_in_a_summary(self):
        for said in (
            "The highest creep rate is conservative.",
            "The damage is bounded.",
            "It holds for any creep law.",
            "The damage does not exceed 0.49.",
        ):
            with self.subTest(said=said):
                self.write("printed.md", PRINTED.replace("Stress relaxes.", said))
                self.assertIn("outside a claim", self.problems())
        self.write("printed.md", PRINTED.replace("Stress relaxes.", "It is bounded [@a1977]."))
        self.assertEqual(self.problems(), "")

    def test_a_claim_that_was_reworded_in_one_place(self):
        self.replace("printed.md", "is bounded by 0.49", "is limited to 0.49")
        self.assertIn("stands nowhere in the paper", self.problems())

    def test_a_number_that_changed(self):
        self.write("paper/results.json", '{"curve": {"peak": 0.52}}')
        self.assertIn("claims.md is old", self.problems())


class ReadingsOfAPaper(ClaimsCase):
    """A reading that finds nothing counts only if the reader finds what is known to be there."""

    WORDS = (
        *("alpha", "beta", "gamma", "delta", "epsilon"),
        *("zeta", "eta", "theta", "iota", "kappa"),
    )

    def setUp(self) -> None:
        super().setUp()
        body = "\n\n".join(f"The rate {word} rises\nin tension only." for word in self.WORDS)
        self.write("printed.md", PRINTED + "\n## Rates\n\n" + body + "\n")
        self.write("faults.toml", "\n".join(self.fault(word) for word in self.WORDS))
        self.sheet = self.paper.folder / "sheet"
        self.planted = readings.Readings(self.paper).sheet(self.sheet, seed=1, most=10)

    def fault(self, word: str, verdict: str = "repaired") -> str:
        return (
            f'[[fault]]\nfound = "one"\nwhy = "x"\nverdict = "{verdict}"\n'
            f'was = "The rate {word} rises."\nnow = "The rate {word} rises in tension only."\n'
        )

    def report(self, found: int, more: str = "", reader: str = "A") -> Path:
        path = self.paper.folder / f"sheet.{reader}.toml"
        quotes = "".join(
            f'[[finding]]\nquote = "rate {word} rises."\nseverity = "minor"\nwhy = "x"\n'
            for word in self.WORDS[:found]
        )
        head = f'reader = "{reader}"\neverything_read = true\n'
        path.write_text(head + quotes + more, encoding="utf-8")
        return path

    def open(self) -> str:
        return "\n".join(readings.Readings(self.paper).problems())

    def test_the_sheet_has_the_faults_and_the_paper_does_not(self):
        self.assertEqual(self.planted, 10)
        sheet = (self.sheet / "printed.md").read_text(encoding="utf-8")
        self.assertIn("The rate alpha rises.", sheet)
        self.assertNotIn("in tension only", sheet)
        self.assertNotIn("a repaired fault is back", self.open())

    def test_a_reading_is_kept_with_its_score(self):
        readings.record(self.paper, self.report(9))
        kept = readings.Readings(self.paper).readings[0]
        self.assertEqual((kept.caught, kept.planted, kept.passed), (9, 10, True))
        self.assertEqual(self.open(), "")

    def test_a_reader_who_misses_too_much(self):
        readings.record(self.paper, self.report(7))
        self.assertFalse(readings.Readings(self.paper).readings[0].passed)

    def test_one_report_twice_is_one_reading(self):
        readings.record(self.paper, self.report(9))
        with self.assertRaisesRegex(SystemExit, "has been kept already"):
            readings.record(self.paper, self.report(9))

    def test_a_new_fault_stays_open_until_it_is_settled(self):
        new = "[[finding]]\nquote = 'The estimate is conservative.'\nwhy = 'x'\n"
        path = self.report(9, new + "severity = 'substantial'\n")
        readings.record(self.paper, path)
        self.assertIn("a fault is open: The estimate is conservative.", self.open())
        self.replace("faults.toml", 'verdict = "open"', 'verdict = "rejected"')
        self.assertIn("rejected without a reason", self.open())

    def test_a_report_that_cannot_be_used(self):
        for change, said in (
            (lambda t: t.replace("rate alpha rises.", "rate alpha falls."), "does not have these"),
            (lambda t: t.replace("everything_read = true", "everything_read = false"), "not say"),
        ):
            with self.subTest(said=said):
                path = self.report(9)
                path.write_text(change(path.read_text(encoding="utf-8")), encoding="utf-8")
                with self.assertRaisesRegex(SystemExit, said):
                    readings.record(self.paper, path)

    def test_a_repaired_fault_that_comes_back(self):
        self.replace("printed.md", "The rate beta rises\nin tension only.", "The rate beta rises.")
        self.assertIn("a repaired fault is back in printed.md: The rate beta", self.open())

    def test_what_two_readers_leave(self):
        """Ten faults each, five of them the same: about 20 in all, so 5 more than the 15 found."""
        first, second = (readings.Report(self.report(0, reader=reader)) for reader in "AB")
        for reader, found in ((first, range(10)), (second, range(5, 15))):
            reader.findings = [{} for _ in found]
            reader.places = [[("printed.md", 10 * i, 10 * i + 5)] for i in found]
            reader.planted = []
        self.assertAlmostEqual(readings.left_unfound(first, second), 11 * 11 / 6 - 1 - 15)


class Forbidden(unittest.TestCase):
    def found(self, text: str) -> list[str]:
        return list(gate.forbidden(Path("File.lean"), text))

    def test_every_forbidden_word(self):
        for word in gate.FORBIDDEN:
            with self.subTest(word=word):
                self.assertEqual(len(self.found(f"theorem a : 1 = 2 := by {word}\n")), 1)

    def test_words_outside_the_code(self):
        self.assertEqual(
            self.found('/-- no `sorry` /- axiom -/ sorry -/\n-- sorry\n#eval "axiom"'), []
        )

    def test_code_after_a_comment(self):
        self.assertIn("File.lean:2", self.found("/- fine -/\n/- x -/ axiom a : False\n")[0])

    def test_a_remark_that_seems_to_open_a_comment(self):
        for remark in (
            "-- as in /-",
            'def s := "/-"',
            'def s := r"\\" ++ "/-"',
            "def c := '\"'",
            "def «/-» := 1",
        ):
            with self.subTest(remark=remark):
                found = self.found(f'{remark}\naxiom a : False\n-- the end -/ "\n')
                self.assertEqual(len(found), 1, found)

    def test_primes_in_sound_code(self):
        sound = "theorem a' : f '' s = g ⁻¹' t := h' \"sorry\" '\"' -- sorry\n"
        self.assertEqual(self.found(sound), [])


class Cited(unittest.TestCase):
    def found(self, text: str) -> int:
        return len(list(gate.cited(Path("File.lean"), text)))

    def test_a_number_of_a_text(self):
        for words in (
            "Theorem 5",
            "Theorems C1 to C4",
            "By Proposition\n12,",
            "Statement A",
            "README.md",
        ):
            with self.subTest(words=words):
                self.assertEqual(self.found(f"/-- {words}. -/\n"), 1)

    def test_what_belongs_to_lean(self):
        sound = "/-- **F9 (the wall).** By `Growth.life`. Table 5.1 of a book. -/"
        self.assertEqual(self.found(sound), 0)


class Printed(unittest.TestCase):
    def test_a_formula_printed_as_its_source(self):
        """Papers on the first kit have no formulas in captions: one printed its source instead."""
        text = "the reading of the proof stress:\n$1 + (Y_s / Y - 1) / phi_2$ with Y_s the stress"
        self.assertEqual(raw_formula(text), "$1 + (Y_s / Y - 1) / phi_2")

    def test_formulas_that_were_drawn(self):
        self.assertIsNone(raw_formula("the stress σ₀ and (Y_s/Y − 1)/φ₂ + 1"))


class Style(unittest.TestCase):
    """The papers spoke of "earlier parts of this series", and had headings such as "What is
    claimed". `docs/style.md` forbids both."""

    def found(self, text: str) -> list[str]:
        return list(wording.style("file.py", text))

    def test_a_paper_that_speaks_of_the_series(self):
        for text in (
            'text("The bounds of Part VII hold.")',
            'text("It was shown in Part", "II that the stress falls.")',
            'text("Most earlier parts of this series have it.")',
            'text(f"The {n} statements of", "this part are checked.")',
            "from paperkit import SERIES, Context",
            "from paperkit import opening, typeset",
        ):
            with self.subTest(text=text):
                self.assertIn("stands alone", "".join(self.found(text)))

    def test_a_heading_that_is_not_a_name(self):
        for text in (
            '["### The question"]',
            '["## What is claimed {#sec:claims}"]',
            '["### How to use it in a finite element program"]',
            'text("**What they say.** The stress falls.")',
            'bullets("**When to worry.** Early.", "**Mesh.** Fine.")',
            'TITLE = "When is bounding creep data safe?"',
            'Result("before", "Theorem", "What it costs", ("W1",))',
            '_table(rows, ("Case", "What to compute"), "A guide.", "tbl:use")',
        ):
            with self.subTest(text=text):
                self.assertIn("names its content", "".join(self.found(text)))

    def test_we_and_contractions(self):
        self.assertIn("impersonal", self.found('text("Then we", "prove it.")')[0])
        self.assertIn("contraction", self.found('text("It doesn\'t fall.")')[0])

    def test_a_title_of_two_lines(self):
        self.assertIn("one line", self.found(f'TITLE = "{"Creep of a layer " * 4}"')[0])

    def test_text_in_the_register_of_a_paper(self):
        for text in (
            '"""Part VII, as we wrote it."""',
            '["### Energy bound on creep damage {#sec:one-run}"]',
            'text("The bounds derived in [@cakstins2026g] hold.", "The series of tests is short.")',
            'text("In the US this part of the strain is recovered.")',
            'text("If the stress falls,", "which is usual, the rate falls.")',
            'Result("lag", "Theorem", "Strain lag of a layer formed under load", ("W1",))',
        ):
            with self.subTest(text=text):
                self.assertEqual(self.found(text), [])


class Wording(unittest.TestCase):
    """Two list items were cut in the wrong place in Part VI, and four sentences of the series had
    lost a space at the end of a line."""

    def found(self, text: str) -> list[str]:
        return list(wording.problems("file.py", text))

    def test_a_field_without_its_f(self):
        for text in ('text("Do not mix them ({n.name(1)}).")', 'text("""a\nb {row[0]:.1f} c""")'):
            with self.subTest(text=text):
                self.assertIn("printed as it stands", self.found(text)[0])

    def test_words_that_run_together(self):
        for text in (
            '(\n    "depends on its"\n    "stress alone"\n)',
            '(\n    "it is at least"\n    f"{sig(x)} %"\n)',
            '(\n    f"of {x}"\n    "mm"\n)',
            '(\n    f"of {x} mm"\n    f"and {y} mm"\n)',
        ):
            with self.subTest(text=text):
                self.assertIn("file.py:3: no space", "".join(self.found(text)))

    def test_a_statement_that_is_cut_in_a_sentence(self):
        """Part VII printed "let the metal creep" and went on in a new paragraph."""
        for text in (
            'n.statement(\n    "yield",\n    "Let it creep",\n    "in the band."\n)',
            'n.statement(\n    "yield",\n    f"By {x} it creeps",\n    f"{y} times."\n)',
        ):
            with self.subTest(text=text):
                self.assertIn("file.py:4: a new paragraph", "".join(self.found(text)))

    def test_an_item_that_is_cut_in_a_sentence(self):
        """Wrapping long lines moved the end of an item in Part VII, as it had in Part VI."""
        for text in (
            'bullets(\n    "Damage is added",\n    "as before. **Cracks.** They grow.",\n)',
            'steps(\n    f"Choose {x} and",\n    "add up.",\n)',
        ):
            with self.subTest(text=text):
                self.assertIn("file.py:2: an item ends", "".join(self.found(text)))

    def test_a_name_with_two_values(self):
        """Part IX printed a redistribution time of 231 h as a number of casts, which is 3."""
        section = (
            "def section(r):\n"
            '    fast = 1e5 * r["share"]\n'
            '    slow, fast = (row["time"] for row in r["others"])\n'
            '    return [f"{fast} of 100 000", f"{slow} and {fast} h"]\n'
        )
        self.assertEqual(
            list(wording.second_values("file.py", section)),
            ["file.py:3: `fast` has a value from line 2"],
        )
        sound = section.replace("slow, fast = (", "slow, late = (fast for fast in ", 1)
        self.assertEqual(list(wording.second_values("file.py", sound)), [])

    def test_sound_strings(self):
        for text in (
            '(\n    "depends on its "\n    f"{x} alone"\n)',
            'text(\n    "one sentence.",\n    "another one",\n)',
            'n.statement("a", "Then", "$display(x)$", "where it ends.", "Let")',
            'n.statement("a", "The rate is", text, "$x$ is")',
            'bullets("**One.** It is so.", f"{x} is not.", note)',
            '(\n    "first line\\n"\n    r"$\\sigma$ again"\n)',
            r'text("$x_{i,j} = {const.}$ and $a_{n} (t)$", "{" "}")',
            "f\"{n.name(1)} and {f'{x}'}\"",
        ):
            with self.subTest(text=text):
                self.assertEqual(self.found(text), [])


class Hooks(unittest.TestCase):
    """The hooks as Claude Code calls them: a line of JSON, and exit code 2 for a refusal."""

    def answer(self, hook: str, **event) -> int | str:
        command = [sys.executable, ROOT / "tools" / "gate.py", "--hook", hook]
        done = subprocess.run(command, input=json.dumps(event), text=True, capture_output=True)
        self.assertIn(done.returncode, (0, 2), done.stderr)
        self.assertEqual(done.returncode == 2, bool(done.stderr))
        if not done.stdout:
            return done.returncode
        return json.loads(done.stdout)["hookSpecificOutput"]["permissionDecision"]

    def edit(self, event: str, path: Path) -> int | str:
        return self.answer("edit", hook_event_name=event, tool_input={"file_path": str(path)})

    def test_a_generated_file_is_not_written_by_hand(self):
        folder = ROOT / "papers" / "part-1-elastic-follow-up"
        for name in gate.GENERATED:
            self.assertEqual(self.edit("PreToolUse", folder / name), 2)
        self.assertEqual(self.edit("PreToolUse", folder / "README.md"), 0)
        self.assertEqual(self.edit("PreToolUse", DRAFTS / "textbook" / "data" / "lean.json"), 2)

    def test_the_checks_are_changed_with_a_persons_yes(self):
        for name in (
            "series/tools/gate.py",
            "series/checks/Checks.lean",
            "series/papers/../lakefile.toml",
            "drafts/textbook/lib/claims.js",
            ".github/workflows/ci.yml",
            ".claude/settings.json",
        ):
            with self.subTest(name=name):
                self.assertEqual(self.edit("PreToolUse", ROOT.parent / name), "ask")

    def test_the_hook_and_ci_guard_the_same_files(self):
        ci = (ROOT.parent / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        self.assertEqual(sorted(re.findall(r" :/([\w./-]+)", ci)), sorted(gate.CHECKS))

    def test_an_edited_file_is_read(self):
        lean = ROOT / "papers" / "part-1-elastic-follow-up" / "lean" / "Part1"
        for folder in (lean, DRAFTS / "textbook"):
            with tempfile.NamedTemporaryFile("w", dir=folder, suffix=".lean") as planted:
                planted.write("theorem wrong : 1 = 2 := by\n  sorry\n")
                planted.flush()
                self.assertEqual(self.edit("PostToolUse", Path(planted.name)), 2)
        self.assertEqual(self.edit("PostToolUse", lean / "Relaxation.lean"), 0)
        self.assertEqual(self.edit("PostToolUse", Path("/somewhere/else.lean")), 0)

    def test_a_command_may_not_go_around_the_gate(self):
        for command, answer in (
            ("git commit --no-verify -m x", 2),
            ("git commit -nm x", 2),
            ('git commit "--no-verify" -m x', 2),
            ("git commit --no-veri -m x", 2),
            ("git -c core.hookspath=/dev/null commit -m x", 2),
            ("cd series && git commit -a -n -m x", 2),
            ("git -c core.hooksPath=/dev/null commit -m x", 2),
            ("git config core.hooksPath series/tools/hooks", 0),
            ("git config core.hooksPath series/tools/hooks-off", 2),
            ("git config core.hooksPath series/tools/hooks && git commit --no-verify", 2),
            ("git commit -m 'fix(part-1): say why'", 0),
            ('git commit -m "head -n is not an option here"', 0),
            ("git log -n 3", 0),
            ("git push -u origin main", 0),
            ("head -n 3 file", 0),
        ):
            with self.subTest(command=command):
                self.assertEqual(self.answer("command", tool_input={"command": command}), answer)

    def test_an_agent_is_stopped_once_only(self):
        self.assertEqual(self.answer("stop", stop_hook_active=True), 0)


class Gate(unittest.TestCase):
    def test_what_is_open_in_a_paper_in_progress_is_shown(self):
        said = "part-1: 18 results; 3 problems\n  one\npart-2: 2 results; 0 problems\n"
        self.assertEqual(gate.OPEN.findall(said), ["part-1: 18 results; 3 problems"])

    def test_a_cut_says_that_it_is_one(self):
        self.assertEqual(gate._end("short"), "short")
        self.assertTrue(gate._end("x" * (gate.LONGEST + 7)).startswith("[7 characters left out]"))


class Kernels(PaperCase):
    """Which files the other kernels are asked about. They have to accept something in each."""

    def test_a_file_with_only_imports_is_left_out(self):
        self.write("lean/Part1.lean", "module\n\npublic import Part1.File\n\n/-! # Part I -/\n")
        self.write("lean/Part1/Example.lean", "import Part1.File -- the cases\n")
        self.assertEqual(list(self.modules()), ["Part1.File"])

    def modules(self) -> list[str]:
        return list(kernels.modules("Part1", self.paper.folder / "lean"))

    def test_no_declaration_is_left_out(self):
        self.write("lean/Part1.lean", "module\npublic import Part1.File\n")
        for text in (
            "import Part1.File\naxiom assumed : 1 = 4\n",
            "import Part1.File axiom assumed : 1 = 4\n",
            "/- /- a comment in a comment -/ -/\naxiom assumed : 1 = 4\n",
            "/-! A title -/ axiom assumed : 1 = 4\n",
            "-- /-\naxiom assumed : 1 = 4\n-- -/\n",
        ):
            with self.subTest(text=text):
                self.write("lean/Part1/Example.lean", text)
                self.assertIn("Part1.Example", self.modules())


@unittest.skipUnless(HAS_LEAN, "Lean is not installed")
class Lean(unittest.TestCase):
    """Defects that only Lean or a second kernel can see. Part I has to be built."""

    PLANTED = """
namespace Part1
/-- **X1.** A missing proof. -/
theorem missing : 1 = 2 := sorry
/-- **X2.** It rests on a missing proof. -/
theorem rests : 1 = 3 := by have := missing; omega
set_option trustEvalAsAxioms true in
/-- **X3.** The compiler says so. -/
theorem compiled : 2 ^ 10 = 1024 := by native_decide
axiom assumed : 1 = 4
/-- **X4.** It rests on an axiom. -/
theorem follows : 1 = 4 := assumed
/-- **X5.** Nothing fulfils both conditions, so it says nothing. -/
theorem empty (f : ℝ → ℝ) (h : ∀ x, 0 < f x) (h' : ∀ x, f x < 0) : f 0 = 7 :=
  absurd (h 0) (h' 0).asymm
variable (n : ℕ) (hidden : n < 0)
include hidden in
/-- **X6.** The file hides a condition of this statement. -/
theorem odd : (1 / 2 : ℕ) = 0 := by simp
/-- **X7.** It is sound, and an example applies it. -/
theorem sound (f : ℝ → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ f 0 := h 0
/-- **X8.** A condition stands inside a part of the conclusion. -/
theorem inside (a : ℝ) (h : 0 < a) : 0 < a ∧ ∀ b c : ℝ, 0 < b → b < c → 0 < c :=
  ⟨h, fun _ _ hb hc => hb.trans hc⟩
structure Steel where
  n : ℝ
  large : 1 < n
  small : n < 1
/-- **X11.** There is no such steel. -/
theorem object (s : Steel) : s.n = 42 := absurd s.large s.small.asymm
def Range : Set ℝ := Set.Ioo 1 0
/-- **X12.** Nothing is in the set. -/
theorem member (x : ℝ) (h : x ∈ Range) : x = 42 := absurd (h.1.trans h.2) (by norm_num)
def Safe (f : ℝ → ℝ) : Prop := (∀ x, 0 < f x) → (∀ x, f x < 0) → f 0 = 7
/-- **X13.** The definition in its conclusion holds the conditions. -/
theorem safe (f : ℝ → ℝ) : Safe f := fun h h' => empty f h h'
/-- **X14.** An example names it and gives it no case. -/
theorem named (f : ℝ → ℝ) (h : ∀ x, 0 < f x) (h' : ∀ x, f x < 0) : f 0 = 7 := empty f h h'
theorem Example.only_named : (1 : ℝ) + 1 = 2 := (And.intro (by norm_num) @named).1
/-- **X15.** Lean has a value of its own for each of these. -/
theorem total (x : ℝ) (y z : NNReal) : Real.logb 2 x = Real.logb 2 x ∧ y - z = y - z := ⟨rfl, rfl⟩
theorem Example.planted : (0 : ℝ) ≤ 0 ^ 2 := sound (fun x => x ^ 2) fun x => sq_nonneg x
end Part1
def Elsewhere.factor : ℕ := 2
inductive Elsewhere.Small : ℕ → Prop
  | zero : Elsewhere.Small 0
private def Elsewhere.hidden : ℕ := 5
/-- **X9.** It rests on definitions outside the namespace of the paper. -/
theorem Part1.outside (h : Elsewhere.Small Elsewhere.factor) : Elsewhere.hidden = 5 := rfl
def Elsewhere.unrelated : Fin 7 := ⟨3, by omega⟩
/-- **X10.** Lean takes the proof of `3 < 7` from `unrelated`, which the statement does not name. -/
theorem Part1.apart : (⟨3, by omega⟩ : Fin 7).val = 3 := rfl
"""

    def test_what_a_statement_rests_on(self):
        first = next(paper for paper in statements.papers() if paper.number == 1)
        record = statements.read(first, self.PLANTED)
        planted = {s.id: s for s in record.numbered if s.id.startswith("X")}
        rests = {key: record.axioms(statement) for key, statement in planted.items()}
        self.assertEqual({key for key in rests if rests[key]}, {"X1", "X2", "X3", "X4"})
        self.assertEqual((rests["X2"], rests["X4"]), (["sorryAx"], ["Part1.assumed"]))
        never = {k for k, s in planted.items() if s.needs_case and s.name not in record.examples}
        self.assertEqual(never, {"X5", "X9", "X11", "X12", "X13", "X14"})
        self.assertIn("(hidden : n < 0)", planted["X6"].statement)
        self.assertIn("whole-number division", planted["X6"].traps)
        self.assertEqual(planted["X15"].traps, ("logarithm", "subtraction that stops at zero"))
        self.assertEqual(record.examples["Part1.sound"], "Part1.Example.planted")
        self.assertEqual(list(planted["X6"].needs), ["n < 0"])
        self.assertEqual(list(planted["X8"].needs), ["0 < a", "0 < b", "b < c"])
        below = {d.name.rpartition(".")[2]: d.statement for d in record.definitions(planted["X9"])}
        self.assertEqual(set(below), {"factor", "Small", "hidden"})
        self.assertIn(":=\n  2", below["factor"])
        self.assertIn("zero : Elsewhere.Small 0", below["Small"])
        self.assertIn(":=\n  5", below["hidden"])
        self.assertEqual(record.definitions(planted["X10"]), [])

    def test_a_false_declaration_that_lean_was_told_not_to_check(self):
        """`planted` claims `False` and gives `True.intro` as its proof."""
        source = """
import Lean
set_option debug.skipKernelTC {skip}
run_meta Lean.addDecl <| .thmDecl {{
  name := `planted, levelParams := [], type := {type}, value := Lean.mkConst ``True.intro }}
"""
        prefix = subprocess.run(
            ["lake", "env", "lean", "--print-prefix"], cwd=ROOT, capture_output=True, text=True
        ).stdout.strip()
        for skip, claim, accepted in (
            ("true", "Lean.mkConst ``False", False),
            ("false", "Lean.mkConst ``True", True),
        ):
            with tempfile.TemporaryDirectory() as folder:
                file = Path(folder) / "Planted.lean"
                file.write_text(source.format(skip=skip, type=claim), encoding="utf-8")
                compile_it = [Path(prefix) / "bin" / "lean", "-o", "Planted.olean", "Planted.lean"]
                subprocess.run(compile_it, cwd=folder, check=True)
                for checker in kernels.CHECKERS:
                    with self.subTest(checker=checker, claim=claim):
                        path = f"{folder}:{prefix}/lib/lean"
                        count, said = kernels.accepted(
                            Path(prefix) / "bin" / checker, "Planted", path
                        )
                        self.assertEqual(count > 0, accepted, said)


def built() -> set[Path]:
    """Every Lean file that a library of lakefile.toml reaches from its root."""
    found = set()
    for root, folder in lean_modules().items():
        ahead = [folder / f"{root}.lean"]
        while ahead:
            path = ahead.pop()
            if path.exists() and path not in found:
                found.add(path)
                names = re.findall(r"^(?:public )?import ([\w.]+)$", path.read_text("utf-8"), re.M)
                ahead += [folder / Path(*name.split(".")).with_suffix(".lean") for name in names]
    return found


class EveryProofIsInTheProject(unittest.TestCase):
    """A Lean file that no library of lakefile.toml reaches would be built and tested by nobody."""

    def test_every_file_is_built(self) -> None:
        files = {*(ROOT / "papers").glob("*/lean/**/*.lean"), *DRAFTS.glob("**/*.lean")}
        self.assertEqual({f for f in files if "node_modules" not in f.parts} - built(), set())
        # Lake would read it and leave lakefile.toml aside
        self.assertFalse((ROOT / "lakefile.lean").exists())

    def test_every_library_is_tested(self) -> None:
        checks = (ROOT / "checks" / "Checks.lean").read_text(encoding="utf-8")
        imported = set(re.findall(r"^import (\w+)$", checks, re.M)) - {"Lean"}
        self.assertEqual(set(lean_modules()) - {"Checks"}, imported)


if __name__ == "__main__":
    unittest.main()
