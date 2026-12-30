"""The build stops at a faulty article. A good text passes, and each fault in it is found."""

import tomllib

import pytest
import tabard as tb
from articlekit import check_without_colour, pipe_table, word
from articlekit.build import JOURNAL, bibliography, fill
from articlekit.check import counts, problems, typed_numbers
from articlekit.tex import to_tex
from matplotlib.figure import Figure

GOOD = """# Abstract

The damage is bounded.

**Keywords:** creep

# 1. Introduction

The layer is shown in Fig. 1 and its data in Table 1. Section 2.1 states Theorem 1.

![**Fig. 1.** Layer.](artwork/fig-1.png)

: **Table 1.** Data.

# 2. Results

## 2.1 Bound

**Theorem 1 (Bound).** The damage is at most 0.24.

The proof is that of Theorem S3.10 (Section 7 of the supplementary material).

# Data availability

Available.
"""
STATED = ["Theorem S3.10"]


def test_a_text_without_a_fault_passes():
    assert list(problems(GOOD, GOOD, STATED)) == []


@pytest.mark.parametrize(
    ("old", "new", "says"),
    [
        pytest.param("**Fig. 1.**", "**Fig. 2.**", "captions of Fig.", id="figures out of order"),
        pytest.param("shown in Fig. 1", "shown", "Fig. 1 is not mentioned", id="unused figure"),
        pytest.param("Table 1. Sec", "Table 4. Sec", "Table 4 is mentioned", id="no such table"),
        pytest.param(
            "Section 2.1", "Section 2.4", "Section 2.4 is mentioned", id="no such section"
        ),
        pytest.param("# 2. Results", "# 3. Results", "sections count", id="section left out"),
        pytest.param("states Theorem 1", "states Theorem 2", "Theorem 2", id="no such theorem"),
        pytest.param("S3.10", "S3.11", "Theorem S3.11", id="not in the supplement"),
        pytest.param(
            "states Theorem", "states Eq. (3) and Theorem", "by hand", id="typed equation"
        ),
        pytest.param("at most 0.24", r"$\bar{d}$", "wrongly", id="bar that the PDF misprints"),
        pytest.param("at most 0.24", r"$\big(d\big)$", "wrongly", id="misprinted bracket"),
        pytest.param("The layer is", "The layer isn't", "contraction", id="contraction"),
    ],
)
def test_each_fault_is_found(old, new, says):
    assert GOOD.count(old) == 1
    faulty = GOOD.replace(old, new)
    assert any(says in found for found in problems(faulty, faulty, STATED))


def test_length_counts_the_text_and_not_the_abstract_or_the_remarks():
    remark = GOOD.replace("is bounded.", "is bounded.{>>Ask the editor.<<}")
    assert counts(remark) == counts(GOOD)
    assert counts(GOOD)["words in the abstract"] == 4
    assert counts(GOOD)["formal statements"] == 1


def test_a_typed_number_is_reported_unless_a_technical_paper_prints_it():
    draft = "The wall of 5.38 mm fails after 250 000 h at 0.31 of {{7.load}} MPa [@who1999, p. 12]."
    assert typed_numbers(draft, "a wall of 5.38 mm for 250\u00a0000 h") == ["0.31"]


def test_a_name_that_nothing_gives_stops_the_build():
    assert fill("{{1.excess}} %", {"1.excess": "12"}) == "12 %"
    with pytest.raises(SystemExit, match=r"1\.exces\b"):
        fill("{{1.exces}} %", {"1.excess": "12"})


def test_two_lines_that_differ_in_colour_only_stop_the_build():
    ax = Figure().add_subplot()
    ax.plot([0, 1], [0, 1], color="red", linestyle="--")
    ax.plot([0, 1], [1, 2], color="blue", linestyle="-")
    check_without_colour(ax.figure)
    ax.plot([0, 1], [2, 3], color="green", linestyle="-")
    with pytest.raises(SystemExit, match="colour only"):
        check_without_colour(ax.figure)
    ax.set(xticks=[], yticks=[])  # now a sketch, whose lines are edges and not series
    check_without_colour(ax.figure)


def test_formulas_become_tex_in_their_order():
    assert to_tex(["dot(epsilon) <= A", "sigma^n"]) == {
        "dot(epsilon) <= A": r"\dot{\varepsilon} \leq A",
        "sigma^n": r"\sigma^{n}",
    }


def test_a_table_keeps_formulas_and_refuses_an_unknown_reference():
    table = tb.table([["$sigma$", "1.5"]], columns=["Symbol", "Value"], markdown=True)
    assert pipe_table(table.columns, table.rows, (1, 2)).splitlines() == [
        "| Symbol | Value |",
        "|:-|:--|",
        r"| $\sigma$ | 1.5 |",
    ]
    refers = tb.table([["@eq:law", "1.5"]], columns=["Law", "Value"], markdown=True)
    with pytest.raises(SystemExit, match="@eq:law"):
        pipe_table(refers.columns, refers.rows, (1, 1))
    assert "| Norton | 1.5 |" in pipe_table(
        refers.columns, refers.rows, (1, 1), {"@eq:law": "Norton"}
    )


def test_the_bibliography_has_the_technical_papers_and_each_source_once(tmp_path):
    (tmp_path / "refs.bib").write_text("@book{own1999,\n  title = {Own},\n}\n", encoding="utf-8")
    bibliography(tmp_path, (2, 9), tmp_path / "all.bib")
    listed = (tmp_path / "all.bib").read_text(encoding="utf-8")
    assert listed.count("{own1999,") == 1
    assert listed.count("{cakstins2026b,") == 1
    assert listed.count("{cakstins2026i,") == 1
    assert listed.count("{cakstins2020,") == 1
    companion = "@unpublished{companion-a-dwell,"
    assert listed.count(companion) == 1
    title = tomllib.loads((JOURNAL / "a-dwell" / "article.toml").read_text(encoding="utf-8"))
    assert title["title"] in listed[listed.index(companion) :].split("@", 2)[1]


def test_the_word_file_cites_from_the_whole_list_and_not_from_that_of_the_article(tmp_path):
    whole, article = tmp_path / "whole", tmp_path / "article"
    whole.mkdir()
    article.mkdir()
    source = "@book{{{key},\n  title = {{{key}}},\n  author = {{A, B}},\n  year = {{1999}}\n}}\n"
    (whole / "refs.bib").write_text(source.format(key="listed"), encoding="utf-8")
    (article / "refs.bib").write_text(source.format(key="own"), encoding="utf-8")
    assert not word.write("A claim [@listed].", whole / "refs.bib", article / "draft.docx")
