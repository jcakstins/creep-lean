"""What the journal articles have in common: how each is made from the technical papers.

An article is a folder beside `src/` with

    article.toml    its title, its journal and what its supplement holds
    draft.md        its words
    checklist.md    the conditions that its claims must keep, for the author
    part_N.py       the numbers, tables and figures that it takes from technical paper N

`uv run --locked article FOLDER` writes the article as Word file and PDF, the checklist as Word
file, the figures and the supplement. The words stand in draft.md. An equation, a number that was
computed, a table and a figure come from the technical paper and are never typed again.

    pipe_table               a table of a technical paper, or a selection of its rows
    check_without_colour     stop if two series of a graph differ in colour only
"""

from .figures import check_without_colour
from .tex import pipe_table

__all__ = ["check_without_colour", "pipe_table"]
