"""What the papers of the series have in common: where their facts come from, how their results
are numbered, how their text is written, and how they look.

A paper needs one call, `typeset`, and a few helpers for its sections:

    typeset             put the paper together and write its PDF
    Context             what a section is written from: the sources, the results, the numbering
    Numbered, Result    the paper's numbered results, tied to their Lean statements
    opening             the notice on AI use and the paragraph on method
    text, bullets, ...  helpers for writing the text
    KIT                 the look, for figures
    paperkit.drawing    what engineering drawings and graphs are made of

A version of the kit does not change once a finished paper uses it. A change that a new paper
needs goes into the next version.
"""

from . import opening
from .numbered import Numbered, Result
from .sources import Sources, Statement, load, number
from .typeset import KIT, SERIES, Context, save, typeset
from .wording import (
    bullets,
    closing,
    count,
    hours,
    percent_less,
    percent_more,
    proof,
    sig,
    steps,
    text,
)

__all__ = [
    "KIT",
    "SERIES",
    "Context",
    "Numbered",
    "Result",
    "Sources",
    "Statement",
    "bullets",
    "closing",
    "count",
    "hours",
    "load",
    "number",
    "opening",
    "percent_less",
    "percent_more",
    "proof",
    "save",
    "sig",
    "steps",
    "text",
    "typeset",
]
