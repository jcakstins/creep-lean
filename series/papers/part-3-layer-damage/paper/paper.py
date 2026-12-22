"""Typeset the paper on creep damage through a carburised layer.

    python paper.py    # writes ../part-3-layer-damage.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures.py and tables.py draw
from results.json, which study.py writes. To change a number, change its source and rebuild.
"""

from pathlib import Path

from paperkit import opening, typeset

from numbered import Numbered
from sections import (
    appendix_derivations,
    appendix_lean,
    appendix_tests,
    cracking,
    front,
    introduction,
    limits,
    service,
    setting,
    statement,
    uniform,
)

# In reading order: the two claims and what is known, the model, the two claims in turn, what
# the published crack depths support, and the limits. The statement on AI use closes the
# body, just before the references. Appendix A holds the published test data that the body
# refers to; Appendix B the Lean statements.
BODY = (
    front,
    opening,
    introduction,
    setting,
    service,
    uniform,
    cracking,
    limits,
    statement,
)
APPENDICES = (appendix_tests, appendix_lean, appendix_derivations)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
