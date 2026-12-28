"""Typeset the paper.

    python paper.py    # writes ../part-7-bounding-creep-data.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures and tables draw from
results.json, pipe.json and tube.json, which study.py, pipe.py and tube.py write. To change a
number, change its source and rebuild.
"""

from pathlib import Path

from paperkit import typeset

from numbered import Numbered
from sections import (
    appendix_derivations,
    appendix_lean,
    experiments,
    front,
    introduction,
    layer,
    limits,
    loads,
    one_run,
    r5,
    setting,
    statement,
    two_runs,
    verification,
    weak_form,
)

# The theoretical results first, then the finite element models and the published tests, then the
# implications for assessment and the carburised layer.
BODY = (
    front,
    introduction,
    setting,
    two_runs,
    one_run,
    weak_form,
    loads,
    verification,
    experiments,
    r5,
    layer,
    limits,
    statement,
)
APPENDICES = (appendix_lean, appendix_derivations)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
