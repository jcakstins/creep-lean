# Journal version of Part I (pilot)

A short article made from the technical paper in
[`papers/part-1-elastic-follow-up`](../../papers/part-1-elastic-follow-up). The technical paper stays
as it is and remains the full record. The article answers one question: which end of a creep scatter
band is conservative in a relaxation dwell? Target: *International Journal of Pressure Vessels and
Piping*. Second choice: *Materials at High Temperatures*.

| File | What it is |
|---|---|
| `draft.docx` | The complete draft of the article, with equations, formal statements, figures, tables and references. Comments in the margin mark what only the author can settle |
| `draft.pdf` | The same text for reading and printing, without the comments |
| `checklist.docx` | The conditions that each claim needs. Check every edited sentence against it |
| `supplement.pdf` | Supplementary material: the model, all 18 results with their conditions, the proofs and the numerical study |
| `artwork/` | The five figures as PDF for the journal and as PNG, and the curves of Figure 4 as a data file |
| `draft.md`, `checklist.md`, `build.py`, `looks.py`, `page.typ`, `supplement.py` | The sources of the files above |

## Who does what

The AI model wrote the draft from the technical paper, at the author's request. The author edits it,
settles the open points and answers for the text. The publisher accepts AI as a support under human
oversight, asks for a declaration, and does not accept sections made without a real intellectual
contribution of the author. The declaration in the draft becomes true only when the author has checked
and edited the text.

Edit a copy of `draft.docx` named `manuscript.docx`. A new build replaces `draft.docx`.

## What keeps it right

- The equations and tables come from the technical paper, and nothing is typed again except two
  equations, which `build.py` names.
- The computed numbers come from its `results.json`. The build stops if one of them does not stand in
  the printed text of the technical paper as well. A few are new, and `build.py` names them. Two
  counts differ on purpose. The bound was tested in 702 cases, and the technical paper says 729,
  because it counts 27 dwells of the base curve twice. The damage grew more than in proportion to the
  follow-up factor in 14 of 72 cases without a primary load, and the technical paper says 40 of 216,
  because it includes dwells with one.
- A second reviewer that started from nothing, an AI model, checked the text sentence by sentence
  against the proofs, the stored results and new calculations. Ten points were wrong or incomplete.
  Those that rest on data were computed again, and all ten were corrected.
- The formal statements are shorter than those of the technical paper, because the assumptions A1 to
  A4 are stated once. A reviewer that started from nothing, an AI model, compared them with the
  Lean statements and tried to break them with numbers. The statements held. Conditions that were
  missing in the notes and in the checklist were added.
- The five graphs can be read without colour. Lines differ in their dashes and markers in their shape
  or filling, and the build stops if two series of a graph differ in colour only.
- Figure 4 is new. It repeats the choice of creep law with primary creep, which the proofs leave out.
  The build stops if the greatest damage is not where the text says. It is a computation for one
  dwell and not a proof.

## Not known

- The journal's limits for words, abstract and figures. Its page does not open for a program.
- What R5 says about the creep law to use for stress relaxation.
- Whether the journal applies its rules on AI to supplementary material. The text of this one was
  written by an AI model, and it says so. Ask the editor.

## Build

It needs [pandoc](https://pandoc.org) 3.1.3 or later. From `series/papers/part-1-elastic-follow-up/numerics`:

```
PYTHONPATH=../paper uv run --locked --group paper --with python-docx==1.2.0 --with typst==0.15.2 python ../../../journal/part-1/build.py
PYTHONPATH=../paper uv run --locked --group paper --with python-docx==1.2.0 python ../../../journal/part-1/supplement.py
```
