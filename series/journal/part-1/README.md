# Journal version of Part I (pilot)

A short article made from the technical paper in
[`papers/part-1-elastic-follow-up`](../../papers/part-1-elastic-follow-up). The technical paper stays
as it is and remains the full record. The article answers one question: which end of a creep scatter
band is conservative in a relaxation dwell? Target: *International Journal of Pressure Vessels and
Piping*. Second choice: *Materials at High Temperatures*.

| File | What it is |
|---|---|
| `outline.docx` | The file to start from. Notes for every paragraph, and the equations, formal statements, figures, tables and references in place |
| `supplement.pdf` | Supplementary material: the model, all 18 results with their conditions, the proofs and the numerical study |
| `artwork/` | The five figures as PDF for the journal and as PNG, and the curves of Figure 4 as a data file |
| `outline.md`, `build.py`, `supplement.py` | The sources of the files above |

## Who does what

The author writes the sentences of the article. Journals refuse text that an AI model wrote without a
real contribution of the author, so the outline has notes and no finished paragraphs. The AI model
made the outline, the figures, the tables and the supplementary material. It then checks the author's
text against the proofs and reviews it as a hard referee would.

Work in a copy of `outline.docx` named `manuscript.docx`. A new build replaces `outline.docx`.

## What keeps it right

- The equations and tables come from the technical paper, and nothing is typed again except two
  equations, which `build.py` names.
- The numbers come from its `results.json`. The build stops if one of them does not stand in the
  printed text of the technical paper as well.
- The formal statements are shorter than those of the technical paper, because the assumptions A1 to
  A4 are stated once. A reviewer that started from nothing, an AI model, compared them with the
  Lean statements and tried to break them with numbers. The statements held. Conditions that were
  missing in the notes and in the checklist were added.
- The table at the end of the outline says which conditions each claim needs. Check every sentence of
  the finished text against it.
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
PYTHONPATH=../paper uv run --locked --group paper --with python-docx==1.2.0 python ../../../journal/part-1/build.py
PYTHONPATH=../paper uv run --locked --group paper --with python-docx==1.2.0 python ../../../journal/part-1/supplement.py
```
