# Journal articles

Seven short articles made from the nine technical papers in [`papers/`](../papers). Each has one
supplementary document with the material behind it. The technical papers stay as they are and remain
the full record.

| Folder | Question of the article | Made from | Intended journal |
|---|---|---|---|
| `a-dwell` | Which creep law of a scatter band is conservative in a relaxation dwell? | I | *International Journal of Pressure Vessels and Piping* |
| `b-existing-layer` | When does a simplified assessment underestimate the damage of a carburised layer that is present before loading? | II, III, IV, V, layer section of VII | the same |
| `c-growing-layer` | How much less damage does a layer take if it forms in service? | VIII, one section of III | the same |
| `d-band-theory` | Can one solution bound the damage for every material in a scatter band? | theory of VII, energy bounds of VIII | *European Journal of Mechanics - A/Solids* |
| `e-band-application` | How close are these bounds for components and tests? | application of VII | *International Journal of Pressure Vessels and Piping* |
| `f-crack-growth` | How does a creep crack grow through a layer under varying load? | VI | *Engineering Fracture Mechanics* |
| `g-cast-scatter` | How much does creep damage scatter between casts? | IX | *Probabilistic Engineering Mechanics* |

## The files of an article

| File | What it is |
|---|---|
| `draft.docx` | The complete draft. Comments in the margin mark what only the author can settle |
| `draft.pdf` | The same text for reading and printing, without the comments |
| `checklist.docx` | The conditions that each claim needs. Check every edited sentence against it |
| `supplement.pdf` | Supplementary material: results with all their conditions, proofs, studies and data |
| `artwork/` | The figures as PDF for the journal and as PNG |
| `article.toml`, `draft.md`, `checklist.md`, `part_N.py` | The sources of the files above |

An AI model wrote the drafts from the technical papers, at the author's request. The author edits
them, settles the open points and answers for the text. The declaration on AI in a draft becomes true
only when the author has checked and edited it. Edit a copy of `draft.docx` named `manuscript.docx`,
because a new build replaces `draft.docx`.

## Build

It needs [pandoc](https://pandoc.org) 3.1.3 or later and [uv](https://docs.astral.sh/uv/):

```
cd series/journal
uv run --locked article a-dwell          # under a minute
uv run --locked article a-dwell --final  # also counts the checks behind the supplement: before a submission
```

The build stops at a name that nothing gives, a number taken from a technical paper and not used, a
reference to something that does not exist, an equation, figure or table out of order, a break of the
[rules of style](../docs/style.md), and two series of a graph that differ in colour only. It prints
the length of the article, the equations that were written again and the typed numbers that stand in
no technical paper.

## Names in a draft

Nothing that the technical paper computes is typed. `N` is the number of the technical paper.

| In `draft.md` | Stands for |
|---|---|
| `{{N.name}}` | a number that `numbers()` in `part_N.py` returns |
| `{{N.eq:label}}` alone on a line | the displayed equation with this label, numbered in the order of the draft |
| `{{N.ref:label}}` | the number of that equation in the article: `Eq. ({{1.ref:damage}})` |
| `{{N.table:name}}` | the rows of a table that `tables()` returns, above its caption `: **Table 1.** ...` |
| `{{N.result:key}}` | the name of a result in the supplement, such as Theorem S3 |
| `{{N.sec:label}}`, `{{N.app:label}}`, `{{N.fig:label}}`, `{{N.tbl:label}}` | the number of a section, a former appendix, a figure or a table in the supplement |
| `{>>remark<<}` | a comment to the author in the margin of the Word file. The PDF leaves it out |

`part_N.py` can have four things. `numbers(paper)` returns strings by name. `tables(paper)` returns
tables made with `articlekit.pipe_table`. `figures(paper)` returns charts by name, `fig-1` and so on,
or a pair of a chart and its rows for a data file. `EQUATIONS` holds the TeX of equations that the
article writes differently from the technical paper, by label. `paper` has the stored `results` and
the `facts` of the technical paper, and its modules `figures`, `tables`, `facts` and `schematic` can be
imported. A number that the technical paper does not print is named in `NEW` with the reason.

A source that no technical paper cites goes into a `refs.bib` in the folder of the article. Another
article of this folder is cited as `[@companion-a-dwell]`, with the name of its folder. Its title is
read from its `article.toml`.

In `article.toml`, `sections` lists the modules of the technical paper that go into the supplement, and
`without` the headings, figures and tables of them that are left out.

A step from a numbered result to a formula of an article that no technical paper has is proved in
[`lean/Journal`](lean/Journal) and tried apart from the proof in `tests/test_lean_steps.py`. It uses
the theorems of the technical papers and changes nothing in them.

## Rules for the text

1. One question. Three to five results in plain form, five or six figures, about 9000 words. The rest
   is in the supplement.
2. The assumptions are stated once and have names. A statement is short because it names them.
3. A sentence that repeats a result keeps every condition without which it is false.
4. A new result is "not found in the sources consulted". An observation from computed cases is not
   called proved, and a proof for a model is not called a proof for a component.
5. Every line of a graph differs from the others also without colour.
6. The article and its supplement stand alone. They cite other work, these articles too, as sources.

## Not known

- The journals' limits for words, abstract and figures. Their pages do not open for a program.
- What R5 says in detail. The procedure was not available, and the articles use public descriptions.
- Whether the journals apply their rules on AI to supplementary material. The text of these was
  written by an AI model, and each says so. Ask the editor.
