# Dependence of the creep exponent on composition, heat treatment and strength

Draft, not a paper of the series.

Heats of one steel differ in composition and heat treatment, and they creep with different stress exponents. Do the heats
differ by one factor on strength, by one factor on time, or by more? Which part of the differences can be predicted from
composition and heat treatment? Creep and creep-rupture tests of 2.25Cr, 9Cr and 12Cr steels and of Type 304 stainless
steel are evaluated.

The results stand in the [textbook](../textbook/README.md), in the chapter
[`heats.html`](../textbook/pages/heats.html) and its sections, with their conditions, proofs and data, and with what is
not known.

| File | Content |
|---|---|
| [`HeatFactors.lean`](HeatFactors.lean) | theorems on two heats |
| [`StatisticalInference.lean`](StatisticalInference.lean) | theorems on the tests and the predictions |
| [`record.md`](record.md) | the record of the work: definitions, statements in words, methods, all tables, limitations and sources |
| [`assumptions.md`](assumptions.md) | assumptions, theorem and restriction for each conclusion |
| [`plan.md`](plan.md) | the criteria before the evaluation, and the later changes |
| [`corrections.md`](corrections.md) | faults found in the reviews |
| [`groups.py`](groups.py) | selection of the tests, the parameters and the grades from [`creep-data`](../creep-data/README.md) |
| [`model.py`](model.py), [`heatstats.py`](heatstats.py) | regression, and the tests and predictions |
| [`evaluate.py`](evaluate.py) | evaluates all groups and variants, and writes `results.json` |
| [`report.py`](report.py), [`draw.js`](draw.js) | write the numbers and the drawings into `record.md`, `assumptions.md` and `theory.html` |
| [`theory.html`](theory.html) | a page with graphs |

## Commands

| Folder | Command | |
|---|---|---|
| `series/` | `lake build ExponentStatistics Textbook` | checks the proofs of the draft and of the textbook |
| `series/` | `python3 tools/book.py` | checks that the textbook shows the statements as Lean reads them |
| `drafts/` | `uv run creep-data/fetch_map.py` | fetches the lives, which are not part of the repository |
| `drafts/` | `uv run exponent-statistics/evaluate.py` | evaluates the data, in some hours. Parts and groups can be chosen |
| `drafts/` | `uv run exponent-statistics/report.py`, then `node exponent-statistics/draw.js` | write the numbers and the drawings |
| `drafts/` | `uv run textbook/data/heats-extract.py` | writes the data of the textbook |
