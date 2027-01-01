# Origin of the high stress exponent in dislocation creep of steels

Draft, not a paper of the series.

Pressure parts of Grade 91 and Type 316H steel creep with a higher stress exponent than dislocations that interact
through their elastic fields only. Which property of the material causes the difference, and which tests can distinguish
between the explanations?

The results stand in the [textbook](../textbook/README.md), in the chapter
[`stress-exponent.html`](../textbook/pages/stress-exponent.html) and its sections, with
their conditions, proofs and data, and with what is not known.

| File | Content |
|---|---|
| [`StressExponent.lean`](StressExponent.lean), [`StressExponent/`](StressExponent) | the proofs. The first file lists the others |
| [`record.md`](record.md) | the record of the work: statements in words, methods, evaluations, sources and corrections |
| [`plan.md`](plan.md) | the criteria, with the time at which each was written |
| [`corrections.md`](corrections.md) | faults found in the reviews |
| [`data/`](data) | published creep data with their sources, and `two_speeds.csv`, which `two_speeds.py` writes |
| [`results/`](results) | the computed tables that the textbook shows, with units and all digits. Each names the program and the command that write it |
| [`compare.py`](compare.py) | minimum creep rates against the theorems |
| [`changes.py`](changes.py) | tests with rapid changes of stress and with previous exposure |
| [`two_speeds.py`](two_speeds.py), [`two_speeds.c`](two_speeds.c) | simulated dislocations with an obstacle strength |
| [`theory.html`](theory.html), [`theory.py`](theory.py) | a page with graphs, and the program that puts the numbers into it |

## Commands

| Folder | Command | |
|---|---|---|
| `series/` | `lake build StressExponent Textbook` | checks the proofs of the draft and of the textbook |
| `series/` | `python3 tools/book.py` | checks that the textbook shows the statements as Lean reads them |
| `drafts/` | `uv run stress-exponent/compare.py --write` | writes the results, and `changes.py` in the same way. Without `--write` a program compares its numbers with `results/` |
| `drafts/` | `uv run stress-exponent/two_speeds.py --write` | simulates and writes `data/two_speeds.csv` |
