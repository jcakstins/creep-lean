# Balance for the stress exponent of dislocation creep

Draft, not a paper of the series.

Steels creep with a higher stress exponent than the simplest model of moving dislocations gives. Which properties of a
material can change the exponent in such a model, and how much does each contribute? The result is tried with simulated
dislocations.

The results stand in the [textbook](../textbook/README.md), in the sections
[`scaling-law.html`](../textbook/pages/scaling-law.html) and [`sum-rule.html`](../textbook/pages/sum-rule.html) of the chapter
[`stress-exponent.html`](../textbook/pages/stress-exponent.html), with their conditions, proofs and data, and with what is not known.

| File | Content |
|---|---|
| [`CreepExponent.lean`](CreepExponent.lean), [`CreepExponent/`](CreepExponent) | the proofs. The first file lists the others |
| [`record.md`](record.md) | the record of the work: statements in words, methods, evaluations, sources and corrections |
| [`results/`](results) | the computed tables that the textbook shows, with units. Each names the program and the command that write it |
| [`sum_rule.py`](sum_rule.py) | the simulations and their evaluation |
| [`dislocations.c`](dislocations.c) | the simulated dislocations, called by `sum_rule.py` |

## Commands

| Folder | Command | |
|---|---|---|
| `series/` | `lake build CreepExponent Textbook` | checks the proofs of the draft and of the textbook |
| `series/` | `python3 tools/book.py` | checks that the textbook shows the statements as Lean reads them |
| `drafts/` | `uv run creep-exponent/sum_rule.py --write` | writes the results. Without `--write` fewer runs are compared with `results/`, within their scatter |
