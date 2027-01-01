# Stress relaxation and the change of microstructure during creep

Draft, not a paper of the series.

The microstructure of martensitic steels with 9 to 12 % Cr changes during creep and during stress relaxation. What do
relaxation tests show about the stress exponent at constant microstructure? Can it be separated from the effect of the
stress on the microstructure?

The results stand in the [textbook](../textbook/README.md), in the chapter
[`strength-evolution.html`](../textbook/pages/strength-evolution.html) and its sections, with
their conditions, proofs and data, and with what is not known.

| File | Content |
|---|---|
| [`StrengthEvolution.lean`](StrengthEvolution.lean), [`StrengthEvolution/`](StrengthEvolution) | the proofs. The first file lists the others |
| [`record.md`](record.md) | the record of the work: statements in words, methods, evaluations, sources and corrections |
| [`plan.md`](plan.md) | the criteria, and the order in which criteria and data were written and read |
| [`corrections.md`](corrections.md) | faults found in the reviews |
| [`data/`](data) | values read from the figures and tables of published work, with their sources |
| [`results/`](results) | the computed tables that the textbook shows, with units and all digits. Each names the program and the command that write it |
| [`evaluate.py`](evaluate.py) | evaluation of the relaxation and creep tests |
| [`timescales.py`](timescales.py) | evaluation of minimum creep rate and time to rupture, for [`rupture-time-scale`](../rupture-time-scale/README.md) |
| [`theory.html`](theory.html) | a page with graphs and the text before the corrections, not to be relied on |

## Commands

| Folder | Command | |
|---|---|---|
| `series/` | `lake build StrengthEvolution Textbook` | checks the proofs of the draft and of the textbook |
| `series/` | `python3 tools/book.py` | checks that the textbook shows the statements as Lean reads them |
| `drafts/` | `uv run strength-evolution/evaluate.py --write` | writes the results. Without `--write` a program compares its numbers with `results/` |
