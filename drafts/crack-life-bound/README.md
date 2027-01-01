# Least time for the growth of cracks in a creeping body

Draft, not a paper of the series.

A component creeps under a constant load while one or several cracks grow in it. Is there a time before which the
cracks cannot reach a given size, if only the creep power of the component before and after the growth is known? The
draft also treats the time after loading in which the stresses still redistribute, and input files of CalculiX.

The results stand in the [textbook](../textbook/README.md), in the chapter
[`crack-life.html`](../textbook/pages/crack-life.html) and its sections, with
their conditions, proofs and data, and with what is not known.

| File | Content |
|---|---|
| [`CrackLife.lean`](CrackLife.lean), [`CrackLife/`](CrackLife) | the proofs. The first file lists the others |
| [`record.md`](record.md) | the record of the work: statements in words, methods, evaluations, sources and corrections |
| [`corrections.md`](corrections.md) | faults found after the list in the record |
| [`results/`](results) | the computed tables that the textbook shows, with units and all digits. Each names the program and the command that write it |
| [`crack_life.py`](crack_life.py) | growing cracks in a plate by finite elements, against the least time |
| [`early_creep.py`](early_creep.py) | crack growth before the creep is steady |
| [`creep_power.py`](creep_power.py) | the creep power of a body from both sides |
| [`calculix_life.py`](calculix_life.py) | the least time from input files of CalculiX, for use on other components |
| [`example.py`](example.py) | writes such files for a pipe with a ring crack |
| [`tool_tables.py`](tool_tables.py) | `calculix_life.py` applied to a plate and to this pipe |
| [`test_calculix_life.py`](test_calculix_life.py) | tests of `creep_power.py` and `calculix_life.py` |
| [`theory.html`](theory.html), [`theory.py`](theory.py) | a page with graphs, and the program that puts the numbers into it |

## Commands

| Folder | Command | |
|---|---|---|
| `series/` | `lake build CrackLife Textbook` | checks the proofs of the draft and of the textbook |
| `series/` | `python3 tools/book.py` | checks that the textbook shows the statements as Lean reads them |
| `drafts/` | `uv run crack-life-bound/crack_life.py --write` | writes the results. The other programs run in the same way. Without `--write` a program compares its numbers with `results/` |
| `drafts/` | `uv run pytest crack-life-bound` | runs the tests |
