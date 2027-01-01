# Time scales of creep and of rupture

Draft, not a paper of the series.

Constitutive equations for creep with damage or softening often contain one thermally activated factor, which multiplies
the creep rate and every rate of change of the microstructure. Do the minimum creep rate and the time to rupture of
steels agree with one such factor?

The results stand in the [textbook](../textbook/README.md), in the chapter
[`rupture-time-scale.html`](../textbook/pages/rupture-time-scale.html) and its sections, with
their conditions, proofs and data, and with what is not known.

| File | Content |
|---|---|
| [`RuptureTimeScale.lean`](RuptureTimeScale.lean), [`RuptureTimeScale/`](RuptureTimeScale) | the proofs. The first file lists the others |
| [`statements.md`](statements.md) | the statements in words, and the changes against the plan |
| [`plan.md`](plan.md) | the plan and the criteria for the data, written before the proofs and the search |
| [`corrections.md`](corrections.md) | faults found in the reviews |
| [`timescales.py`](../strength-evolution/timescales.py) | the evaluation of the tests, in the draft `strength-evolution` |

## Commands

| Folder | Command | |
|---|---|---|
| `series/` | `lake build RuptureTimeScale Textbook` | checks the proofs of the draft and of the textbook |
| `series/` | `python3 tools/book.py` | checks that the textbook shows the statements as Lean reads them |
| `drafts/` | `uv run strength-evolution/timescales.py` | prints the evaluation of the tests |
