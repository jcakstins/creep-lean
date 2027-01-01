# Stress exponent at the tip of a crack in a steel whose microstructure changes

Draft, not a paper of the series.

At the tip of a growing crack the stress on a material point rises while its microstructure changes. Which stress
exponent describes its creep rate there: that of minimum creep rates, or that at constant microstructure?

The results stand in the [textbook](../textbook/README.md), in the chapter
[`crack-tip-exponent.html`](../textbook/pages/crack-tip-exponent.html) and its sections, with
their conditions, proofs and data, and with what is not known.

| File | Content |
|---|---|
| [`CrackTipExponent.lean`](CrackTipExponent.lean), [`CrackTipExponent/`](CrackTipExponent) | the proofs. The first file lists the others |
| [`plan.md`](plan.md) | the plan and the criteria, written before any calculation on a crack |
| [`corrections.md`](corrections.md) | faults found in the reviews |

## Commands

| Folder | Command | |
|---|---|---|
| `series/` | `lake build CrackTipExponent Textbook` | checks the proofs of the draft and of the textbook |
| `series/` | `python3 tools/book.py` | checks that the textbook shows the statements as Lean reads them |
