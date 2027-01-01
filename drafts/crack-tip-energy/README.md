# Energy at the tip of a crack that grows in a creeping solid

Draft, not a paper of the series.

A crack grows at a constant speed in a solid with elastic strain and power-law creep. How much energy reaches the tip,
and on which properties of the material and of the field does this depend? The draft treats anti-plane shear and loading
in the plane.

The results stand in the [textbook](../textbook/README.md), in the chapter
[`crack-tip-energy.html`](../textbook/pages/crack-tip-energy.html) and its sections, with
their conditions, proofs and data, and with what is not known.

| File | Content |
|---|---|
| [`CrackTipEnergy.lean`](CrackTipEnergy.lean), [`CrackTipEnergy/`](CrackTipEnergy) | the proofs. The first file lists the others |
| [`record.md`](record.md) | the record of the work: statements in words, methods, evaluations, sources and corrections |
| [`results/`](results) | the computed tables that the textbook shows, with units and all digits. Each names the program and the command that write it |
| [`tip_numbers.py`](tip_numbers.py) | fields near the tip and a crack in anti-plane shear, by finite elements |
| [`opening_mode.py`](opening_mode.py) | a crack in the opening mode, by finite elements |

## Commands

| Folder | Command | |
|---|---|---|
| `series/` | `lake build CrackTipEnergy Textbook` | checks the proofs of the draft and of the textbook |
| `series/` | `python3 tools/book.py` | checks that the textbook shows the statements as Lean reads them |
| `drafts/` | `uv run crack-tip-energy/tip_numbers.py --write` | writes the results, and `opening_mode.py` in the same way. Without `--write` a program compares its numbers with `results/` |
