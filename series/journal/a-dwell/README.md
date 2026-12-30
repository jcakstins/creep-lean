# Notes on this article

Which end of a creep scatter band is conservative in a relaxation dwell? How it is built and what the
files are: [`../README.md`](../README.md). Second choice of journal: *Materials at High Temperatures*.

- Two equations are written with the strain rate in place of the general creep law. `part_1.py` names
  them.
- Three numbers and Figure 4 are new. The figure repeats the choice of creep law with primary creep,
  which the proofs leave out. The build stops if the greatest damage is not where the text says. It is
  a computation for one dwell and not a proof.
- A second reviewer that started from nothing, an AI model, checked the text sentence by sentence
  against the proofs, the stored results and new calculations. Ten points were wrong or incomplete.
  Those that rest on data were computed again, and all ten were corrected.
- Another one compared the formal statements with the Lean statements and tried to break them with
  numbers. They held. Conditions that were missing in the checklist were added.
