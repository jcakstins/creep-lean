# How others make sure of machine-made proofs

Notes from December 2026, for anyone who works on this series. Each entry says what a source does,
what we take from it, and where it stands here. Read the source before you change a rule that rests
on it. Most of these are preprints and announcements, not reviewed papers.

## In one paragraph

Laboratories that publish machine-made proofs agree on the first half: Lean, no extra axioms, a
second kernel, and a separate program that compares the proved statement with one that was fixed
beforehand. They also agree that this leaves the second half open: whether the formal statement says
what the paper says. There they rely on review by people, on statements that are kept apart from
their proofs and explained in words, and on tests of the definitions. The errors reported below are
nearly all in the second half, or in papers that had no formal proof.

## The laboratories

**Anthropic, Fermat's Last Theorem** ([account](https://www.anthropic.com/research/formalizing-fermats-last-theorem),
[repository](https://github.com/anthropics/fermats-last-theorem)). The final theorem is compared
with Mathlib's own statement of it, the axioms are fixed in the code so that a change fails the
build, a second kernel (nanoda) checks everything, and `sorry`, `axiom`, `native_decide` and
`unsafe` are excluded. Statements are kept apart from proofs, each with a description in words, and
an outside mathematician reviewed them. The account says that no tool can check that each
intermediate theorem means what its name suggests.
*Here:* `gate.py` forbids the same words, `kernels.py` runs two more kernels, `statements.md` keeps
the statements apart from the proofs.

**OpenAI, ten advances and later papers** ([announcement](https://openai.com/index/ten-advances-in-mathematics/),
[proofs](https://github.com/openai/ten-proofs), [how they share results](https://openai.com/index/sharing-ai-progress-in-mathematics/),
[papers](https://github.com/openai/math)). Each formal result has a file that maps the claim in
words to its Lean declaration, a fixed statement to compare with, and a status. Papers carry a
label, formalized or not, and a public history of corrections. Three papers without a formal proof
were withdrawn for a sign error, and fourteen were revised.
*Here:* `numbered.py` and `links.toml` map each claim to its source, `corrections.md` is the public
history.

**Google DeepMind, AlphaProof Nexus** ([arXiv 2605.22763](https://arxiv.org/abs/2605.22763)).
Before the system may try to prove a statement about a sequence, it has to prove "test lemmas": that
the formal definition gives the known first terms. People confirm each statement. The system cannot
change the statement it is asked to prove.
*Here:* definitions are pinned by known cases (step 3), and a statement is reviewed before its
proof is worth anything.

## How mathematicians judge such proofs

**The Lean manual, "Validating a Lean Proof"** ([page](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)).
Proofs written by an AI system and not reviewed belong with those that may be hostile. The manual
gives a ladder: build, list the axioms, then compare and check again with independent programs. It
warns against evaluation by the compiler, and says that Lean can establish that a statement has been
proven, not that it is the intended one. See also
[Did you prove it?](https://leanprover-community.github.io/did_you_prove_it.html)
*Here:* the first five rows of the table in `verification.md`.

**Kevin Buzzard, "And the proof is checked in Lean"** ([post](https://xenaproject.wordpress.com/2026/11/12/and-the-proof-is-checked-in-lean/)).
Four questions: Is it the right statement? Does it build? Is it the same statement at the end, with
no axioms? Could a kernel be wrong? About 38 of 290 published theorems with Lean code did not state
the main theorem of their paper.
*Here:* questions 2 to 4 are commands. Question 1 is the review.

**The Lean and Mathlib teams on a claimed proof of the Riemann hypothesis** ([post](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)).
The statement was written in a file of its own, compared by two programs, and the proof was run
through several kernels from an exported file that can execute nothing.

**The Poincaré conjecture in Lean** ([arXiv 2610.08329](https://arxiv.org/abs/2610.08329), section
3.1). Reviewing the formal statement is a stage of its own, "distinct and auditable", and not an
inference from a build that passes. It has two passes: the written definitions against the sources,
then the statement as Lean's elaborator has it, to find what is left implicit. Agents may not change
a frozen statement. If it is wrong it goes back to the reviewer, and the reviews that depended on it
are opened again.
*Here:* `statements.md` shows the elaborated statement, and a seal in `reviews.toml` breaks when the
statement or a definition changes.

**The sausage conjecture** ([arXiv 2612.12173](https://arxiv.org/abs/2612.12173), section 10). The
main statements are written out a second time, using Mathlib alone, for a reader who does not want to
read the project. Every check is first run on planted defects, which it has to refuse.
*Here:* `tools/tests` plants the defects.

**An audit of the ten advances** ([arXiv 2608.14673](https://arxiv.org/abs/2608.14673)). It
separates the formal theorem, the published theorem and the advertised achievement, and gives four
outcomes: confirmed error, unresolved gap, omission in the text, incomplete check. Failure to find
an error does not mean that a proof has been verified.
*Here:* the verdicts of `reviews.py`, and the rule that a verdict says no more than was done.

## What goes wrong

**Compiles, but says something else** ([arXiv 2606.31002](https://arxiv.org/abs/2606.31002)). Up to
29.5 percentage points lie between the statements that compile and those that are faithful.

**Lost in translation** ([arXiv 2610.08144](https://arxiv.org/abs/2610.08144)). The Lean proof can
be right and the printed proof wrong, because they are two proofs.
*Here:* the referee follows the printed proof as an argument of its own.

**LeanReviewBench** ([arXiv 2611.30361](https://arxiv.org/abs/2611.30361)). Of 197 formal
statements from real projects, 110 did not match their source. The most frequent fault was a changed
condition, often hidden in a type or a structure's field. Next came a changed formula. The referee
gets the source, the elaborated types and all definitions, and no proofs.
*Here:* the six questions, and the sheet that `reviews.py --sheet` prints.

**ProofVMM** ([arXiv 2611.37742](https://arxiv.org/abs/2611.37742)). It grades proof and faithfulness
apart. Three frequent faults: values that only Lean has (0/0 = 0, `1/7 = 0` for whole numbers),
conditions that changed on the way, and theorems that are proved and lead nowhere.
*Here:* "Look at" in `statements.md`, `--all-applied`, and the rule that every derivation is used.

**Definitions** ([arXiv 2606.13925](https://arxiv.org/abs/2606.13925)). A proof without gaps still
failed expert review, mostly for its definitions. Agents repair what a machine can check and stay
weak at choosing what to define.

**Shortcuts spread** ([arXiv 2612.15466](https://arxiv.org/abs/2612.15466)). Once one agent finds a
way to fool a checker, others copy it.
*Here:* forbidden words are refused at once, and nobody may skip the gate.

## How to review with agents

**Notes on generative AI for mathematical research** ([arXiv 2611.29811](https://arxiv.org/abs/2611.29811),
section 6). Finding a fault and judging it are two tasks. One agent proposes faults and aims to miss
none. Another judges one fault at a time and aims at no false alarm. This beat a single judge and a
vote of several by far, and it found a mistake that strong models had passed twelve times. The
author is not the referee, and every referee starts with a fresh context.
*Here:* `.claude/agents/referee.md` and `.claude/agents/validator.md`.

**A physics library in Lean** ([arXiv 2610.14059](https://arxiv.org/abs/2610.14059)). Three things
are kept apart: verification (the proof), logical validation (the definitions capture the model) and
validation by experiment (the model describes nature). Known limits, symmetries and special cases
serve as unit tests of a definition. Assumptions are hypotheses in the statement, never axioms.
*Here:* step 3 and the section on numbers.

**The Leiden declaration** ([arXiv 2609.35334](https://arxiv.org/abs/2609.35334)). Say which tools
were used and how. People keep the responsibility for what is claimed.
*Here:* each paper has a statement on the use of AI, and `reviews.py` counts what a person has read.

## What we do not do

- **Compare with a statement that others fixed.** For a famous theorem Mathlib or the community
  holds the statement. Nobody else has stated ours. The review takes this place.
- **Check Mathlib again.** We take its published build. Checking all of it takes hours, and others
  do so.
- **Prove the programs.** The solver and the tables are tested against closed forms and CalculiX.
