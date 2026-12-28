# Rules for every agent that works here

A series of papers on creep. Every result is proved in Lean, derived again by algebra, and tried
with numbers. The standard is [`series/docs/verification.md`](series/docs/verification.md). Read it
before you change a statement, a proof, a formula or a claim. The reasons and the sources are in
[`series/docs/research.md`](series/docs/research.md). How the folders are organised is in
[`series/README.md`](series/README.md).

1. **A proof that compiles is not a result.** What was wrong in these papers was proved correctly and
   said wrongly. Compare what the text says with what Lean says, condition by condition.
2. **Statement first.** Write it in words, try to break it with numbers, then prove it. If the proof
   needs another condition, the text needs it too.
3. **Never make a claim larger than its proof.** A result is repeated outside its theorem in one
   sentence only, its claim in `claims.toml`, with every condition that Lean has. The abstract, the
   contributions, the conclusions, the advice and the README take it from there. Everywhere else,
   "always", "every", "conservative" and a title need a proof with the conditions beside them. Some
   cases that were computed support "in the cases computed".
4. **No empty theorems.** A numbered statement whose conditions could contradict each other unseen,
   because they speak of all values of something or name a definition of the series, is applied in
   `Example.lean` to a case with numbers. The others only have ranges of numbers as conditions, and
   the referee's test draws its cases from those.
5. **Everything has a source.** An equation, a formula in the code or a claim in a sentence is linked
   in `links.toml` to a proof, a derivation, data or a named assumption.
6. **Numbers come from a program** and stand in a sentence that names their case. Nothing is typed in.
7. **The author is not the referee.** A new or changed result is reviewed by an agent that starts from
   nothing (`/referee`), and sealed in `reviews.toml`. The whole paper is then read by readers who are
   scored on faults planted for them (`/reading`). `finished` is what the checks allow, not an opinion.
   The advice to assessors is approved by the author of the papers, never by an agent.
8. **No way around a check.** No `sorry`, no added axiom, no `native_decide`, no `--no-verify`, no
   weaker test. If a check is wrong, say why, and change it in a commit of its own once the person has
   agreed.
9. **Say what is not known.** Name what was not checked, not derived or only assumed.
10. **What was wrong is recorded** in the paper's `faults.toml` and in
    [`series/docs/corrections.md`](series/docs/corrections.md), looked for in all other papers, and
    planted in `series/tools/tests` if a program could find it.

A finished paper that you change becomes `in progress` in its `paper.toml` until its reviews are
sealed again.

## Commands, from `series/`

| | |
|---|---|
| `python3 tools/gate.py` | The quick gate, in seconds. git runs it at every commit |
| `python3 tools/gate.py --full` | Everything that CI runs, before a merge |
| `lake build Part3`, then `python3 tools/statements.py 3 --write` | Check the proofs of one part, and write down what they say |
| `python3 tools/links.py 3 --write` | Check the links of one part |
| `python3 tools/papers.py text 3` | Write the paper as plain text, `printed.md`, in seconds and without typesetting |
| `python3 tools/claims.py 3 --write` | Check the claims of one part, and put them into the README |
| `python3 tools/reviews.py 3` | What is not reviewed as it stands |
| `python3 tools/readings.py 3` | What keeps the paper from being finished |
| `python3 tools/papers.py verify 3` | Derivations, tests, checks and study of one part |
| `git config core.hooksPath series/tools/hooks` | Once per clone. The Claude Code hooks do it for you where they run. Some cloud sessions do not run them |

## Writing

Use `/write-paper` before you write or change the text of a paper. A paper is written in the register
of an engineering journal: formal, impersonal and dry. The standard is
[`series/docs/style.md`](series/docs/style.md). In short: a paper stands alone and never mentions a
series or its parts; headings are noun phrases and never questions; the abstract opens with the
component, the material and the service environment; established terms (bulk, pre-carburised,
conservative) replace everyday ones.
`python3 tools/wording.py` finds what a program can see of this.

The pages of the repository are in plain technical English: short sentences, a concrete case before
a general one. Drawings are those of a textbook, and a graph names its geometry or is normalised.
Published text names no confidential data.
