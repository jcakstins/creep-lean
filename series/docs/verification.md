# How a result is checked

This page is the standard of the series. It holds for every paper, every change and every agent,
and for people. [`research.md`](research.md) says where each rule comes from.
[`corrections.md`](corrections.md) lists what was wrong in published papers, and which rule now
finds it.

## Two questions

1. **Is the proof valid?** A machine answers this, and answers it well.
2. **Does the proved statement say what the paper says?** No machine answers this. Lean accepts a
   true theorem about the wrong thing, and a theorem whose conditions nothing can fulfil.

Almost everything that was wrong in these papers was of the second kind. The proof was valid, and
the sentence in the paper claimed something else. So a green build is where the work on a statement
starts.

The results and their presentation are kept apart. Lean, the algebra and the tests hold the results.
`claims.toml` holds the sentences that repeat them, each with its conditions. The rest of the text
may be reworded without touching either.

## What each check is for

| Check | What it finds | What it cannot find |
|---|---|---|
| `lake build` | An invalid proof | A valid proof of the wrong statement |
| `statements.py --all-proved` | A missing proof (`sorry`), an added axiom, trust in the compiler | The same |
| `kernels.py` | A fault in Lean's kernel, or a tampered file: two other programs check every proof again | A fault that all three share. Mathlib's own proofs are taken as published |
| `statements.py --all-applied` | An empty theorem: a statement whose conditions speak of all values of something, or name a definition of the series, has to be used on a written-out case. The others only have ranges of numbers as conditions | A case that is possible and that nobody meets in practice |
| `statements.md` | A hidden condition or definition: it shows every statement as Lean reads it | Nothing by itself. It is what a referee reads |
| `reviews.py` | A statement that was not reviewed, or changed since. A result that no test tries to break | A careless review |
| `claims.py` | A sentence that repeats a result without one of its Lean conditions. A summary (abstract, contributions, conclusions, advice, README) that says in words of its own what is conservative, bounded or always so | A claim with all the conditions and the wrong conclusion. A slip in the body or an appendix |
| `readings.py` | A paper that was not read as it stands, a reader who misses faults that are known to be there, a repaired fault that comes back, advice that its author did not approve | What every reader misses. It estimates how much that is |
| `papers.py text --check` | A `printed.md` that is not what the paper prints | |
| `links.py` | An equation, claim or formula that names no source, and a derivation that nothing uses | A source that does not support the claim |
| `wording.py` | Two words that run together in print, a statement or a list that is cut in the middle of a sentence, and code that is printed as text. A heading that is a question or a clause, a paper that speaks of the series, "we", and contractions ([`style.md`](style.md)) | Every other slip in a sentence, and every other fault of style |
| `symbolic/` | A slip in the algebra: SymPy derives each formula again, apart from Lean | A wrong equation at the start |
| `tests/`, `checks/` | A solver that disagrees with a closed form, a bound or another program | An error that both sides share |
| `study.py --check` | A number in the text that the study no longer gives | A number that is computed for another case than the sentence says |
| `gate.py` | A forbidden word in a proof, and whatever the checks above find | |

`tools/tests` plants a defect for each of these checks and expects it to be found. A check that
nobody has seen fail proves nothing.

The gate passes a paper `in progress` with open problems and counts them in a line that begins with
`open:`. These lines are the work that is left.

Who runs them: git at every commit (`hooks/pre-commit`, the quick gate), GitHub at every push (the
full gate), and Claude Code while an agent works (`.claude/settings.json`). There a change to the
checks themselves (`series/tools`, `.github`, `.claude`) is put to the person. Some cloud sessions of
Claude Code do not run the hooks of a repository, and say so when they start. There the agent sets
`git config core.hooksPath series/tools/hooks` and runs `python3 tools/gate.py` itself.

Three things remain that no check here can do. A **person** has to read the main statements and
agree that they are the intended ones. A person who knows the field has to judge whether the
**assumptions** describe the metal. And the programs in `numerics/` are **tested**, not proved.

## Add or change a result

The order matters. A statement that is written after its proof tends to say what could be proved.

1. **State it** in the words of the paper, with every condition: signs, ranges, what is held
   constant, what starts where. Give each symbol its definition.
2. **Try to break it** with numbers, over the whole range that the words allow. Keep this as the
   test `test_<key>` in `numerics/tests/test_statements.py`.
3. **State it in Lean** with `sorry`, and compare the two statements by the six questions below.
   Pin each new definition by cases whose answer is known: a limit, a symmetry, a hand calculation.
4. **Derive it** with SymPy in `numerics/symbolic/`, from the equations of the model, not from the
   result.
5. **Prove it.** If the proof needs another condition, stop. The statement has changed: go back to
   step 1 and change the text as well. Never weaken only the Lean side.
6. **Apply it** in the paper's `Example.lean` to a case with numbers. `statements.py` insists on this
   where the conditions could contradict each other unseen. Ranges of numbers are tried by the random
   test of step 2.
7. **Write the proof** for the reader, from the Lean proof. Lean does not check the printed one.
   Every numbered result has a proof or a derivation in the paper that can be followed with a pencil.
   `reviews.py --blind KEY` says "prints no proof" when it finds none.
8. **Write its claim** in `claims.toml`: the one sentence that repeats the result, with the words for
   every condition that Lean has. The abstract, the contributions, the conclusions, the advice and
   the README take it from there, with `paper.claim("key")` or a marked block. A dropped condition in
   such a sentence is the fault that referees found most often. "Claims" below says how.
9. **Link it** in `links.toml`, and every equation and claim around it.
10. **Have it reviewed** as below, by an agent or a person who had no part in it.

A paper that is being changed has the status `in progress` in `paper.toml`. Then the gate reports
what is missing and lets the commit pass. A `finished` paper passes only if every result is
linked, reviewed as it stands, and applied, every claim has its conditions, and the readings below
found nothing more. So the word `finished` is checked, not declared.

## Claims

A result is stated once, in its theorem, and repeated in one sentence, its claim. In `claims.toml`

- `[conditions."no primary load"]` says which words state a condition (`words`), which only look
  like it (`unless`: "with or without a primary load"), and what it is in Lean (`lean`: a hypothesis
  or a definition). A definition carries conditions: `nortonRelax` solves an equation in which no
  primary load stands;
- `[model]` names a hypothesis that only fixes the model, such as a positive modulus, with a reason;
- `[[claim]]` has a `key`, the `text`, the Lean statements that it `rests` on, and `advice = true` if
  an assessor could act on it. A number in it is a name under `numbers`, with its place in
  `results.json`. A condition that the claim leaves out on purpose stands under `without` with the
  reason. A claim that rests on a computed case or a test has a `source` instead;
- `[plain]` lists a sentence of a summary that sounds like a result and is none, with the reason.

`claims.py N --write` writes `claims.md`, where each condition stands beside its Lean form, and the
blocks of the README. `claims.py N --outside` lists what the summaries say besides the claims. Read
that list: the tool finds the words "conservative", "bounded", "always" and the like, and a result
can be told without them.

## Review

The author is not the referee, and the referee starts from nothing: a fresh context, the paper, and
no account of how the result came about. `/referee 3` runs this for Part III.

**First pass, without Lean.** `python3 tools/reviews.py 3 --blind KEY` prints the statement, its
proof and the equations it cites. The referee

- writes down every condition and every conclusion, as printed;
- looks for a counterexample by hand: a sign turned round, zero, equality, one very large value,
  the far end of every range, compression for tension, unloading, a jump;
- writes `test_<key>`, which draws random cases from the printed conditions, all of them and no
  others, and checks the printed conclusion;
- follows the printed proof step by step.

**Second pass, against Lean.** `--sheet KEY` adds the Lean statements and all their definitions.
The referee answers six questions, in writing:

1. **Objects.** Does each symbol in Lean stand for what the text means? Local or average, true or
   relative, from the start or from now on?
2. **Conditions.** Is every hypothesis in Lean also printed? One that is not printed means that the
   paper claims too much. Look inside the definitions: a structure's fields are conditions. This is
   the most frequent fault.
3. **All and some.** The same "for all" and "there is", in the same order? What may a constant
   depend on? Is a general claim proved for one value only?
4. **Formulas.** Signs, exponents, factors, `<` against `≤`.
5. **Conclusions.** Is every printed conclusion in Lean: the title, "never", "in every", "grows
   with time"? Then the repeats. Write down the full list of conditions of the result. Compare
   `claims.md` with it: do the words quoted for a condition state it? Then go through every other
   sentence that repeats, uses or advises from the result: the paragraphs around it, the discussion,
   captions, tables, appendices, the README and `corrections.md`. A condition that is left out is a
   fault if there is a case for which the sentence is false. This is the most frequent fault, in all
   papers.
6. **Values that exist only in Lean.** `1 / 0 = 0`, the root of a negative number is 0, the
   derivative of a function that has none is 0, `1 / 2 = 0` for whole numbers. `statements.md` says
   where to look. Can all conditions hold at once, and do they hold for the numbers that the paper
   puts in?

**Each fault is judged by someone else.** The referee proposes faults, and proposes too many rather
than too few. A second agent, the validator, gets one fault at a time and decides: *not real*,
*minor* or *substantial*. It has to reproduce the fault: a counterexample, or the two lines that
disagree. What it cannot reproduce is dropped.

**The author repairs, the referee seals.** After a repair the referee reads the result again and
writes its entry in `reviews.toml`: what it tried, what it compared, what it did not check, the
verdict. Then
`--seal KEY` fixes the entry to the text, the Lean statements and the definitions as they are.
When any of these changes, the seal breaks and the result needs another review.

A repair is new text, written in a hurry and by someone who knows what it should say. Several repairs
had a fault of their own, one of them an unsafe piece of advice. So the referee reads the new words
like the old ones, also around the place, and does not take the author's word.

A verdict says no more than was done. `error` is a false statement or an invalid step. `gap` is a
step that is not justified. `omission` is something the reader needs and does not get.
`incomplete` means that it was not fully checked. Only `holds` passes.

## Readings

A referee sees one result at a time. The faults between the results, in a caption, an appendix or a
discussion, are found by someone who reads the whole paper. And "nothing found" says something only
if we know what the reader misses. `/reading 3` runs this for Part III:

1. `readings.py 3 --sheet DIR` writes a copy of the printed text with at least eight faults of the
   past put back, and the key to them beside the folder.
2. A `reader` with a fresh context gets the folder and nothing else, and reports what is wrong.
3. `--score` compares the report with the key. A reader who finds less than 80 % of the planted faults
   has not read well enough, and the reading does not count. Two reports on one sheet also give an
   estimate of the faults that neither of them found.
4. `--record` keeps the reading. Each new finding becomes an open fault in `faults.toml`, and is
   reproduced, repaired or rejected with a reason. The words of a repaired fault may not come back.

A paper is finished when no fault is open, every passage has been read as it stands, and the last two
readings, by different readers, passed and found nothing substantial. Passages that only changed in
wording are read again with `--recheck`.

**The advice is approved by the author.** The claims marked `advice` say what is conservative and
when. The author reads them in `claims.md` and approves them with `readings.py N --approve NAME`. An
agent does not run this command for them, and does not write `readings.toml` by hand. A change to one
of these sentences withdraws the approval.

What this does not show: that the assumptions describe the metal, or that no fault is left. Readers
of one kind have blind spots in common, so the estimate of what is left is a lower one.

## Numbers

The numerical work follows the terms of ASME VVUQ 10, *Verification and Validation in Computational
Solid Mechanics*.

- **Code verification.** Does the program solve the equations? It is compared with closed forms and
  with a program written by others (CalculiX), and its error falls at the expected rate when the
  mesh and the time step are refined.
- **Solution verification.** How large is the numerical error of this result? Each study states it,
  or runs on two meshes and two steps.
- **Validation.** Do the equations describe the metal? Only measurements answer this. The data and
  their source are named, and data that were used to fit the model do not validate it.
- **Uncertainty.** A result from scattered data comes with its range.

Every claim in a paper is one of five kinds, and the text says which: **proved** in Lean,
**derived** by algebra, **computed**, **measured**, or **assumed**. A study of some cases never
supports "always". A number stands in a sentence that names its case: the section, the load, the
range, the temperature.

## When something is wrong

1. Reproduce it: a counterexample, or a failing test.
2. Look for the same fault in all papers, not only where it was found.
3. Repair the statement first, then the proof, the text, the summary, the README.
4. Record it in the paper's `faults.toml`, with the old words and the new. If it changes what a reader
   would believe, also in [`corrections.md`](corrections.md).
5. Plant it in `tools/tests` if a check could have found it, and write that check.
