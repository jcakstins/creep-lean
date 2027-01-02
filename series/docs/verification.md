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

The results and their presentation are kept apart. Lean, the algebra and the tests hold the results,
and the numbered statements, proofs and equations of the paper are sealed to them. The rest of the
text (abstract, introduction, discussion, advice) is not tied to Lean by a program. It may be
reworded at any time, and a reader checks what it says.

## What each check is for

| Check | What it finds | What it cannot find |
|---|---|---|
| `lake build --wfail` | An invalid proof, and every warning of Lean and of the style rules of Mathlib. A letter that nobody declared is an error (`autoImplicit = false`) | A valid proof of the wrong statement |
| `lake test` | A theorem of any library, also a private one, that rests on more than the three axioms of Lean. What the linters of Batteries see: a condition that no proof uses, an equation whose two sides are the same, a definition that should be a theorem. A statement that looks like another one, because an order, an instance or the way in which Lean shows a formula was changed. Hypotheses that plainly contradict each other | A valid proof of the wrong statement. A contradiction that `linarith`, `nlinarith` and `grind` do not see |
| `statements.py --all-proved` | A missing proof (`sorry`), an added axiom, trust in the compiler | The same |
| `kernels.py` | A fault in Lean's kernel, or a tampered file: two other programs check every proof again | A fault that all three share. Mathlib's own proofs are taken as published |
| `statements.py --all-applied` | An empty theorem: a statement whose conditions speak of all values of something, or name a definition, a set or an object of the series, also inside the conclusion, has to be applied to a written-out case. A case that only names the theorem does not count. The other statements only have ranges of numbers as conditions | A case that is possible and that nobody meets in practice. Conditions that are left inside the conclusion of the case |
| `statements.md` | A hidden condition or definition: it shows every statement as Lean reads it | Nothing by itself. It is what a referee reads |
| `book.py` | In the textbook: a label "proved" on something that is no theorem, or without a case with numbers. A page that shows an old statement. `build.js` and `check.js` stop at a label that is written in another way, and at a theorem beside a label that does not name it | The same as `statements.py` |
| `reviews.py` | A statement that was not reviewed, or changed since. A result that no test tries to break, or without a printed proof. A statement whose words stand outside of it, where no seal holds them. A test that asserts nothing | A careless or an invented review. A test that asserts too little: read it before you seal |
| `claims.py`, an aid that stops nothing | In a part with a `claims.toml`: a sentence that repeats a result without one of its Lean conditions | A claim with all the conditions and the wrong conclusion. A slip anywhere else |
| `readings.py`, an aid that stops nothing | A reader who misses faults that are known to be there, a repaired fault that comes back | What every reader misses |
| `papers.py text --check` | A `printed.md` that is not what the paper prints | |
| `links.py` | An equation, claim or formula that names no source, something "known" without a citation, and a derivation that nothing uses | A source that does not support the claim |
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
checks themselves is put to the person. `CHECKS` in `tools/gate.py` lists these files, and CI reports
a change to the same files. Some cloud sessions of
Claude Code do not run the hooks of a repository, and say so when they start. There the agent sets
`git config core.hooksPath series/tools/hooks` and runs `python3 tools/gate.py` itself.

Three things remain that no check here can do. A **person** has to read the main statements and
agree that they are the intended ones. A person who knows the field has to judge whether the
**assumptions** describe the metal. And the programs in `numerics/` are **tested**, not proved.

## The drafts and the textbook

New research starts in a folder of `drafts/`, and the textbook in `drafts/textbook` explains it. Their
Lean files are libraries of the same Lake project as the papers, with the same options, linters, tests
and forbidden words. A statement of the textbook has the label "proved" only if it names its theorems.
The pages show these as Lean reads them, from `textbook/data/lean.json`, which `book.py` writes. Each
label is reviewed and sealed like a numbered result of a paper, in `textbook/reviews.toml`
(`reviews.py book`). A case with numbers is a theorem in a namespace `Example`. Lean forgets what is
written as `example`, so that no program could see what it applies.

A new definition has

- a case with numbers;
- a limit, a symmetry or a known formula that it has to give;
- if it is a property, one object that has it and one that does not;
- its domain in the description, with the value that Lean takes outside of it.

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
   `reviews.py` reports one without.
8. **Repeat it with its conditions** in the abstract, the contributions, the conclusions and the
   advice. A dropped condition in such a sentence is the fault that referees found most often. A
   README states no result: that of a paper is written from its `paper.toml`.
9. **Link it** in `links.toml`, and every equation and claim around it.
10. **Have it reviewed** as below, by an agent or a person who had no part in it.

A paper that is being changed has the status `in progress` in `paper.toml`. Then the gate reports
what is missing and lets the commit pass. A `finished` paper passes only if every result is
linked, reviewed as it stands, and applied. So the word `finished` is checked, not declared.

## Claims

A paper may keep the sentences that repeat its results in one place, `claims.toml`, so that every
summary uses the same words. No paper has to. In `claims.toml`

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

`claims.py N --write` writes `claims.md`, where each condition stands beside its Lean form.
`claims.py N --outside` lists what the summaries say besides the claims. The tool
compares words. Three claims of Part I passed it and were false, so read `claims.md`.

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
   captions, tables, appendices and `corrections.md`. A condition that is left out is a
   fault if there is a case for which the sentence is false. This is the most frequent fault, in all
   papers.
6. **Values that exist only in Lean.** `1 / 0 = 0`, the root of a negative number is 0, the
   derivative of a function that has none is 0, `1 / 2 = 0` for whole numbers. `statements.md` says
   where to look. The variance of a quantity without a finite variance is 0. Can all conditions hold
   at once, and do they hold for the numbers that the paper puts in? Name an object that meets every
   condition, with the fields of every structure. Is it more than zero, one point or an empty set?
   Does the case in `Example.lean` show the conclusion for numbers of a real component, or are
   conditions left inside its own conclusion?

**Each fault is judged by someone else.** The referee proposes faults, and proposes too many rather
than too few. The one who leads the review reproduces each of them, with a calculation or with the two
lines that disagree, and decides: *not real*, *minor* or *substantial*. What cannot be reproduced is
dropped. A fault that no calculation settles goes to a second agent, the validator.

**The author repairs, the referee seals.** After a repair the referee reads the result again and
writes its entry in `reviews.toml`: what it tried, what it compared, what it did not check, the
verdict. Then `--seal KEY` fixes the entry to both sides of the comparison as they are. One seal,
`words`, holds the printed statement and proof, the other, `lean`, the Lean statements and the
definitions. When one side changes, its seal breaks and the result needs another review.

The two sides are kept apart so that a text can be reworded without a doubt about the proof. If only
`words` is broken, Lean is as it was reviewed, and the referee compares the new words with it. The
comments in Lean are in neither seal. They explain the code, and no result rests on them. They name
other Lean theorems and never the number of a result in a text, which the gate checks. So a paper, a
page or the order of the results can change without a change of a Lean file.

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
4. `--record` keeps the score. Each new finding becomes an open fault in `faults.toml`, and is
   reproduced, repaired or rejected with a reason. The words of a repaired fault may not come back.

A paper is read once in this way before it is shown to others, and again after a rewrite. The reading
does not decide whether a paper is finished.

What this does not show: that the assumptions describe the metal, or that no fault is left. Of 20 known
faults of Part I one reader found 11 and a second one 10, all of them among the 11, and readers who had
to give a verdict on every single sentence found 13. All seven substantial ones were found by one or
another of them. Readers of one kind have blind spots in common, so the estimate of what is left is a
lower one.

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
3. Repair the statement first, then the proof, the text and the summary.
4. Record it in the paper's `faults.toml`, with the old words and the new. If it changes what a reader
   would believe, also in [`corrections.md`](corrections.md).
5. Plant it in `tools/tests` if a check could have found it, and write that check.
