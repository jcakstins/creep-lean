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

## What each check is for

| Check | What it finds | What it cannot find |
|---|---|---|
| `lake build` | An invalid proof | A valid proof of the wrong statement |
| `statements.py --all-proved` | A missing proof (`sorry`), an added axiom, trust in the compiler | The same |
| `kernels.py` | A fault in Lean's kernel, or a tampered file: two other programs check every proof again | A fault that all three share. Mathlib's own proofs are taken as published |
| `statements.py --all-applied` | An empty theorem: a statement whose conditions speak of all values of something, or name a definition of the series, has to be used on a written-out case. The others only have ranges of numbers as conditions | A case that is possible and that nobody meets in practice |
| `statements.md` | A hidden condition or definition: it shows every statement as Lean reads it | Nothing by itself. It is what a referee reads |
| `reviews.py` | A statement that was not reviewed, or changed since. A result that no test tries to break | A careless review |
| `links.py` | An equation, claim or formula that names no source, and a derivation that nothing uses | A source that does not support the claim |
| `wording.py` | Two words that run together in print, a statement or a list that is cut in the middle of a sentence, and code that is printed as text. A heading that is a question or a clause, a paper that speaks of the series, "we", and contractions ([`style.md`](style.md)) | Every other slip in a sentence, and every other fault of style |
| `symbolic/` | A slip in the algebra: SymPy derives each formula again, apart from Lean | A wrong equation at the start |
| `tests/`, `checks/` | A solver that disagrees with a closed form, a bound or another program | An error that both sides share |
| `study.py --check` | A number in the text that the study no longer gives | A number that is computed for another case than the sentence says |
| `gate.py` | A forbidden word in a proof, and whatever the checks above find | |

`tools/tests` plants a defect for each of these checks and expects it to be found. A check that
nobody has seen fail proves nothing.

Who runs them: git at every commit (`hooks/pre-commit`, the quick gate), GitHub at every push (the
full gate), and Claude Code while an agent works (`.claude/settings.json`). Some cloud sessions of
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
8. **Repeat it with its conditions.** The abstract, the introduction, the conclusions, the README and
   the advice to assessors say the result again, in fewer words. A condition that is dropped there is
   the fault that the referees of the first audit found most often. Say "for steady loads" where the
   theorem needs steady loads.
9. **Link it** in `links.toml`, and every equation and claim around it.
10. **Have it reviewed** as below, by an agent or a person who had no part in it.

A paper that is being changed has the status `in progress` in `paper.toml`. Then the gate reports
what is missing and lets the commit pass. A `finished` paper passes only if every result is
linked, reviewed as it stands, and applied.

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
   with time"? Then the repeats. Write down the full list of conditions of the result, and go
   through every sentence outside the statement that repeats, uses or advises from it: abstract,
   introduction, "What it says", discussion, guide, conclusions, captions, tables, README and
   `corrections.md`. A condition that is left out is a fault if there is a case for which the
   sentence is false. This was the most frequent fault of the last round, in all papers.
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

A repair is new text, written in a hurry and by someone who knows what it should say. In the first
audit several repairs had a fault of their own, one of them an unsafe piece of advice. So the referee
reads the new words like the old ones, also around the place, and does not take the author's word.

A verdict says no more than was done. `error` is a false statement or an invalid step. `gap` is a
step that is not justified. `omission` is something the reader needs and does not get.
`incomplete` means that it was not fully checked. Only `holds` passes.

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
4. Record it in [`corrections.md`](corrections.md).
5. Plant it in `tools/tests` if a check could have found it, and write that check.
