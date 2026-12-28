---
name: write-paper
description: Write or change the text of a paper of the series (abstract, introduction, body, captions, conclusions, advice, README) so that no sentence claims more than its proof. Use for /write-paper, for any rewording, shortening or change of style of a paper, and for a new paper once its results are proved.
---

# Write or change the text of a paper

The results and their presentation are kept apart. Lean, the algebra and the tests hold the results,
and a change of wording must not touch them. What goes wrong is the sentence that repeats a result
and leaves a condition out. It reads better, and it is false. The rules are in
`series/docs/style.md` and in "Claims" of `series/docs/verification.md`. Commands run from `series/`.

## A sentence that repeats a result

Ask of every sentence: could a reader act on it, or quote it as a result? If yes, it is a claim.

- **In a summary** (abstract, contributions, conclusions, advice, README) it comes from `claims.toml`,
  through `paper.claim("key")`. Change its words there and nowhere else. If a place needs a shorter
  sentence, say less about the background, not less about the conditions. If it needs a different
  result, write another claim.
- **In the body** it stands beside the theorem, or names it, and has the conditions of the theorem.
  "The present section assumes Norton creep" covers that section and nothing outside it.

To write a claim, open the statement in `statements.md`. List its hypotheses, then open every
definition that it names and list what that assumes: a primary load, one modulus, a constant factor,
strain hardening, two bars. Put each into words that an assessor uses. Then write the sentence.

| It said | It is true only | Lost because |
|---|---|---|
| For Norton creep the damage of a dwell is bounded | without a primary load | the load is absent from an equation inside a definition |
| The single-point equation is conservative | for a bar in tension that sheds stress, and for a creep law of stress alone | the bound is on signed values |
| At most 0.4 % creep strain at the surface | under strain control, for the yield stresses of one cast | the case stood two sections earlier |
| The equivalent depth is conservative | with the geometry factor of the actual depth | the factor was taken for granted |
| Slows and does not arrest the crack | "is not shown to arrest it" for the general case | the conclusion was wider than the theorem |

## Order of work

1. Set `status = "in progress"` in `paper.toml`.
2. Write the claims, then `python3 tools/claims.py N --write`.
3. Write the text around them. For the advice, say what is conservative, for which quantity, when it
   applies and when it does not.
4. `python3 tools/papers.py text N`, and read `printed.md` once from start to end, as a reader who
   does not know what was meant.
5. `python3 tools/claims.py N --outside` lists what the summaries say besides the claims. None of it
   may state a result.
6. `python3 tools/gate.py`, and repair what it finds.
7. `python3 tools/reviews.py N` lists the results whose printed words changed: `/referee N KEY ...`.
   Then `/reading N`.
8. `python3 tools/papers.py typeset N` last, and look at the pages.

## What to tell the person

Say in plain words whether a result changed, or only the sentence about it, and show it: the
difference in `lean/`, or that there is none. A claim that became narrower changes the advice, also
when no proof changed. List each of these.
