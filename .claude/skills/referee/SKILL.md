---
name: referee
description: Review the numbered results of a paper of the series before it counts as finished. Use for /referee, "review Part 3", after any change to a statement, a definition or a printed proof, and when tools/reviews.py reports a missing or a broken seal.
---

# Review a paper

Arguments: a part number, and perhaps keys. Without keys, take what `python3 tools/reviews.py N`
reports, run from `series/`. The rules are in `series/docs/verification.md`.

1. Run `python3 tools/gate.py`, build the part, and run `python3 tools/papers.py text N`, so that
   `statements.md`, the claims, the links and `printed.md` are current. The referee must not lose
   time on what a program finds.
2. Start `referee` agents, each with up to four results that belong together. Give them the part
   number and the keys. Do not say what changed, what you expect, or that it is right.
3. For each fault they report, start one `validator` with the referee's words. Drop what it calls
   not real. If it is undecided, settle it yourself with a calculation.
4. Repair what is substantial or minor, as "When something is wrong" says: first look for the same
   fault in the other papers. The statement goes first, then Lean, the claim in `claims.toml`, the
   text. Enter the fault in the paper's `faults.toml` with the old words (`was`), the reason (`why`)
   and the new words (`now`), as `printed.md` has them.
5. Send a repaired result back to its referee, or to a new one if the statement changed.
6. When the referee has nothing left, ask it for the `[[review]]` entries, in its own words, with
   what it did not check. Copy them into the paper's `reviews.toml` as they are, and seal them:
   `python3 tools/reviews.py N --seal KEY`. Leave `person` out: only a person who has read the
   result may ask for it.
7. Report the faults that were found and repaired, and what stayed unchecked. When all results of a
   paper are sealed, the whole paper is read: `/reading N`.
