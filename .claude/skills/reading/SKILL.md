---
name: reading
description: Have a whole paper of the series read by fresh readers who are scored on planted faults, and keep the result. Use for /reading, "audit Part 3", "is this paper finished", after the results of a paper are sealed, and when tools/readings.py says that readings are missing.
---

# Have a paper read

Argument: a part number N. Commands run from `series/`. The rules are under "Readings" in
`series/docs/verification.md`.

1. `python3 tools/gate.py` passes and `python3 tools/reviews.py N` has no problems. A reader must not
   lose time on what a program or a referee finds.
2. `python3 tools/readings.py N --sheet DIR/partN --seed S`, with a new empty folder `DIR` outside the
   repository and a seed that was not used before. It says how many faults it planted. A sheet with
   fewer than eight does not count: add faults of the kinds that other papers had to `faults.toml`,
   with `was` the wrong words and `now` the words of this paper.
3. Start one `reader`, or two on the same sheet for an estimate of what is left. The message is the
   folder and nothing on what changed or what you expect. The second one is told to write
   `partN.second.toml`: a report belongs to the sheet that its name begins with.
4. `python3 tools/readings.py N --score REPORT [REPORT]`. Report the score as it is, also a bad one.
   Below the pass mark, start another reader on a new sheet with another seed.
5. `python3 tools/readings.py N --record REPORT`. Then reproduce each new finding, and repair it or
   reject it in `faults.toml` with the reason. Look for the same fault in the other papers.
6. After repairs, `--changed` lists the passages to read again. Send them to the reader who proposed
   the fault, and keep the answer with `--recheck`.
7. Repeat until two readings in a row, by different readers, pass and find nothing substantial.
8. Show the author the advice in `claims.md`, and what it changes against the last approved words. The
   author approves it. Do not run `--approve` yourself unless they have just said so in this
   conversation, about these words.

Report: the scores, the estimate of what is left, the faults found and repaired, and what
`python3 tools/readings.py N` still lists.
