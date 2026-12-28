---
name: reading
description: Have a whole paper of the series read by a fresh reader who is scored on planted faults. Use for /reading, "audit Part 3", and after a rewrite of a paper, once its results are sealed.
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
5. `python3 tools/readings.py N --record REPORT`. Then reproduce each new finding, and repair it or
   reject it in `faults.toml` with the reason. Look for the same fault in the other papers.
6. Tell the author what changed in the advice to assessors, sentence by sentence.

One reading is enough unless it finds something substantial. Report the score, the faults found and
repaired, and what `python3 tools/readings.py N` still lists.
