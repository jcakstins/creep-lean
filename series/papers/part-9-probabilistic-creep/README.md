# Part IX: Distribution-free probabilistic bounds on creep damage

**Subject.** What the paper determines, for which component, material and conditions.

**Model.** The model in two or three sentences, with its equations.

## Key results

### 1. The result as a noun phrase

The result in one or two sentences, with every condition.

The main equation, and what its symbols mean.

**Evidence.** Proved in Lean, computed or measured.

## Limitations

- What the results do not cover.

## In this folder

| Path | What it is |
|---|---|
| [`part-9-probabilistic-creep.pdf`](part-9-probabilistic-creep.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part9` |
| `numerics/` | The Python package `part9` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean reads it (generated) |
| `links.toml` | What stands behind each result, equation and claim; `links.md` shows it |

| `reviews.toml` | Who compared each result with its Lean statement, and how |
| `faults.toml`, `readings.toml` | What readers found, and how many known faults they found |
| `printed.md` | The paper as plain text (generated) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
