# Part __ROMAN__: __TITLE__

**Subject.** What the paper determines, for which component, material and conditions.

**Model.** The model in two or three sentences, with its equations.

## Key results

### 1. The result in one sentence

The main equation, what it means, and the conditions under which it holds.

**Evidence.** Proved in Lean, computed or measured.

## Limitations

- What the results do not cover.

## In this folder

| Path | What it is |
|---|---|
| [`__FOLDER__.pdf`](__FOLDER__.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part__N__` |
| `numerics/` | The Python package `part__N__` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean reads it (generated) |
| `links.toml` | What stands behind each result, equation and claim; `links.md` shows it |
| `reviews.toml` | Who compared each result with its Lean statement, and how |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
