"""The AI Usage & Computational Verification Statement. It says who did what, what was
verified by machine and how to repeat that, and who answers for the paper."""

from __future__ import annotations

from paperkit import (
    Context,
    text,
)

import tables


def section(paper: Context) -> list:
    sources = paper.sources
    statements = sources.statements
    proved = sum(statement.proved for statement in statements.values())
    assert proved == len(statements), "the statement says that every statement is proved"
    return [
        "## AI Usage & Computational Verification Statement {#sec:ai}",
        text(
            "**Use of AI.** The prose and the structure of this manuscript were drafted by an",
            "AI model, Claude, made by Anthropic, under the direction of the author. The same AI",
            "model wrote the Lean definitions, statements and proofs, wrote the proofs in",
            "ordinary mathematics in Appendix A, wrote the Python code, ran the computer algebra",
            "and the numerical study, and searched and read the literature. The author",
            "chose the subject and the method (formal proof first, numerical evaluation",
            "second, comparison with experiment third), supplied papers that are not openly",
            "available, set the scope and the constraints, and directed the work. No AI system",
            "is an author of this paper.",
        ),
        text(
            "**Verification of the mathematics.** Every numbered result is stated in Lean 4 and",
            f"checked by the Lean kernel. All {len(statements)} Lean statements compile without",
            "`sorry` and depend only on the three standard axioms `propext`, `Classical.choice`",
            "and `Quot.sound`, as reported by Lean's `#print axioms` command. The check is",
            "deterministic, does not involve the AI model, and can be repeated by anyone with the",
            "commands below. It establishes that each Lean statement follows from the Lean",
            "definitions. Each theorem with conditions on functions or for all times",
            "is applied in Lean to a case that is written out, so its conditions can be met. The",
            "file `links.md` lists what stands behind each equation and claim apart from the Lean",
            "statement. Two things it does not establish. Whether the definitions describe the",
            "assessment procedure is a modelling judgement. And the proofs in Appendix A are an",
            "account for the reader, written to be checked by hand, and were not themselves",
            "machine-checked. The computer algebra has",
            f"{sources.steps} steps, and all hold.",
        ),
        text(
            "**Numerical results.** No finite-element analysis is used in this paper. Every",
            "numerical result is the solution of ordinary differential equations, and all of",
            "them are regenerated from the code by one command. The stored results are",
            "compared with a fresh run to one part in a million. No computed number in the",
            "text, the tables or the figures is typed by hand: the script that typesets the",
            "paper reads each from the stored results, and values quoted from the literature",
            f"carry their citation. On every build it also runs {sources.checks}",
            f"numerical checks that try to break the numbered statements and {sources.tests}",
            "unit tests of the numerical package.",
        ),
        text(
            "**How to repeat the verification.** Check out the repository of @tbl:versions and",
            "follow the README of the folder `series`. Its commands rebuild the Lean proofs,",
            "confirm that no statement is left unproved and that only the standard axioms are",
            "used, redo the computer algebra, run the checks and the tests, and rerun the study",
            "and compare it with the stored results.",
        ),
        tables.versions(sources),
        text(
            "**Responsibility.** The author takes full responsibility for the scientific validity",
            "of this work and for the accuracy of its citations once it has been reviewed. The",
            "author has read this draft. No one else has reviewed it.",
        ),
    ]
