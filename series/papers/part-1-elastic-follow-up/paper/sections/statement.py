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
            "model wrote the Lean definitions, statements and proofs, the proofs in ordinary",
            "mathematics in Appendix A and the Python code, performed the computer algebra and the",
            "numerical study, and searched and read the literature. The author chose the subject",
            "and the method (formal proof, followed by numerical evaluation and comparison with",
            "experiment), supplied papers that are not openly available, set the scope and the",
            "constraints, and directed the work. No AI system is an author of this paper.",
        ),
        text(
            "**Verification of the mathematics.** Every numbered result is stated in Lean 4 and",
            f"checked by the Lean kernel. All {len(statements)} Lean statements compile without",
            "`sorry` and depend only on the three standard axioms `propext`, `Classical.choice`",
            "and `Quot.sound`, as reported by Lean's `#print axioms` command. The check is",
            "deterministic, does not involve the AI model, and can be repeated with the commands",
            "described below. It establishes that each Lean statement follows from the Lean",
            "definitions. Each theorem with conditions on functions or for all times is applied",
            "in Lean to a case that is written out, which shows that its conditions can be met.",
            "The evidence for each equation and claim apart from the Lean statement is listed in",
            "the file `links.md`. Two matters are not established by this check. Whether the",
            "definitions describe the assessment procedure is a modelling judgement. The proofs",
            "in Appendix A are an account for the reader, intended to be verified by hand, and",
            "were not themselves machine-checked. The computer algebra comprises",
            f"{sources.steps} steps, all of which hold.",
        ),
        text(
            "**Numerical results.** No finite element analysis is used in this paper. Every",
            "numerical result is the solution of ordinary differential equations or the root of",
            "an algebraic equation, and all results are regenerated from the code by one",
            "command. The stored results are compared with a new computation to one part in a",
            "million. No computed number in the text, the tables or the figures is entered by",
            "hand: the program that typesets the paper reads each from the stored results.",
            "Values quoted from the literature carry their citation. On every build the program",
            f"also performs {sources.checks} numerical checks, which attempt to falsify the",
            f"numbered statements, and {sources.tests} unit tests of the numerical package.",
        ),
        text(
            "**Reproducibility.** The repository of @tbl:versions contains all sources, and the",
            "README of its folder `series` gives the commands. They rebuild the Lean proofs,",
            "confirm that no statement is left unproved and that only the standard axioms are",
            "used, repeat the computer algebra, the checks and the tests, and repeat the study and",
            "compare it with the stored results.",
        ),
        tables.versions(sources),
        text(
            "**Responsibility.** The author takes full responsibility for the scientific validity",
            "of this work and for the accuracy of its citations once it has been reviewed. The",
            "author has read an earlier version of this draft. No one else has reviewed it.",
        ),
    ]
