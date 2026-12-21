"""The AI Usage & Computational Verification Statement. It says who did what, what was
verified by machine and how to repeat that, and who answers for the paper."""

from __future__ import annotations

import tables
from context import Context
from wording import text

# The version of the AI model, as the author wishes to state it; None leaves the version out
# of the sentence, which then names the model family and its maker only.
MODEL_VERSION: str | None = None


def section(paper: Context) -> list:
    sources = paper.sources
    statements = sources.statements
    proved = sum(statement.proved for statement in statements.values())
    assert proved == len(statements), "the statement says that every statement is proved"
    model = (
        f"Claude ({MODEL_VERSION}), made by Anthropic,"
        if MODEL_VERSION
        else ("Claude, made by Anthropic,")
    )
    by_hand = paper.numbered.name("conservative-law")
    return [
        "## AI Usage & Computational Verification Statement {#sec:ai}",
        text(
            "**Use of AI.** The prose and the structure of this manuscript were drafted by an",
            f"AI model, {model} under the direction of the first",
            "author. The use of AI went further than drafting and further than code",
            "boilerplate. The same AI model wrote the Lean definitions, statements and proofs,",
            "wrote the proofs in ordinary mathematics in Appendix A, wrote the Python",
            "code, ran the numerical study, and searched and read the literature. The first author",
            "chose the subject and the method (formal proof first, numerical evaluation",
            "second, comparison with experiment third), supplied papers that are not openly",
            "available, set the scope and the constraints, and directed the work. No AI system",
            "is an author of this paper.",
        ),
        text(
            f"**Verification of the mathematics.** Every numbered result except {by_hand} is",
            "stated in Lean 4 and checked by the Lean kernel; that one is derived from the",
            f"others by hand (Appendix A). All {len(statements)} Lean statements compile",
            "without `sorry` and depend only on the three standard axioms `propext`,",
            "`Classical.choice` and",
            "`Quot.sound`, as reported by Lean's `#print axioms` command. The check is",
            "deterministic, does not involve the AI model, and can be repeated by anyone with",
            "the commands below. It establishes that each Lean statement follows from the Lean",
            "definitions. Three things it does not establish. Whether the definitions describe",
            "the assessment procedure is a modelling judgement. The proofs in Appendix A are an",
            "account for the reader, written to be checked by hand, and were not themselves",
            "machine-checked. And a few steps are derived by hand from proved statements;",
            "Appendix C lists every one.",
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
            "**How to repeat the verification.** With the repository of @tbl:versions checked",
            "out and the `mise` tool installed, `mise install`, `mise run setup` and then",
            "`mise run reproduce` rebuild the Lean proofs, confirm that no statement is left",
            "unproved and that only the standard axioms are used, run the checks and the",
            "tests, rerun the numerical study and compare it with the stored results, and",
            "rebuild this document. The Lean check alone is `lake build` in the `lean`",
            'directory followed by `python3 lean/scripts/status.py --expect-open ""`. A',
            "container definition pins the same tools for a machine that has none of them.",
        ),
        tables.versions(sources),
        text(
            "**Responsibility.** The first author takes full responsibility for the",
            "scientific validity of this work and for the accuracy of its citations. The",
            "proposed second author has not yet reviewed this draft, and nothing in it should",
            "be attributed to a second author before that review.",
        ),
    ]
