"""The paper's tables. Each takes what it needs (the facts, the sources) and returns a tabard
table. Nothing is computed here beyond rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Sources,
    sig,
)

from facts import Facts, span


def _table(rows: list[dict], caption: str, label: str):
    return tb.table(rows, caption=caption, label=label, markdown=True)


def factors(f: Facts):
    rows = [
        {
            "Factor": factor.name,
            "Form": factor.form,
            "At the free surface": sig(factor.value, 2),
            "Hoop strain at damage of one (%)": span(factor.hoop_strain),
        }
        for factor in f.factors
    ]
    return _table(
        rows,
        "Published multiaxial ductility factors at the free surface of a tube with no axial "
        "creep, and the hoop creep strain of the outer surface at which each puts a creep "
        "damage of one through the carburised layer, by @eq:tube. Ranges are over three "
        "tubes and three treatments.",
        "tbl:factors",
    )


def versions(sources: Sources):
    repository = sources.repository
    if repository.commit is None:
        commit = "Not recorded: this copy was built outside a git checkout"
    else:
        commit = f"`{repository.commit}`" + (
            " plus uncommitted changes" if repository.modified else ""
        )
    v = sources.versions
    rows = [
        ("Proof assistant", f"Lean 4, version {v['lean']}"),
        ("Mathematical library", f"Mathlib, commit `{v['mathlib']}`"),
        (
            "Earlier development",
            f"CreepLean, github.com/jcakstins/creep-lean, commit `{v['creep_lean']}`",
        ),
        ("Computer algebra", f"SymPy {v['sympy']}"),
        (
            "Differential equation solver",
            f"LSODA through `solve_ivp` of SciPy {v['scipy']}, with NumPy {v['numpy']} and "
            f"Python {v['python']}",
        ),
        (
            "Finite-element solver",
            "No general-purpose one. The solver for the time before the steady state is "
            "written here: one displacement per ring edge, in the radius only",
        ),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
