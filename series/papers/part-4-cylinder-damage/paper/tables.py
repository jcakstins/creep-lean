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


def symbols(n):
    steady = n.name("steady")
    rows = [
        ("$a$, $b$", "Inner and outer radius of the tube"),
        ("$r$, $s$", "Radius, and radius as a variable of integration"),
        ("$x$", "Depth below the outer surface"),
        ("$P$", "Internal pressure"),
        ("$sigma_r$, $sigma_theta$, $sigma_z$", "Radial, hoop and axial stress"),
        ("$overline(sigma)$", "Von Mises stress"),
        ("$sigma_1$, $sigma_m$", "Largest principal stress, mean stress"),
        ("$T$", "Triaxiality, $sigma_m \\/ overline(sigma)$"),
        ("$dot(overline(epsilon))^c$", "Equivalent creep strain rate, @eq:record"),
        (
            "$epsilon_theta (b)$, $dot(epsilon)_theta (b)$",
            "Hoop creep strain of the outer surface, @eq:tube, and its rate, @eq:record",
        ),
        ("$u$", "Radial displacement"),
        (
            "$dot(u)$, $sigma_r'$",
            "A dot denotes the derivative with respect to time, a prime that with respect to $r$",
        ),
        ("$n$", "Creep exponent of Norton's law"),
        ("$kappa (r)$", "Creep strength, the stress for unit creep rate"),
        (
            "$a_j$, $b_j$, $kappa_j$, $w_j$",
            f"Inner and outer radius, creep strength and weight of ring $j$, {steady}",
        ),
        ("$overline(kappa)$", f"Strength of the equivalent uniform layer, {n.name('uniform')}"),
        (
            "$W$, $W_0$",
            "Integral of the creep strength over the wall, @eq:steady, and its value without the "
            "layer",
        ),
        ("$c$, $g$", "Constants of the steady-state solution in Appendix C, $g = c^n$"),
        ("$d$", "Uniaxial creep ductility, a function of the depth"),
        (
            "$F$, $F_0$",
            "Multiaxial ductility factor, @eq:spindler, and its value at the free surface, "
            "@eq:factor",
        ),
        ("$p$, $q$", "Constants of Spindler's factor, @eq:spindler"),
        ("$k$", "Constant of two published factors, Appendix A"),
        ("$f$", "Factor by which the layer lowers the uniaxial ductility of the surface"),
        (
            '$t_"layer"$, $t_"plain"$',
            "Times to a given damage of the outer surface with and without a layer, @eq:damage",
        ),
    ]
    return _table(
        [{"Symbol": symbol, "Meaning": meaning} for symbol, meaning in rows],
        "Nomenclature.",
        "tbl:symbols",
    )


def factors(f: Facts):
    rows = [
        {
            "Factor": factor.name,
            "Form": factor.form,
            "Surface value": sig(factor.value, 2),
            "Hoop creep strain (%)": span(factor.hoop_strain),
        }
        for factor in f.factors
    ]
    return _table(
        rows,
        "Values of the published multiaxial ductility factors at the free surface of a tube "
        "with no axial creep, and the corresponding hoop creep strain of the outer surface at a "
        "creep damage of one through the carburised layer, by @eq:tube. Ranges are over three "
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
        ("Computer algebra", f"SymPy {v['sympy']}"),
        (
            "Differential equation solver",
            f"LSODA through `solve_ivp` of SciPy {v['scipy']}, with NumPy {v['numpy']} and "
            f"Python {v['python']}",
        ),
        (
            "Finite-element solver",
            "No general-purpose program. The solver for the transient before the steady state "
            "was written for the present work: one radial displacement per ring edge",
        ),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
