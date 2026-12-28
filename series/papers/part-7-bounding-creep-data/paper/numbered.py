"""The paper's numbered results, declared once in the order they appear."""

from __future__ import annotations

import paperkit
from paperkit import Result

# "new" marks what was not found in the sources read; "setting" what is known, or follows from it in
# a few lines.
DECLARED = (
    Result(
        "mesh",
        "Proposition",
        "Elastic solution and redistribution matrix",
        ("K1", "K2", "I1", "I3"),
    ),
    Result(
        "history",
        "Proposition",
        "Existence and uniqueness for continuous loads",
        ("R1", "R2", "R3"),
    ),
    Result(
        "two-runs",
        "Theorem",
        "Bounds on creep strain from two solutions",
        ("A1", "A2", "B1", "B2", "B3", "G1", "G2"),
        standing="new",
    ),
    Result(
        "two-runs-damage",
        "Corollary",
        "Bounds on creep damage from two solutions",
        ("B4", "B5", "B6"),
        standing="new",
    ),
    Result(
        "exactly",
        "Theorem",
        "Necessary and sufficient condition for two-solution bounds",
        ("C1", "D3", "D4", "I2"),
        standing="new",
    ),
    Result(
        "slower",
        "Proposition",
        "Effect of the local creep rate on the creep strain elsewhere",
        ("D1", "D2", "E1"),
        standing="new",
    ),
    Result(
        "fibres",
        "Proposition",
        "Creep rate and creep strain in a section of three fibres",
        ("E2", "E3"),
        standing="new",
    ),
    Result(
        "one-run",
        "Theorem",
        "Bound on a displacement from a trial solution",
        ("J1",),
        standing="new",
    ),
    Result(
        "any-element",
        "Corollary",
        "Applicability to finite element models",
        ("K5", "K9"),
        standing="new",
    ),
    Result(
        "damage",
        "Theorem",
        "Bound on a damage measure from a trial solution",
        ("J4", "J8"),
        standing="new",
    ),
    Result(
        "exhaustion",
        "Corollary",
        "Creep damage by ductility exhaustion",
        ("M1",),
        standing="new",
    ),
    Result(
        "gap",
        "Proposition",
        "Evaluation of the gap",
        ("K3", "K6", "K7", "K4", "K4a", "K8", "J2", "J3", "J5", "J6", "J7"),
    ),
    Result("weak-form", "Proposition", "Weak form of equilibrium", ("N1", "N5")),
    Result(
        "body",
        "Theorem",
        "Bounds for a continuous body",
        ("N2", "N3", "N7"),
        standing="new",
    ),
    Result(
        "weak-damage",
        "Corollary",
        "Weak form of creep damage and its bound",
        ("N4", "N6"),
        standing="new",
    ),
    Result(
        "yield",
        "Theorem",
        "Bounds for yielding and hardening materials",
        ("P1", "P2", "P3", "P3a", "P4", "P5", "P6", "P7", "P8", "P9"),
        standing="new",
    ),
    Result(
        "steady",
        "Theorem",
        "Damage bound from an equilibrium stress field under steady load",
        ("Q1", "Q5", "Q6"),
        standing="new",
    ),
    Result(
        "locked-in",
        "Theorem",
        "Creep work and creep strain under a self-equilibrated stress",
        ("Q2", "Q3", "Q7", "Q8"),
        standing="new",
    ),
    Result(
        "faster",
        "Proposition",
        "Time scaling for a uniform factor on the creep rate",
        ("Q4", "Q9", "R4"),
    ),
    Result(
        "tube",
        "Proposition",
        "Thick-walled tube under pressure",
        ("H1", "H2", "H3", "H4", "H5", "H6", "H7"),
    ),
    Result(
        "life",
        "Corollary",
        "Bounds on life, order of mechanisms and rejection by a test",
        ("F1", "F2", "F3"),
    ),
    Result("held", "Proposition", "Stress of a bar at fixed length", ("L1", "L2", "L3", "L4")),
    Result(
        "layer",
        "Proposition",
        "Effect of a layer on steady-state creep of a wall",
        ("O1", "O2", "O3", "O4"),
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
