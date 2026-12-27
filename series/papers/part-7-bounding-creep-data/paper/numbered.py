"""The paper's numbered results, declared once in the order they appear."""

from __future__ import annotations

import paperkit
from paperkit import Result

# "new" marks what was not found in the sources read; "setting" what is known, or follows from it in
# a few lines.
DECLARED = (
    Result(
        "mesh", "Proposition", "Any finite element model has this form", ("K1", "K2", "I1", "I3")
    ),
    Result(
        "history", "Proposition", "A load that does not jump gives one history", ("R1", "R2", "R3")
    ),
    Result(
        "two-runs",
        "Theorem",
        "Two runs bound every material",
        ("A1", "A2", "B1", "B2", "B3", "G1", "G2"),
        standing="new",
    ),
    Result(
        "two-runs-damage",
        "Corollary",
        "Two runs and the damage",
        ("B4", "B5", "B6"),
        standing="new",
    ),
    Result(
        "exactly",
        "Theorem",
        "Which structures two runs bound",
        ("C1", "D3", "D4", "I2"),
        standing="new",
    ),
    Result(
        "slower",
        "Proposition",
        "A slower material can creep more",
        ("D1", "D2", "E1"),
        standing="new",
    ),
    Result("fibres", "Proposition", "Three fibres", ("E2", "E3"), standing="new"),
    Result("one-run", "Theorem", "One run bounds every material", ("J1",), standing="new"),
    Result(
        "any-element",
        "Corollary",
        "Every mesh, element and supported model",
        ("K5", "K9"),
        standing="new",
    ),
    Result(
        "damage",
        "Theorem",
        "One run bounds the damage of every material",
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
        "How the gap is computed",
        ("K3", "K6", "K7", "K4", "K4a", "K8", "J2", "J3", "J5", "J6", "J7"),
    ),
    Result("weak-form", "Proposition", "From equilibrium to the weak form", ("N1", "N5")),
    Result(
        "body",
        "Theorem",
        "One run bounds every material, without a mesh",
        ("N2", "N3", "N7"),
        standing="new",
    ),
    Result(
        "weak-damage",
        "Corollary",
        "The weak form of creep damage and its bound",
        ("N4", "N6"),
        standing="new",
    ),
    Result(
        "yield",
        "Theorem",
        "The bound covers metal that yields and hardens",
        ("P1", "P2", "P3", "P3a", "P4", "P5", "P6", "P7", "P8", "P9"),
        standing="new",
    ),
    Result(
        "steady",
        "Theorem",
        "Any balanced stress bounds the damage under a steady load",
        ("Q1", "Q5", "Q6"),
        standing="new",
    ),
    Result(
        "locked-in",
        "Theorem",
        "A locked-in stress can only spend what it stores",
        ("Q2", "Q3", "Q7", "Q8"),
        standing="new",
    ),
    Result(
        "faster",
        "Proposition",
        "One longer run serves for every factor on the creep rate",
        ("Q4", "Q9", "R4"),
    ),
    Result(
        "tube",
        "Proposition",
        "A thick tube under pressure",
        ("H1", "H2", "H3", "H4", "H5", "H6", "H7"),
    ),
    Result("life", "Corollary", "What a life claim and a test can say", ("F1", "F2", "F3")),
    Result("held", "Proposition", "A bar held at a fixed length", ("L1", "L2", "L3", "L4")),
    Result("layer", "Proposition", "What a layer does to a wall", ("O1", "O2", "O3", "O4")),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
