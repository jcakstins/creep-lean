"""The paper's numbered results, declared once in the order they appear."""

from __future__ import annotations

import paperkit
from paperkit import Result

# "new" marks what was not found in the sources read; "setting" what is known, or follows from it in
# a few lines.
DECLARED = (
    Result("cast", "Proposition", "Damage of a cast from one reference solution", ("G1",)),
    Result("slowing", "Lemma", "Damage rate that does not increase", ("G2",)),
    Result("between", "Theorem", "Damage ratio of two casts", ("G3",), standing="new"),
    Result("weights", "Proposition", "Weights of life and ductility", ("G4",), standing="new"),
    Result(
        "variance",
        "Theorem",
        "Bound on the variance of the logarithm of the damage",
        ("G5",),
        standing="new",
    ),
    Result(
        "power",
        "Proposition",
        "Variance for damage proportional to a power of time",
        ("G7",),
        standing="new",
    ),
    Result("level", "Proposition", "Load level and redistribution time", ("G8",)),
    Result("strength", "Proposition", "Equivalent forms of the single-strength model", ("H1",)),
    Result("testscatter", "Proposition", "Scatter of creep tests", ("H2",)),
    Result(
        "worst", "Proposition", "Sensitivity of the damage to strength", ("H4",), standing="new"
    ),
    Result(
        "scatter", "Theorem", "Scatter of the damage in a component", ("H3", "H6"), standing="new"
    ),
    Result(
        "heldbar",
        "Theorem",
        "Bar held at constant strain",
        ("H7",),
        standing="new",
    ),
    Result(
        "failure",
        "Theorem",
        "Failure probability from two limits of strength",
        ("H5",),
        standing="new",
    ),
    Result("next", "Proposition", "Rank of an untested cast", ("A1", "A2", "A3")),
    Result("confidence", "Proposition", "Share of the population", ("B1",)),
    Result("norule", "Proposition", "Best possible probability level", ("B2",)),
    Result("untested", "Theorem", "Components of an untested cast", ("G6",), standing="new"),
    Result(
        "component",
        "Theorem",
        "Components of untested casts within a band of creep laws",
        ("C1", "C2", "C3", "C5"),
        standing="new",
    ),
    Result(
        "unpaired",
        "Corollary",
        "Creep rate and ductility measured on different casts",
        ("C4",),
        standing="new",
    ),
    Result(
        "anylink",
        "Theorem",
        "Failure probability for an unknown dependence",
        ("E1", "D1", "D2"),
        standing="new",
    ),
    Result(
        "correlation",
        "Proposition",
        "Rank correlations compatible with the bound",
        ("D3",),
        standing="new",
    ),
    Result("normal", "Proposition", "Lognormal creep strain and ductility", ("F1", "F2")),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
