"""Numerical models of creep relaxation, elastic follow-up and creep damage. They put numbers
on the machine-checked statements in `lean/Part1` and test the cases those do not cover.

Where each kind of knowledge lives:

    materials    how a material creeps, how much creep strain it can take, how stiff it is
    type_316h    published values for Type 316H steel, each with its source
    dwell        one dwell at one point, the structure reduced to a follow-up factor (R5)
    master_curve dwell damage in closed form, and a bound that needs no creep coefficient
    constraint   the same when a mean stress is held in place while the stress relaxes
    structures   geometry: structures in which the follow-up comes out of the dimensions

Units: stress in MPa, time in hours, strain as a fraction, temperature in °C, length in mm.
"""

from ._integrate import integrate
from .constraint import (
    ConstrainedDuctility,
    constrained_master_curve,
    constrained_reference_damage,
    constraint_ratio,
    critical_constraint,
    monotone_constraint,
    triaxiality_sensitivity,
    turning_points,
)
from .dwell import DwellHistory, simulate_dwell
from .master_curve import (
    damage_bound,
    longest_useful_dwell,
    master_curve,
    reference_damage,
    worst_relaxation_ratio,
)
from .materials import NO_CREEP, CreepLaw, Ductility, Material, effective_modulus
from .structures import Segment, SeriesBar

__all__ = [
    "NO_CREEP",
    "ConstrainedDuctility",
    "CreepLaw",
    "Ductility",
    "DwellHistory",
    "Material",
    "Segment",
    "SeriesBar",
    "constrained_master_curve",
    "constrained_reference_damage",
    "constraint_ratio",
    "critical_constraint",
    "damage_bound",
    "effective_modulus",
    "integrate",
    "longest_useful_dwell",
    "master_curve",
    "monotone_constraint",
    "reference_damage",
    "simulate_dwell",
    "triaxiality_sensitivity",
    "turning_points",
    "worst_relaxation_ratio",
]
