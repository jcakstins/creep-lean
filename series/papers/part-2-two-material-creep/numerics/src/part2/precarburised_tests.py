"""Published creep tests on pre-carburised Type 316H steel at 550 °C.

Source: C. Eaton-Mckay, K. Yan, M. D. Callaghan and E. Jimenez-Melero, "Creep performance of
carburized 316H stainless steel at 550 °C", Journal of Nuclear Materials 558 (2022) 153329,
doi:10.1016/j.jnucmat.2021.153329, read in the authors' accepted manuscript. The values below
are its "High Mn" cast: minimum creep rates from its Table 4 (which also collects rates from
three earlier studies of the same cast), depths from its Table 2. Specimens were solid
cylinders of 7 mm diameter, tested in air.

The paper reports that specimens loaded to 318 MPa and above cracked in the carburised layer
on loading; those tests are left out here.
"""

from __future__ import annotations

from typing import NamedTuple

_PER_SECOND = 3600.0  # multiply a rate per second by this to get a rate per hour

SPECIMEN_DIAMETER = 7.0  # mm

# (stress in MPa, minimum creep rate per second), material as received from service
AS_RECEIVED = (
    (230.0, 1.4e-10),
    (240.0, 1.3e-10),
    (240.0, 1.6e-10),
    (260.0, 5.4e-10),
    (270.0, 6.9e-10),
    (280.0, 8.1e-10),
    (280.0, 6.2e-10),
    (300.0, 1.4e-9),
    (320.0, 3.7e-9),
    (320.0, 2.3e-9),
    (320.0, 2.7e-9),
    (320.0, 3.8e-9),
)


class Condition(NamedTuple):
    """One pre-conditioning treatment in simulated reactor gas, and the tests after it."""

    name: str
    carburised_depth: float  # mm: where the hardness is 1.2 times that of the bulk
    oxide_thickness: float  # mm
    bulk_hardness: float  # GPa, nano-indentation, away from the surface
    peak_hardness: float  # GPa, within the carburised layer
    tests: tuple[tuple[float, float], ...]  # (stress in MPa, minimum creep rate per second)
    # (stress in MPa, 0.2 % proof stress in MPa, plastic strain in % on loading at 550 °C)
    loading: tuple[tuple[float, float, float], ...] = ()

    @property
    def hardness_ratio(self) -> float:
        return self.peak_hardness / self.bulk_hardness


# The hardness multiple that defines the carburised depth (the paper's Section 2).
DEPTH_THRESHOLD = 1.2

CONDITIONS = (
    Condition(
        "3000 h at 600 °C",
        0.138,
        0.110,
        3.4,
        7.9,
        ((200.0, 1.7e-11), (220.0, 4.2e-11), (240.0, 8.2e-11), (275.0, 2.7e-10), (296.0, 6.9e-10)),
        (
            (220.0, 193.0, 0.20),
            (220.0, 203.0, 0.09),
            (240.0, 203.0, 0.26),
            (240.0, 214.0, 0.28),
            (260.0, 216.0, 0.49),
            (260.0, 220.0, 0.43),
        ),
    ),
    Condition(
        "8000 h at 550 °C",
        0.034,
        0.053,
        2.9,
        5.6,
        ((240.0, 6.3e-11),),
        ((240.0, 147.0, 0.55), (240.0, 201.0, 0.69), (240.0, 178.0, 1.76)),
    ),
)

# The paper's second cast, "Low Mn", pre-conditioned for 3000 h at 600 °C. It has one
# published minimum creep rate as received, at 280 MPa, so the rate as received at the stress
# of the carburised tests has to be extrapolated with the exponent of the other cast. Weak
# evidence, kept apart from the High Mn conditions for that reason.
LOW_MN_AS_RECEIVED = (280.0, 1.9e-8)
LOW_MN_CONDITION = Condition(
    "Low Mn, 3000 h at 600 °C", 0.144, 0.105, 3.6, 8.2, ((220.0, 2.3e-10), (220.0, 2.2e-10))
)

# At 550 °C, as received (the paper's Table 2): Young's modulus and 0.2 % proof stress in MPa
# of the High Mn cast. The carburised layer alone: proof stress, which the paper quotes from
# tests on hollowed specimens.
MODULUS_AS_RECEIVED = 146e3
PROOF_STRESS_AS_RECEIVED = 189.0
PROOF_STRESS_LAYER = 516.0


def layer_share(depth: float, diameter: float = SPECIMEN_DIAMETER) -> float:
    """Share of a solid round section taken by a surface layer of the given depth."""
    return 1.0 - (1.0 - 2.0 * depth / diameter) ** 2


def per_hour(rate_per_second: float) -> float:
    return rate_per_second * _PER_SECOND


class Interrupted(NamedTuple):
    """One creep test at 550 °C interrupted at a target creep strain and sectioned (the
    paper's table of cracking). Strains in %, time in hours, crack depths in mm."""

    stress: float  # MPa
    loading_plastic_strain: float
    creep_strain: float
    hours: float
    deepest_crack: float
    mean_crack: float
    crack_scatter: float  # standard deviation of the crack depths


class Sectioned(NamedTuple):
    """A cast and pre-conditioning treatment, with its interrupted and sectioned tests."""

    name: str
    carburised_depth: float  # mm
    hardness_ratio: float  # peak over bulk, nano-indentation
    tests: tuple[Interrupted, ...]


# Every interrupted test the paper tabulates with crack depths. Left out: one test still
# running at publication and one specimen loaded and unloaded without creep (no cracks).
SECTIONED = (
    Sectioned(
        "Low Mn, 8000 h at 550 °C",
        0.073,
        6.2 / 3.2,
        (
            Interrupted(220.0, 0.94, 0.50, 695.0, 0.059, 0.020, 0.008),
            Interrupted(220.0, 1.31, 0.75, 1345.0, 0.117, 0.035, 0.022),
            Interrupted(220.0, 1.20, 0.99, 3523.0, 0.136, 0.048, 0.034),
            Interrupted(220.0, 2.66, 0.50, 192.0, 0.054, 0.015, 0.012),
            Interrupted(240.0, 2.05, 0.75, 480.0, 0.055, 0.024, 0.013),
            Interrupted(240.0, 1.69, 0.99, 555.0, 0.159, 0.037, 0.021),
        ),
    ),
    Sectioned(
        "Low Mn, 3000 h at 600 °C",
        0.144,
        8.2 / 3.6,
        (
            Interrupted(220.0, 0.07, 0.50, 1388.0, 0.163, 0.079, 0.039),
            Interrupted(220.0, 0.12, 0.75, 2344.0, 0.199, 0.101, 0.047),
            Interrupted(220.0, 0.00, 1.00, 7990.0, 0.271, 0.136, 0.057),
            Interrupted(220.0, 0.02, 1.50, 13651.0, 0.268, 0.140, 0.063),
            Interrupted(240.0, 0.30, 0.75, 472.0, 0.201, 0.095, 0.036),
            Interrupted(240.0, 0.57, 1.01, 595.0, 0.226, 0.109, 0.045),
            Interrupted(240.0, 0.37, 1.50, 1674.0, 0.259, 0.121, 0.050),
            Interrupted(260.0, 0.75, 0.51, 39.0, 0.128, 0.070, 0.032),
        ),
    ),
    Sectioned(
        "High Mn, 8000 h at 550 °C",
        0.034,
        5.6 / 2.9,
        (
            Interrupted(240.0, 0.55, 0.50, 2826.0, 0.058, 0.020, 0.014),
            Interrupted(240.0, 0.69, 0.75, 10534.0, 0.061, 0.012, 0.010),
            Interrupted(240.0, 1.76, 1.00, 15721.0, 0.134, 0.043, 0.022),
        ),
    ),
    Sectioned(
        "High Mn, 3000 h at 600 °C",
        0.138,
        7.9 / 3.4,
        (
            Interrupted(200.0, 0.00, 0.19, 6077.0, 0.113, 0.045, 0.012),
            Interrupted(220.0, 0.20, 0.50, 2160.0, 0.179, 0.069, 0.044),
            Interrupted(220.0, 0.09, 0.76, 15643.0, 0.222, 0.082, 0.047),
            Interrupted(240.0, 0.26, 0.76, 1433.0, 0.200, 0.099, 0.048),
            Interrupted(240.0, 0.28, 1.50, 19118.0, 0.401, 0.146, 0.076),
            Interrupted(260.0, 0.49, 0.50, 44.0, 0.154, 0.053, 0.030),
        ),
    ),
)
