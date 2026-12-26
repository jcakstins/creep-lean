"""The two runs of a tube with real units, from a band fitted to tests (`lean/Part7/Tube.lean`)."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from scipy.spatial import Delaunay

from .runs import history
from .structure import Structure, tube
from .tube_tests import Tubes

MODULUS = 150e3
"""Young's modulus in MPa. The reports give none for the test temperatures, so this is a round value
for such alloys. It sets only the short time in which the stresses settle; a test shows that the
results do not depend on it."""


@dataclass(frozen=True)
class CreepBand:
    """The creep rate per hour is `exp(log_rate - activation / T) * stress**exponent` times a factor
    between `low` and `high`, with the stress in MPa and the temperature `T` in K."""

    log_rate: float
    exponent: float
    activation: float
    low: float
    high: float

    def mean(self, temperature: np.ndarray, stress: np.ndarray) -> np.ndarray:
        return np.exp(self.log_rate - self.activation / temperature) * stress**self.exponent


def fit_band(temperature: np.ndarray, stress: np.ndarray, rate: np.ndarray) -> CreepBand:
    """The least-squares fit to the logarithm of the rates, and the factors that take in every one
    of the tests."""
    terms = np.column_stack([np.ones(len(rate)), np.log(stress), -1 / temperature])
    (log_rate, exponent, activation), *_ = np.linalg.lstsq(terms, np.log(rate), rcond=None)
    band = CreepBand(log_rate, exponent, activation, 1, 1)
    scatter = rate / band.mean(temperature, stress)
    return CreepBand(log_rate, exponent, activation, scatter.min(), scatter.max())


def bore_stress(tubes: Tubes, exponent: float) -> np.ndarray:
    """The equivalent stress at the bore in the steady state (`H6`), in MPa."""
    power = tubes.ratio ** (2 / exponent)
    return np.sqrt(3) / exponent * tubes.pressure * power / (power - 1)


def steady_stress(ratio: float, exponent: float, radius: np.ndarray) -> tuple[np.ndarray, ...]:
    """The hoop, axial and radial stress over the pressure at each `radius`, which is over that of
    the bore, in steady creep. Their equivalent stress at the bore is `bore_stress`. The exponent 1
    gives the hoop and radial stress of an elastic tube."""
    scaled = (ratio / radius) ** (2 / exponent)
    size = 1 / (ratio ** (2 / exponent) - 1)
    radial = -size * (scaled - 1)
    hoop = radial + 2 / exponent * size * scaled
    return hoop, (hoop + radial) / 2, radial


def fit_band_to_tubes(tubes: Tubes) -> CreepBand:
    """The band of a set of tube tests. The bore stress depends on the exponent, so the fit is
    repeated until the exponent stands still."""
    rate, exponent = tubes.bore_strain / tubes.life, 4.0
    for _ in range(200):
        band = fit_band(tubes.temperature, bore_stress(tubes, exponent), rate)
        if abs(band.exponent - exponent) < 1e-12:
            return band
        exponent = band.exponent
    raise RuntimeError("the exponent did not settle")


def wall(ratio: float, rings: int = 6) -> Structure:
    """A tube with bore radius 1, its rings at the points of Gauss' rule through the wall."""
    points, weights = np.polynomial.legendre.leggauss(rings)
    half = (ratio - 1) / 2
    return tube(1 + half * (points + 1), half * weights)


def bore_strain(
    tubes: Tubes, index: int, band: CreepBand, factor: float, modulus: float = MODULUS
) -> float:
    """The equivalent creep strain at the bore of one tube at the end of its test, in the run with
    `factor` times the mean creep rate, from the first loading on."""
    structure = wall(tubes.ratio[index])
    # stresses are hoop less radial stress in MPa, creep strains hoop strains times 4 E / 3
    stiffness, life = 4 * modulus / 3, tubes.life[index]
    speed = factor * band.mean(tubes.temperature[index], 1.0) * life * stiffness

    def rate(stress: np.ndarray, _time: float, _creep: np.ndarray) -> np.ndarray:
        equivalent = np.sqrt(3) / 2 * np.abs(stress)
        return speed * np.sqrt(3) / 2 * equivalent**band.exponent * np.sign(stress)

    load = np.array([tubes.pressure[index]])
    creep = history(structure, lambda _t: load, rate, np.array([0.0, 1.0]))[-1]
    # the strain of the tube has the shape 1 / r**2; at the bore its creep part is the total strain
    # less the elastic part, which the strain of every ring gives
    stress = structure.elastic_stress(load) + structure.coupling @ creep
    total = float(np.mean((stress + creep) / structure.modes[:, 0]))
    elastic = _bore_elastic(structure, stress)
    return 2 / np.sqrt(3) * (total - elastic) / stiffness


def _bore_elastic(structure: Structure, stress: np.ndarray) -> float:
    """The stress at the bore, continued from the rings by the polynomial through them."""
    radius = structure.modes[:, 0] ** -0.5
    return float(np.polyval(np.polyfit(radius - 1, stress, len(radius) - 1), 0.0))


def among(tubes: Tubes, stress: np.ndarray, temperature: np.ndarray, tested: np.ndarray):
    """Whether each tube, with the given bore stress, lies among the tests (`temperature`,
    `tested`): inside their convex hull, in inverse temperature and the logarithm of stress."""
    hull = Delaunay(np.column_stack([1000 / temperature, np.log(tested)]))
    return hull.find_simplex(np.column_stack([1000 / tubes.temperature, np.log(stress)])) >= 0
