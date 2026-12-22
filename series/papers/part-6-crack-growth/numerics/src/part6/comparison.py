"""The 23 published interrupted tests on carburised 316H against the growth law.

Tests: Eaton-McKay et al. (2022), as tabulated in `part2.precarburised_tests`. The paper gives an
average of 48 cracks for each specimen over 20 mm of examined gauge length. It does not say
whether both edges of the section are counted, so the mean spacing is between 20/48 and 40/48 mm.
"""

import math
from typing import NamedTuple

import numpy as np
from numpy.typing import NDArray

from part2 import precarburised_tests

from .growth import COMMON_LAW, Zone, depth_after, load_bound

Array = NDArray[np.float64]

SPACINGS = (20 / 48, 40 / 48)  # mm
CREEP_EXPONENT = 9.82  # of the as-received High Mn cast, from Part II
STRESS_RATIO = 22 ** (1 / CREEP_EXPONENT)  # layer over bulk at one creep rate, from Part II
LAYER_DUCTILITY = 0.01  # the thesis behind Part II
BULK_DUCTILITY = 0.21  # as-received 316H at 550 °C, Zhou et al. (2020)
FIRST_DEPTH = 0.02  # mm, a starting crack
LIKELIHOOD_95 = 3.84  # chi-squared, one degree of freedom


class Tests(NamedTuple):
    condition: NDArray[np.int_]
    thick: NDArray[np.bool_]  # layers of about 0.14 mm; the others are 0.03 and 0.07 mm
    layer: Array
    stress: Array
    strain: Array  # fraction
    hours: Array
    deepest: Array
    mean: Array


def tests() -> Tests:
    rows = [(i, c, x) for i, c in enumerate(precarburised_tests.SECTIONED) for x in c.tests]
    layer = np.array([c.carburised_depth for _, c, _ in rows])
    return Tests(
        np.array([i for i, _, _ in rows]),
        layer > 0.1,
        layer,
        np.array([x.stress for *_, x in rows]),
        np.array([x.creep_strain / 100 for *_, x in rows]),
        np.array([x.hours for *_, x in rows]),
        np.array([x.deepest_crack for *_, x in rows]),
        np.array([x.mean_crack for *_, x in rows]),
    )


def loads(data: Tests, q: float = COMMON_LAW.exponent) -> Array:
    """Growth load of each test at steady stress. Steady creep is assumed, which is the most
    that the measured strain and time allow (W1)."""
    return np.array(
        [
            load_bound(s * e, h, q)
            for s, e, h in zip(data.stress, data.strain, data.hours, strict=True)
        ]
    )


def _residual(columns: Array, y: Array) -> tuple[float, Array, Array]:
    beta = np.linalg.lstsq(columns, y, rcond=None)[0]
    left = y - columns @ beta
    freedom = len(y) - columns.shape[1]
    covariance = np.linalg.inv(columns.T @ columns) * (left @ left) / freedom
    return float(left @ left), beta, np.sqrt(np.diag(covariance))


def fitted_exponent(depth: Array, data: Tests) -> dict[str, float]:
    """The growth exponent q for which depth is best a power of the growth load, with a level of
    its own for each condition, and its 95 % interval by likelihood. No ductility, no growth
    coefficient and no driving length is assumed."""
    levels, y = np.eye(4)[data.condition], np.log(depth)
    grid = np.linspace(0.5, 1.2, 701)
    misfit = np.array(
        [_residual(np.column_stack([levels, np.log(loads(data, q))]), y)[0] for q in grid]
    )
    likely = grid[len(y) * np.log(misfit / misfit.min()) < LIKELIHOOD_95]
    strain_only = _residual(np.column_stack([levels, np.log(data.strain)]), y)[0]
    return {
        "q": float(grid[misfit.argmin()]),
        "low": float(likely.min()),
        "high": float(likely.max()),
        "strain_only": float(len(y) * np.log(strain_only / misfit.min())),
    }


def power_of_load(depth: Array, data: Tests) -> dict[str, float]:
    """The power of the growth load that the depth follows, for thick and for thin layers."""
    x = np.log(loads(data))
    columns = np.column_stack([np.eye(4)[data.condition], x * data.thick, x * ~data.thick])
    _, beta, error = _residual(columns, np.log(depth))
    return {"thick": beta[4], "thick_error": error[4], "thin": beta[5], "thin_error": error[5]}


def predict(
    data: Tests, spacing: float, layer: float = LAYER_DUCTILITY, bulk: float = BULK_DUCTILITY
) -> Array:
    """Depth of the cracks in each test from the growth law alone, in mm. Nothing is fitted."""
    return np.array(
        [
            depth_after(
                load,
                FIRST_DEPTH,
                [Zone(edge, layer, STRESS_RATIO), Zone(math.inf, bulk)],
                CREEP_EXPONENT,
                spacing,
            )
            for load, edge in zip(loads(data), data.layer, strict=True)
        ]
    )


def against(prediction: Array, depth: Array) -> dict[str, float]:
    ratio = prediction / depth
    return {
        "mean": float(np.exp(np.log(ratio).mean())),
        "scatter": float(np.exp(np.log(ratio).std())),
        "least": float(ratio.min()),
        "most": float(ratio.max()),
    }
