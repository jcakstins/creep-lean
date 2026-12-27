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

from .growth import COMMON_LAW, Zone, depth_after, load_bound, load_per_ductility

Array = NDArray[np.float64]

SPACINGS = (20 / 48, 40 / 48)  # mm
CREEP_EXPONENT = 9.82  # of the as-received High Mn cast, from Part II
SLOWER = 22  # how much slower the layer creeps than the bulk at one stress, from Part II
STRESS_RATIO = SLOWER ** (1 / CREEP_EXPONENT)  # layer over bulk at one creep rate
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


def straight_line(depth: Array, load: Array) -> dict[str, float]:
    """The straight line of depth against growth load, with the standard errors. Its start is
    the depth at no growth load."""
    misfit, beta, error = _residual(np.column_stack([np.ones_like(load), load]), depth)
    curved = np.column_stack([np.ones_like(load), load, load**2])
    _, beta2, error2 = _residual(curved, depth)
    return {
        "start": float(beta[0]),
        "start_error": float(error[0]),
        "slope": float(beta[1]),
        "slope_error": float(error[1]),
        "curvature_over_error": float(beta2[2] / error2[2]),
        "misfit": float(np.sqrt(misfit / (len(depth) - 2))),
    }


def predict(
    data: Tests,
    spacing: float,
    layer: float = LAYER_DUCTILITY,
    bulk: float = BULK_DUCTILITY,
    start: float = FIRST_DEPTH,
) -> Array:
    """Depth of the cracks in each test from the growth law alone, in mm. Nothing is fitted."""
    return np.array(
        [
            depth_after(
                load,
                start,
                [Zone(edge, layer, STRESS_RATIO), Zone(math.inf, bulk)],
                CREEP_EXPONENT,
                spacing,
            )
            for load, edge in zip(loads(data), data.layer, strict=True)
        ]
    )


def past_layer(data: Tests) -> NDArray[np.bool_]:
    """The tests in which the deepest crack has gone through the layer."""
    return data.deepest > data.layer


def implied_ductility(data: Tests, spacing: float, layer: float = LAYER_DUCTILITY) -> Array:
    """The mean ductility of the bulk that each crack past the layer has crossed. It is the
    unknown of G9 here: the growth load and the depth are measured. In the layer the ductility
    counts divided by `STRESS_RATIO**q`, because the stress is higher there."""
    in_layer = layer / STRESS_RATIO**COMMON_LAW.exponent
    chosen = past_layer(data)
    return np.array(
        [
            (load - in_layer * load_per_ductility(FIRST_DEPTH, edge, CREEP_EXPONENT, spacing))
            / load_per_ductility(edge, depth, CREEP_EXPONENT, spacing)
            for load, edge, depth in zip(
                loads(data)[chosen], data.layer[chosen], data.deepest[chosen], strict=True
            )
        ]
    )


def trend(x: Array, y: Array) -> dict[str, float]:
    """The power of `x` that `y` follows best, with its standard error."""
    _, beta, error = _residual(np.column_stack([np.ones_like(x), np.log(x)]), np.log(y))
    return {"power": float(beta[1]), "error": float(error[1])}


def against(prediction: Array, depth: Array) -> dict[str, float]:
    ratio = prediction / depth
    return {
        "mean": float(np.exp(np.log(ratio).mean())),
        "scatter": float(np.exp(np.log(ratio).std())),
        "least": float(ratio.min()),
        "most": float(ratio.max()),
    }
