"""Models that more than one file of tests uses."""

from collections.abc import Callable

import numpy as np
import pytest

from part7.solid import Solid


def two_cubes(modulus: float, poisson: float) -> tuple[Solid, np.ndarray]:
    """Two cubes side by side that are pulled along x and stay together. The first has the modulus
    1 and Poisson's ratio 0.3. Also which elements are in the second."""
    corners = np.array([[x, y, z] for z in (0, 1) for y in (0, 1, 2) for x in (0, 1)], dtype=float)
    paths = ((1, 3), (3, 2), (2, 6), (6, 4), (4, 5), (5, 1))
    box = np.array([0, 1, 2, 3, 6, 7, 8, 9])  # the corners of the first cube
    cells = np.array([[box[0], box[a], box[b], box[7]] for a, b in paths])
    second = np.arange(12) >= 6
    held = [3 * np.flatnonzero(corners[:, axis] == 0) + axis for axis in range(3)]
    free = np.setdiff1d(np.arange(corners.size), np.concatenate(held))
    ratio, stiffness = np.where(second, poisson, 0.3), np.where(second, modulus, 1.0)
    return Solid(corners, np.concatenate([cells, cells + 2]), free, ratio, stiffness), second


@pytest.fixture
def layered_bar() -> Callable[[float, float], tuple[Solid, np.ndarray]]:
    return two_cubes
