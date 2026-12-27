"""Regions of the boiler tube with a branch, over which a mean of the creep damage is taken. A mean
over a region stays the same when the mesh gets finer, and the value at a point need not."""

from __future__ import annotations

import numpy as np

from .calculix import Model

FLANK = np.array([17.1, 19.1, 0.0])
"""Where the elastic stress of the carburised layer is highest, in mm."""

FLANK_REACH = 4.0  # mm


def in_layer(model: Model) -> np.ndarray:
    """Whether each integration point is in the carburised layer."""
    return model.solid.at_points(model.element_set("LAYER")).astype(bool)


def mean_over(model: Model, centre: np.ndarray, reach: float, layer: bool) -> np.ndarray:
    """The weights of a mean over the layer or the metal around this place, which fall smoothly to
    zero at the distance `reach`."""
    away = np.linalg.norm(model.solid.points - centre, axis=1) / reach
    return model.solid.mean(np.maximum(1 - away**2, 0) ** 2 * (in_layer(model) == layer))
