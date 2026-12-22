"""Time integration shared by the dwell models. It hides the choice of solver, its tolerances
and the times at which a history is sampled."""

from __future__ import annotations

from collections.abc import Callable, Sequence

import numpy as np
from scipy.integrate import solve_ivp

# Creep problems are stiff at the start of a dwell (primary creep, and relaxation with a
# stress exponent near 10) and smooth later. LSODA switches between a stiff and a non-stiff
# method as the solution demands. The tolerances are far tighter than any result needs, so
# that small differences between two dwells (a few parts in a thousand) are not noise.
_METHOD = "LSODA"
_RELATIVE_TOLERANCE = 1e-10
_ABSOLUTE_TOLERANCE = 1e-15

# A history is sampled at time zero and then at evenly spaced logarithms of time, because a
# dwell changes fastest in its first instants: twenty samples per decade over nine decades.
_SAMPLES_PER_DECADE = 20
_DECADES = 9


def integrate(
    rates: Callable[[np.ndarray], Sequence[float]],
    initial_state: Sequence[float],
    hours: float,
) -> tuple[np.ndarray, np.ndarray]:
    """Solve d(state)/dt = rates(state) from time 0 to `hours`.

    Returns `(times, states)`. `times` runs from 0 to `hours` and is dense enough to plot
    against a linear or a logarithmic time axis; `states[i]` is the state at `times[i]`.
    """
    if hours <= 0.0:
        raise ValueError(f"dwell length must be positive, got {hours} hours")
    times = np.concatenate(
        ([0.0], np.geomspace(hours * 10.0**-_DECADES, hours, _SAMPLES_PER_DECADE * _DECADES + 1))
    )
    times[-1] = hours  # geomspace can miss its end point by a rounding error
    solution = solve_ivp(
        lambda _time, state: rates(state),
        (0.0, hours),
        initial_state,
        method=_METHOD,
        t_eval=times,
        rtol=_RELATIVE_TOLERANCE,
        atol=_ABSOLUTE_TOLERANCE,
    )
    if not solution.success:
        raise RuntimeError(f"time integration failed: {solution.message}")
    return solution.t, solution.y.T
