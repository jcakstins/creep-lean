"""Growth load of one relaxation dwell: exact, and bounded without a creep law (W2 to W8).

Every growth load here is divided by `(start stress² / modulus)^q · hours^(1−q)`.
"""

import numpy as np

from part1.master_curve import master_curve, worst_relaxation_ratio
from part1.materials import Ductility


def any_law(follow_up: float, q: float) -> float:
    """The bound for any creep law, with a steady crack-tip field (W3)."""
    return (follow_up / 2) ** q


def transient(n: float, q: float) -> float:
    """What the transient after an elastic start adds at most (W4)."""
    return 1 / ((1 - q) * (n + 1) ** q)


def norton(relaxation: np.ndarray, n: float, follow_up: float, q: float) -> np.ndarray:
    """The exact value for Norton creep that relaxes to `relaxation` times the start stress (W8)."""
    m = q + 1 - n * (1 - q)
    drop = (relaxation ** (1 - n) - 1) / (n - 1)
    return follow_up**q * drop ** (q - 1) * (1 - relaxation**m) / m


def norton_worst(n: float, follow_up: float, q: float) -> tuple[float, float]:
    """The worst relaxation ratio for Norton creep, and the value there (W7)."""
    as_ductility = Ductility(1.0, 1 - q, q)  # Part I's damage bound with these exponents
    ratio = worst_relaxation_ratio(n, as_ductility)
    return ratio, follow_up**q * master_curve(ratio, n, as_ductility)
