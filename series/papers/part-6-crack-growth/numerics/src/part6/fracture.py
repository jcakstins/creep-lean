"""Fracture at the end of growth: the failure assessment diagram, and a stronger surface layer.

The diagram and the stress intensity factors for tubes are those of the SINTAP/FITNET procedure,
as given in the workbook of Zerbst, Schödel, Webster and Ainsworth (2007). Stresses are in MPa,
lengths in mm and stress intensity factors in MPa·√m.
"""

import math
from collections.abc import Callable
from functools import cache

import numpy as np
from numpy.typing import NDArray
from scipy.integrate import quad
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq

from part6.crack_fe import Crack, solve

Array = NDArray[np.float64]
Factor = Callable[[float], float]  # K over stress·√(π·depth), against the depth over the wall

DYNAMIC_FACTOR = 1.5  # for a crack that runs through a brittle zone, workbook Section 6.9.3

# Workbook Table 5.1: deepest point of a surface crack in a tube with radius over wall of 10 and
# depth over half length of 0.2. The columns multiply the terms 1, u, u² and u³ of the stress,
# where u is the distance from the surface over the depth of the crack.
TUBE = {
    0.0: (1.053, 0.606, 0.443, 0.357),
    0.2: (1.062, 0.641, 0.489, 0.417),
    0.5: (1.359, 0.746, 0.544, 0.440),
    0.8: (1.783, 0.914, 0.639, 0.504),
}


def assessment_curve(load_ratio: float, modulus: float, proof_stress: float) -> float:
    """The largest K over toughness at a load ratio up to 1: Option 1B, workbook eqs. 6.25, 6.26."""
    mu = min(0.001 * modulus / proof_stress, 0.6)
    return (1 + load_ratio**2 / 2) ** -0.5 * (0.3 + 0.7 * math.exp(-mu * load_ratio**6))


def tube_factor(depth_over_wall: float) -> float:
    """K over stress·√(π·depth) under uniform stress, between the values of the table."""
    return float(np.interp(depth_over_wall, list(TUBE), [row[0] for row in TUBE.values()]))


def held_round(radius: float, poisson: float = 0.3) -> float:
    """A crack round a tube turns the wall as in a strip held straight at this distance (statement
    F13a). The mean radius and the distance are in units of the wall."""
    return math.sqrt(radius) / (3 * (1 - poisson**2)) ** 0.25


def held_along(radius: float) -> float:
    """The same for a crack along the whole tube (statement F14a)."""
    return math.pi * radius / 3


def long_crack(depth_over_wall: float, held: float) -> float:
    """K over stress·√(π·depth) of an edge crack in a strip that is held straight at the distance
    `held`, by finite elements for a linear material."""
    found = solve(Crack(1.0, held / depth_over_wall, 1 / depth_over_wall, free_back=True))
    return math.sqrt(found.driving_force / math.pi) / found.mean_stress


@cache
def long_factor(held: float) -> Factor:
    """The factor of a long crack, as a smooth curve through computed depths up to 0.8."""
    depths = np.linspace(0.05, 0.8, 16)
    curve = CubicSpline(depths, [long_crack(float(x), held) for x in depths])
    return lambda depth_over_wall: float(curve(depth_over_wall))


def greatest(factor: Factor) -> tuple[float, float]:
    """The greatest value of Y(x)·(1 - x)·√x up to 0.8 of the wall, and its depth (F10)."""
    depths = np.linspace(0.05, 0.8, 3001)
    return max((factor(float(x)) * (1 - x) * math.sqrt(x), float(x)) for x in depths)


def falling_stress(depth_over_wall: float) -> list[float]:
    """K of the extra stresses 1 - u, (1 - u)² and (1 - u)³ over K of their means. Statement F1
    says that none is above 1 if the weight of the stress rises from the mouth to the tip."""
    f0, f1, f2, f3 = TUBE[depth_over_wall]
    return [
        2 * (f0 - f1) / f0,
        3 * (f0 - 2 * f1 + f2) / f0,
        4 * (f0 - 3 * f1 + 3 * f2 - f3) / f0,
    ]


def strip_factors(depth_over_wall: float) -> tuple[float, float]:
    """K over stress·√(π·depth) of an edge crack in a strip that is free to bend: under tension, and
    under bending with the stress of the surface. The polynomials of the handbook of Tada, Paris and
    Irwin, which it gives for depths up to 0.6 of the wall."""
    x = depth_over_wall
    tension = 1.122 - 0.231 * x + 10.55 * x**2 - 21.72 * x**3 + 30.39 * x**4
    bending = 1.122 - 1.40 * x + 7.33 * x**2 - 13.08 * x**3 + 14.0 * x**4
    return tension, bending


def falling_stress_when_held(depth_over_wall: float, held: float = math.inf) -> float:
    """K of the extra stress 1 - u over K of its mean, as in `falling_stress`, for a long crack in a
    strip that is held straight at the distance `held`. An estimate for depths up to 0.6: the crack
    lets the strip turn, and the length up to `held` turns it back.

    On the whole wall the stress 1 - u is a tension of 1 - 1/(2x) and a bending of 1/(2x)."""
    x = depth_over_wall
    tension, bending = strip_factors(x)

    def turn(load: int) -> float:
        def share(z: float) -> float:
            return 36 * math.pi * z * strip_factors(z)[load] * strip_factors(z)[1]

        return quad(share, 0, x)[0]

    give = turn(1) + 12 * held
    extra = 1 / (2 * x)
    of_tension = tension - turn(0) / give * bending
    of_bending = bending - turn(1) / give * bending
    return 2 * ((1 - extra) * of_tension + extra * of_bending) / of_tension


def _edge_equations(nodes: int) -> tuple[Array, Array, Array]:
    """The singular integral equation for the opening of an edge crack in a half-plane, by
    Gauss-Chebyshev quadrature: the matrix, the depths of the load and the angles of the nodes."""
    angle = (2 * np.arange(1, nodes + 1) - 1) * np.pi / (4 * nodes)
    t, x = np.meshgrid(np.cos(angle), np.cos(np.arange(1, nodes + 1) * np.pi / (2 * nodes)))
    image = -1 / (t + x) + 6 * x / (t + x) ** 2 - 4 * x**2 / (t + x) ** 3
    matrix = np.pi / (2 * nodes) * (1 / (t - x) + image)
    matrix[-1] = 0.0
    matrix[-1, -1] = 1.0  # no singularity at the mouth
    return matrix, x[:, 0], angle


def _edge_crack(loaded: float, nodes: int) -> float:
    """K over stress·√(π·depth) of an edge crack in a half-plane, with the stress on the part of
    its depth nearest the surface only."""
    matrix, depth, angle = _edge_equations(nodes)
    stress = np.where(depth < loaded, np.pi, 0.0)
    stress[-1] = 0.0
    opening = np.linalg.solve(matrix, stress)
    return float(np.polyfit(angle[:6] ** 2, opening[:6], 2)[-1])


def edge_weight(nodes: int = 300) -> tuple[Array, Array]:
    """The weight of the stress in K of an edge crack over its mean, against depth over the depth
    of the crack: what each point of the load gives, from the transposed equations."""
    matrix, depth, angle = _edge_equations(nodes)
    tip = np.zeros(nodes)
    tip[:6] = np.linalg.pinv(np.vander(angle[:6] ** 2, 3))[-1]  # K from the opening near the tip
    parts = np.linalg.solve(matrix.T, tip)[:-1]
    width = np.pi / (2 * nodes) * np.sin(np.arange(1, nodes) * np.pi / (2 * nodes))
    x, weight = depth[-2::-1], (parts / width / parts.sum())[::-1]
    return x[x < 0.99], weight[x < 0.99]  # nearer the tip the fit for K shows in the weight


@cache
def layer_share(layer_over_depth: float) -> float:
    """K from a stress on the layer only, over K from the same stress on the whole crack."""
    if layer_over_depth >= 1:
        return 1.0
    return _edge_crack(layer_over_depth, 600) / _edge_crack(2.0, 600)


def layer_delta(strength: float, layer: float) -> float:
    """The length δ of a crossed layer with `strength` times the bulk stress (statement F2a, with
    V = 1). The stress intensity factor is at most 1 + δ/a times that of the bulk stress alone. A
    crack with this factor has the depth (a + δ)²/a, which is more than a + 2δ."""
    return (strength - 1) * layer


def toughness_needed(
    depth: float,
    wall: float,
    stress: float,
    modulus: float,
    proof: float,
    extra: float = 0.0,
    factor: Factor = tube_factor,
) -> float:
    """The toughness for which the point of a crack in a tube lies on the assessment curve. The
    limit load is that of the ligament. `extra` is the length δ of a strong layer."""
    ratio = stress / (proof * (1 - depth / wall))
    root = math.sqrt(math.pi * depth * 1e-3)
    intensity = factor(depth / wall) * stress * root * (1 + extra / depth)
    return intensity / assessment_curve(ratio, modulus, proof)


def toughness_for_collapse(
    wall: float, modulus: float, proof: float, extra: float = 0.0, factor: Factor = tube_factor
) -> float:
    """The toughness above which the ligament collapses first, whatever the stress. The worst
    stress for a given depth is the one at which the ligament yields. Depths run from the larger of
    the length δ and a tenth of the wall to 0.8 of the wall, the end of the table."""
    depths = np.linspace(max(extra, 0.1 * wall), 0.8 * wall, 701)
    return max(
        toughness_needed(
            float(a), wall, proof * (1 - float(a) / wall), modulus, proof, extra, factor
        )
        for a in depths
    )


def toughness_from_j(j: float, modulus: float, poisson: float = 0.3) -> float:
    """The toughness in MPa·√m from the J integral in kJ/m² at which tearing starts."""
    return math.sqrt(modulus * j * 1e-3 / (1 - poisson**2))


def wall_for_collapse(
    toughness: float, modulus: float, proof: float, extra: float = 0.0, factor: Factor = tube_factor
) -> float:
    """The greatest wall in which the ligament collapses before fracture, whatever the stress."""

    def excess(wall: float) -> float:
        return toughness_for_collapse(wall, modulus, proof, extra, factor) - toughness

    guess = 10 * (toughness / toughness_for_collapse(10.0, modulus, proof, 0.0, factor)) ** 2
    return guess if extra == 0 else float(brentq(excess, 2 * extra, guess, xtol=1e-6))


def critical_depth(
    wall: float, stress: float, toughness: float, modulus: float, proof: float
) -> float:
    """The depth at which a crack in a tube fractures or, if that comes first, its ligament
    collapses. No layer."""
    collapse = wall * (1 - stress / proof)

    def excess(depth: float) -> float:
        return toughness_needed(depth, wall, stress, modulus, proof) - toughness

    end = collapse * (1 - 1e-12)
    return collapse if excess(end) <= 0 else float(brentq(excess, 1e-9 * wall, end))


def toughness_for_arrest(layer: float, layer_stress: float, factor: float = 1.1215) -> float:
    """The arrest toughness of the bulk that stops a crack which runs through the layer, at the
    edge of the layer (statement F5). The crack is long along the surface."""
    root = math.sqrt(math.pi * layer * 1e-3)
    return DYNAMIC_FACTOR * factor * layer_stress * root
