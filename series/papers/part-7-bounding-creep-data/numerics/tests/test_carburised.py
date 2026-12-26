"""Part VII: the creep damage of a carburised wall (statement M)."""

from collections.abc import Callable

import numpy as np
import pytest
from scipy.integrate import solve_ivp

from part7.carburised import Wall, homogeneous_rate

TIMES = 30000 * np.linspace(0, 1, 41) ** 3


def damage(wall: Wall, where: np.ndarray, speed: Callable[[float], np.ndarray]) -> float:
    """The damage by a second method, in MPa, mm and hours: at each time the strain is a straight
    line through the wall that balances the tension. `speed` is the creep rate over the measured
    one of the metal below the layer."""
    modulus = np.where(wall.in_layer, 205e3, 157e3)
    shapes = np.column_stack([np.ones(len(modulus)), wall.depth])[:, : 1 if wall.straight else 2]
    # the tension pulls at half the thickness
    load = wall.tension * np.array([1, wall.thickness / 2])[: shapes.shape[1]]
    stiff = (shapes.T * (wall.share * modulus)) @ shapes

    def stress(creep: np.ndarray) -> np.ndarray:
        held = shapes.T @ (wall.share * modulus * creep)
        return modulus * (shapes @ np.linalg.solve(stiff, load + held) - creep)

    def rates(time: float, state: np.ndarray) -> np.ndarray:
        now = stress(state[: len(modulus)])
        rate = speed(time) * 8.876e-35 * 3600 * np.abs(now) ** 9.18 * now
        return np.concatenate([rate, np.abs(rate)])

    start = np.zeros(2 * len(modulus))
    end = solve_ivp(rates, (0, TIMES[-1]), start, method="LSODA", rtol=1e-8, atol=1e-13).y[:, -1]
    crept = end[len(modulus) :] / np.where(wall.in_layer, 0.0075, 0.026)
    return float((wall.share * where) @ crept / (wall.share @ where))


@pytest.mark.parametrize("straight", [True, False], ids=["stays straight", "is free to bend"])
def test_the_damage_agrees_with_a_second_method(straight: bool):
    wall = Wall(200.0, straight=straight, slices=(3, 10))
    speeds = np.where(wall.in_layer, 1 / 22, np.linspace(0.5, 2, 13))
    ours = wall.damage(1.0 * wall.in_layer, TIMES)
    relative = speeds * np.where(wall.in_layer, 22, 1)
    other = damage(wall, wall.in_layer, lambda _: speeds)
    assert ours.value(ours.forward(np.tile(relative, (40, 1)))) == pytest.approx(other, rel=1e-3)


def test_a_wall_of_one_metal_creeps_at_the_rate_of_a_bar():
    # by hand, with logarithms: 10.18 * 2.380211 - 34.051783 + 3.556303 = -6.264932
    assert homogeneous_rate(240.0) == pytest.approx(10**-6.264932, rel=1e-5)


@pytest.mark.parametrize("part", ["layer", "far face"])
def test_no_layer_passes_the_bound(part: str):
    wall = Wall(200.0, straight=False, slices=(3, 10))
    where = 1.0 * (wall.in_layer if part == "layer" else wall.depth > 2.5)
    one = wall.damage(where, TIMES)
    bad = one.worst()
    bound = one.search(bad, one.recipe(bad), 200).bound
    layer = wall.in_layer

    def forms_in_service(time: float) -> np.ndarray:
        """Like the metal below at first, and the measured layer after 10,000 hours."""
        return np.where(layer, 2 * 44 ** -min(time / 10000, 1.0), 2.0)

    graded = np.where(layer, 1 / np.array([400.0, 60, 4] + [1] * 10), 2.0)
    found = [
        damage(wall, where, speed)
        for speed in (
            forms_in_service,
            lambda _: graded,
            lambda _: np.where(layer, 1 / 22, 2.0),
            lambda _: np.full(13, 2.0),
            lambda _: np.where(layer | (wall.depth < 1), 2.0, 0.5),
        )
    ]
    assert max(*found, bad.value) <= bound <= 1.06 * bad.value
