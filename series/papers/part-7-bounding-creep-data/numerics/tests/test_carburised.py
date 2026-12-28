"""Part VII: the creep damage of a carburised wall (statement M)."""

from collections.abc import Callable

import numpy as np
import pytest
from scipy.integrate import solve_ivp

from part7.carburised import (
    EXPONENT,
    LAYER,
    Wall,
    homogeneous_rate,
    layer_from_bulk_strain,
    temperature_difference,
)
from part7.carburised_bars import Bar, published_bars

TIMES = 30000 * np.linspace(0, 1, 41) ** 3


def damage(
    wall: Wall, where: np.ndarray, speed: Callable[[float], np.ndarray], hours: float = TIMES[-1]
) -> float:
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
    end = solve_ivp(rates, (0, hours), start, method="LSODA", rtol=1e-8, atol=1e-13).y[:, -1]
    crept = end[len(modulus) :] / np.where(wall.in_layer, 0.0075, 0.026)
    return float((wall.share * where) @ crept / (wall.share @ where))


@pytest.mark.parametrize("straight", [True, False], ids=["stays straight", "is free to bend"])
def test_the_damage_agrees_with_a_second_method(straight: bool):
    wall = Wall(200.0, straight=straight, slices=(3, 10))
    speeds = np.where(wall.in_layer, 1 / 22, np.linspace(0.5, 2, 13))
    ours = wall.damage(1.0 * wall.in_layer, TIMES)
    relative = speeds * np.where(wall.in_layer, 22, 1)
    other = damage(wall, wall.in_layer, lambda _: speeds)
    assert ours.value(*ours.forward(np.tile(relative, (40, 1)))) == pytest.approx(other, rel=1e-3)


def test_a_wall_of_one_metal_creeps_at_the_rate_of_a_bar():
    # by hand, with logarithms: 10.18 * 2.380211 - 34.051783 + 3.556303 = -6.264932
    assert homogeneous_rate(240.0) == pytest.approx(10**-6.264932, rel=1e-5)


@pytest.mark.parametrize("layer_speed", [2.0, 1 / 22], ids=["as fast as the bulk", "measured"])
@pytest.mark.parametrize(("tension", "hours"), [(100.0, 2.5e5), (200.0, 1e3), (160.0, 1e5)])
def test_the_damage_of_a_thin_layer_follows_from_the_total_strain_of_the_bulk(
    tension: float, hours: float, layer_speed: float
):
    """Section 10.5. The creep strain of the bulk over the ductility of the layer is too low if the
    layer creeps as fast as the bulk, and here it is not if the layer creeps as measured."""
    wall = Wall(tension, straight=True, thickness=LAYER / 0.0025, slices=(1, 1))
    speeds = np.where(wall.in_layer, layer_speed, 2.0)
    found = damage(wall, 1.0 * wall.in_layer, lambda _: speeds, hours) * 0.0075
    assert layer_from_bulk_strain(tension, hours, 2.0, layer_speed) == pytest.approx(
        found, rel=0.02
    )
    bulk = 2 * 8.876e-35 * 3600 * tension**10.18 * hours
    assert found > 1.1 * bulk if layer_speed == 2.0 else found < bulk


def test_a_temperature_difference_gives_the_thermal_stress():
    # slices of a plate with one strain in each direction, solved with Hooke's law as a matrix
    warm = 18e-6 * temperature_difference(50.0) * (np.arange(400) + 0.5) / 400
    stiff = np.linalg.inv(np.array([[1, -0.3], [-0.3, 1]]) / 157e3)
    held = np.linalg.solve(stiff, stiff @ np.full(2, warm.mean()))
    stress = stiff @ (held[:, None] - warm)
    assert stress[:, 0] == pytest.approx([50.0, 50.0], rel=5e-3)
    assert stress.mean() == pytest.approx(0, abs=1e-9)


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


LAYER_STRONGER = 22 ** (1 / 10.18)
"""How many times the stress of the metal the layer needs for the same creep rate."""


def steady_rate(wall: Wall) -> tuple[float, np.ndarray]:
    """The creep rate at the far face, over that of the metal alone, once the stresses hardly
    change, and the stresses then, over the tension."""
    one = wall.damage(np.ones_like(wall.depth), np.array([0, *np.logspace(2, 6, 40)]))
    run = one.forward(np.ones((40, len(wall.depth)))).creep
    last = (run[-1] - run[-2])[:, 0] / one.steps[-1]
    stress = (one.elastic[-1] + one.relax(run[-1]))[:, 0] * np.sqrt(wall.stiffness)
    depth, metal = wall.depth[~wall.in_layer], last[~wall.in_layer]
    return float(np.polyval(np.polyfit(depth, metal, 1), wall.thickness)), stress


@pytest.mark.parametrize("share", [1 / 6, 1 / 40])
def test_a_layer_protects_a_straight_wall_as_proved(share: float):
    found, _ = steady_rate(Wall(200.0, straight=True, thickness=0.25 / share))
    # statement O1
    assert found == pytest.approx((1 + share * (LAYER_STRONGER - 1)) ** -10.18, rel=1e-4)


def test_a_bar_gives_back_its_layer():
    share = 0.5
    rate, _ = steady_rate(Wall(200.0, straight=True, thickness=LAYER / share))
    bar = Bar("made up", share, 1 / rate, EXPONENT)
    assert bar.layer_amplification == pytest.approx(EXPONENT * (22 ** (1 / EXPONENT) - 1), rel=1e-3)


def test_the_published_bars_all_crept_more_slowly_with_a_layer():
    hollow, *solid = published_bars()
    assert hollow.share == pytest.approx(6.75 / 13)  # (49 - 42.25) / (49 - 36)
    assert [round(bar.share, 3) for bar in solid] == [0.077] * 5 + [0.019]
    assert min(bar.slower for bar in solid) > 1.7


def test_a_thin_layer_harms_a_wall_that_can_bend_as_proved():
    # statement O3: the creep rate at the far face grows by 2 n (m - 1) times the share
    changes = [
        steady_rate(Wall(200.0, straight=False, thickness=0.25 / share, slices=(2, 60)))[0] - 1
        for share in (0.004, 0.002)
    ]
    slopes = np.array(changes) / (0.004, 0.002)
    at_once = 2 * slopes[1] - slopes[0]
    assert at_once == pytest.approx(2 * 10.18 * (LAYER_STRONGER - 1), rel=0.02)


@pytest.mark.parametrize("share", [1 / 6, 1 / 40])
def test_no_layer_lowers_the_highest_stress_of_a_wall_that_can_bend(share: float):
    wall = Wall(200.0, straight=False, thickness=0.25 / share)
    _, stress = steady_rate(wall)
    assert stress[wall.in_layer].min() > 0
    # statement O2, which needs balance only
    assert stress[~wall.in_layer].max() > 1 - (share / (1 - share)) ** 2
