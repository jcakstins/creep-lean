"""Part VII: one run bounds a displacement, or the creep damage, for every material in a band
(statements J, K and M)."""

import itertools

import numpy as np
import pytest

from part7.materials import Band
from part7.one_run import Flow, on_section
from part7.runs import history
from part7.solid import DEVIATOR, UNIT, Solid, hoop_strain, plate_with_hole
from part7.structure import bars, section

DEPTH = np.linspace(-1, 1, 6)
SECTION = section(DEPTH, np.full(6, 1 / 6))
TENSION = np.array([1.0, 0.0]) + (SECTION.modes.T * SECTION.weight) @ (0.2 * DEPTH)
TIMES = np.linspace(0, 1, 41)
STEADY = np.tile(TENSION, (len(TIMES), 1))
DIRECTIONS = {
    "stretch": np.array([1.0, 0]),
    "curvature": np.array([0.0, 1]),
    "less curvature": np.array([0.0, -1]),
    "least stressed face": np.array([1.0, -1]),
}


@pytest.mark.parametrize(
    "flow",
    [
        pytest.param(Flow(Band(5, 1.5), np.eye(1), 1.0), id="one stress"),
        pytest.param(Flow(Band(5, 1.5), DEVIATOR, np.sqrt(1.5)), id="von Mises"),
    ],
)
@pytest.mark.parametrize("harm", [0.0, 0.7], ids=["displacement", "damage"])
def test_no_state_in_the_band_passes_the_gap(flow: Flow, harm: float):
    rng, size = np.random.default_rng(4), len(flow.projector)
    stress, rate = rng.normal(size=(40, size)), rng.normal(size=(40, size)) @ flow.projector
    # in a bar the equivalent creep rate is the rate; in a solid it is sqrt(2/3) of the size
    share = 1.0 if size == 1 else np.sqrt(2 / 3)

    def push(rates: np.ndarray) -> np.ndarray:
        return harm * share * np.linalg.norm(rates, axis=1)

    gap, x, y = flow.gap(stress, rate, np.full(40, harm))
    # the state that reaches it is in the band
    reached = np.sum((stress @ flow.projector - x) * (y - rate), axis=1) + push(y)
    np.testing.assert_allclose(gap, reached, rtol=1e-6, atol=1e-7)
    edge = flow.rate(x, np.ones(40))
    ratio = np.linalg.norm(y, axis=1) / np.linalg.norm(edge, axis=1)
    assert np.all(np.isclose(ratio, 1.5) | np.isclose(ratio, 1 / 1.5))
    # and no other state does better, nearby or far away; a mean stress changes nothing
    for reach in (1e-6, 1e-5, 1e-3, 0.03, 1.0, 3.0):
        for _ in range(400):
            other = x + reach * rng.normal(size=(40, size))
            if size == 6:
                other = other + rng.normal() * UNIT
            there = flow.rate(other, rng.choice([1.5, 1, 1 / 1.5], 40))
            value = np.sum((stress - other) * (there - rate), axis=1) + push(there)
            assert np.all(value <= gap + 1e-14)


DUCTILITY = np.array([0.4, 0.9, 1.0, 1.1, 1.0, 0.7])
QUESTIONS = {
    **{name: {"direction": direction} for name, direction in DIRECTIONS.items()},
    "damage of the most stressed face": {"harm": 6 / DUCTILITY * (np.arange(6) == 5)},
    "damage of the least stressed face": {"harm": 6 / DUCTILITY * (np.arange(6) == 0)},
    "mean damage": {"harm": 1 / DUCTILITY},
}
"""What is asked about the section. The share of a fibre is 1/6, so the damage of one has the
weight 6."""


@pytest.mark.parametrize("name", ["least stressed face", "mean damage"])
def test_the_derivatives_of_the_bound_match_differences(name: str):
    one = on_section(SECTION, STEADY, Band(5, 1.5), TIMES, **QUESTIONS[name])
    rng = np.random.default_rng(0)
    creep = one.forward(np.ones((40, 6))) + 0.01 * rng.normal(size=(41, 6, 1))
    move = 1e-6 * rng.normal(size=creep.shape)
    _, by_creep, by_extra = one.bound(0.03, creep)
    along = (one.bound(0.03, creep + move)[0] - one.bound(0.03, creep - move)[0]) / 2
    assert along == pytest.approx(np.sum(by_creep * move), rel=1e-3)
    along = (one.bound(0.03 + 1e-6, creep)[0] - one.bound(0.03 - 1e-6, creep)[0]) / 2e-6
    assert along == pytest.approx(by_extra, rel=1e-3)


def test_one_bar_in_linear_creep_is_bounded_exactly():
    # by hand: under the load q, a bar of rate `F * stress` stretches to q + F q T. The best trial
    # carries q + k and creeps at the rate F (q - k). Against that trial the fast edge of the band
    # has a larger gap than the slow one when k >= q (F - 1) / (F + 1), here 0.26
    load, factor, extra, end = 1.3, 1.5, 0.3, 2.0
    loads, times = np.full((2, 1), load), np.array([0, end])
    bar, band = bars(np.ones(1)), Band(1, factor)
    one = on_section(bar, loads, band, times, direction=np.ones(1))
    creep = np.array([0.0, factor * (load - extra) * end])[:, None, None]
    assert one.bound(extra, creep)[0] == pytest.approx(load + factor * load * end, rel=1e-7)
    # the damage of the same bar is its creep strain F q T over its ductility d. The best trial
    # creeps at the rate F (q - k / d), and that is exact from the same k / d on
    ductility = 0.8
    one = on_section(bar, loads, band, times, harm=np.array([1 / ductility]))
    bound = one.bound(extra * ductility, creep)[0]
    assert bound == pytest.approx(factor * load * end / ductility, rel=1e-7)


def test_a_run_agrees_with_a_second_method():
    speeds, times = np.array([2, 0.5, 1, 1, 0.5, 2]), np.linspace(0, 1, 11) ** 2
    band = Band(5, 1.5, middle=np.array([0.3, 1, 1, 1, 1, 0.1]))
    one = on_section(SECTION, np.tile(TENSION, (11, 1)), band, times, **QUESTIONS["mean damage"])
    ours = one.forward(np.tile(speeds, (10, 1)))[..., 0]
    other = history(SECTION, lambda _: TENSION, band.scaled(speeds), times)
    np.testing.assert_allclose(ours, other, rtol=1e-4, atol=1e-7)


@pytest.mark.parametrize("name", QUESTIONS)
@pytest.mark.parametrize("reversing", [False, True], ids=["steady", "reversing"])
@pytest.mark.parametrize("layered", [False, True], ids=["one metal", "a slow and uncertain face"])
def test_no_material_in_the_band_passes_the_bound(name: str, reversing: bool, layered: bool):
    rng, unsure = np.random.default_rng(11), np.array([1.5, 1.5, 1.5, 1.5, 1.5, 3.0])
    slow = np.array([1.0, 1, 1, 1, 1, 0.1])
    band = Band(5, unsure, slow) if layered else Band(5, 1.5)
    along = np.cos(4 * TIMES) if reversing else np.ones(len(TIMES))
    one = on_section(SECTION, along[:, None] * TENSION, band, TIMES, **QUESTIONS[name])
    bad = one.worst()
    recipe = one.recipe(bad)
    # any start of the trial gives a bound too
    shifted = recipe.creep + 0.05 * rng.normal(size=(1, 6, 1))
    bounds = [recipe.bound, one.search(bad, recipe, 60).bound, one.bound(recipe.extra, shifted)[0]]
    assert bounds[1] <= bounds[0]

    def load(time: float) -> np.ndarray:
        return np.interp(time, TIMES, along) * TENSION

    mixtures = [
        band.scaled(band.factor ** np.array(m)) for m in itertools.product((1, -1), repeat=6)
    ]
    materials = [*mixtures[::7], *(band.hidden(6, rng) for _ in range(3))]
    runs = [history(SECTION, load, rate, np.linspace(0, 1, 201)) for rate in materials]
    found = max(one.value(run[..., None]) for run in runs)
    assert max(found, bad.value) <= min(bounds) + 1e-7


@pytest.mark.parametrize(
    ("factor", "share"), [(1.02, 0.002), (1.1, 0.03), (1.5, 0.12), (2.0, 0.15)]
)
@pytest.mark.parametrize("name", ["stretch", "least stressed face", "mean damage"])
def test_the_bound_is_close_to_a_material_that_exists(name: str, factor: float, share: float):
    """Within this share of the effect of the scatter: almost exact for a narrow band."""
    times = np.linspace(0, 1, 101)
    loads = np.tile(TENSION, (len(times), 1))
    one = on_section(SECTION, loads, Band(5, factor), times, **QUESTIONS[name])
    bad, middle = one.worst(), one.value(one.forward(np.ones((100, 6))))
    bound = one.search(bad, one.recipe(bad)).bound
    assert bad.value <= bound <= bad.value + share * (bad.value - middle)


def test_a_mean_strain_is_that_of_a_displacement_known_by_hand():
    solid, _ = plate_with_hole(4, 3)
    solid = Solid(solid.nodes, solid.cells, np.arange(solid.nodes.size))
    slope = np.array([[0.1, 0.4, 0.0], [0.0, -0.3, 0.2], [0.5, 0.0, 0.7]])
    moved = (solid.nodes @ slope.T).ravel()  # the strain is the symmetric part, everywhere
    along = np.array([2.0, -1, 2]) / 3
    where = solid.points[:, 0] > 1.5
    found = solid.mean_strain(where, along) @ moved
    assert found == pytest.approx(along @ slope @ along)
    # and of a bending one, x * y along x, whose strain is y
    x, y, _ = solid.nodes.T
    moved = np.stack([x * y, 0 * x, 0 * x], axis=1).ravel()
    volume, height = solid.volume * where, solid.points[:, 1]
    fine = solid.mean_strain(where, np.array([1.0, 0, 0])) @ moved
    assert fine == pytest.approx(volume @ height / volume.sum(), rel=0.05)


def test_the_mesh_of_the_plate_carries_its_load():
    solid, unit = plate_with_hole(4, 3)
    np.testing.assert_allclose(
        solid.forces(solid.stress(solid.displacements(unit))), unit, atol=1e-12
    )
    assert solid.volume.sum() == pytest.approx(0.4 * (9 - np.sin(np.pi / 8) * 2), rel=1e-12)
    # stresses that creep leaves do no work on any displacement
    creep = np.random.default_rng(1).normal(size=(3, *solid.volume.shape, 6))
    np.testing.assert_allclose(solid.forces(solid.relax(creep)), 0, atol=1e-10)
    np.testing.assert_allclose(solid.relax(creep)[1], solid.relax(creep[1]), atol=1e-12)


@pytest.mark.parametrize("factor", [1.2, 2.0])
def test_a_solid_with_a_hole_stays_below_its_bound(factor: float):
    solid, unit = plate_with_hole(4, 3)
    load, times, rng = 0.6 * unit, np.linspace(0, 1, 16) ** 1.5, np.random.default_rng(2)
    hoop = hoop_strain(solid)
    near = np.hypot(solid.points[:, 0] - 1, solid.points[:, 1]) < 0.5
    questions = [{"direction": direction} for direction in (unit, hoop, -hoop)]
    for question in (*questions, {"harm": solid.mean(near)}):
        one = solid.one_run(load, Band(5, factor), times, **question)
        bad, middle = one.worst(3), one.run(1.0)
        recipe = one.recipe(middle)
        bound = one.search(middle, recipe, 40).bound
        assert bound <= recipe.bound
        mixtures = factor ** rng.choice([1, 0, -1], (3, 15, len(solid.cells)))
        found = [one.value(one.forward(m)) for m in mixtures]
        assert max(*found, bad.value) <= bound
        assert bound <= bad.value + 0.2 * abs(bad.value)


def layered_bar(modulus: float, poisson: float) -> tuple[Solid, np.ndarray]:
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


def test_two_layers_that_creep_alike_keep_the_stresses_found_by_hand():
    bar, second = layered_bar(0.5, 0.3)
    # one strain in both, so the stresses are as the moduli. Creep that is as fast in the weaker
    # layer at half the stress leaves them so.
    stress = np.where(second, 2 / 3, 4 / 3)
    load = bar.forces(stress[:, None] * np.eye(6)[0])
    band = Band(5, 1.5, np.where(second, 2.0**5, 1.0))
    one = bar.one_run(load, band, np.linspace(0, 0.1, 4))
    np.testing.assert_allclose(one.elastic[0][:, 0], stress, rtol=1e-12)
    np.testing.assert_allclose(one.elastic[0][:, 1:], 0, atol=1e-12)
    creep = one.forward(np.ones((3, 12)))
    np.testing.assert_allclose(creep[-1][:, 0], 0.1 * (4 / 3) ** 5, rtol=1e-10)
    np.testing.assert_allclose(one.relax(creep), 0, atol=1e-12)


def test_a_layer_yields_as_found_by_hand():
    # Both carry the stress 1. The weaker one takes the strain 2 along the load and -0.8 across.
    # The other yields at 1 and flows by 1 and -0.5, on top of its elastic strains 1 and -0.3.
    bar, second = layered_bar(0.5, 0.4)
    stress = bar.stress(bar.displacements(bar.forces(np.ones((12, 1)) * np.eye(6)[0])))
    flowed = bar.plastic(stress, np.where(second, 5.0, 1.0), parts=1)
    along = np.where(second, 0.0, 1.0)
    np.testing.assert_allclose(flowed[:, :3], np.outer(along, [1, -0.5, -0.5]), atol=5e-3)
    np.testing.assert_allclose(flowed[:, 3:], 0, atol=5e-3)
    with pytest.raises(ValueError, match="more than the solid can carry"):
        bar.plastic(stress, 0.9)


def test_the_largest_modulus_is_the_unit_of_stress():
    with pytest.raises(ValueError, match="largest modulus"):
        layered_bar(2.0, 0.3)


def test_no_metal_that_yields_passes_the_bound():
    solid, unit = plate_with_hole(4, 3)
    times = np.linspace(0, 1, 16) ** 1.5
    near = np.hypot(solid.points[:, 0] - 1, solid.points[:, 1]) < 0.5
    question = (0.6 * unit, Band(5, 1.5), times)
    one = solid.one_run(*question, harm=solid.mean(near), yields=0.8)
    assert one.flow.equivalent(one.start).max() > 0.1  # some of the metal has flowed
    trial = one.recipe(one.run(1.0))
    needs, found = one.highest_stress(trial), []
    # metals that yield at the highest stress of the trial, or higher, or not at all
    for yields in (needs, np.maximum(needs, 1.0), np.inf):
        metal = solid.one_run(*question, harm=solid.mean(near), yields=yields)
        found.append(metal.worst(3).value)
    assert max(found) <= trial.bound < 3 * max(found)
