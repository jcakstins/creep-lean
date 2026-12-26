"""Part VII: one run bounds a displacement for every material in a band (statements J and K)."""

import itertools

import numpy as np
import pytest

from part7.materials import Band
from part7.one_run import Flow, on_section
from part7.runs import history
from part7.solid import DEVIATOR, UNIT, plate_with_hole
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
def test_no_state_in_the_band_passes_the_gap(flow: Flow):
    rng, size = np.random.default_rng(4), len(flow.projector)
    stress, rate = rng.normal(size=(40, size)), rng.normal(size=(40, size)) @ flow.projector
    gap, x, y = flow.gap(stress, rate)
    # the state that reaches it is in the band
    reached = np.sum((stress @ flow.projector - x) * (y - rate), axis=1)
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
            assert np.all(np.sum((stress - other) * (there - rate), axis=1) <= gap + 1e-14)


def test_the_derivatives_of_the_bound_match_differences():
    one = on_section(SECTION, STEADY, np.array([1.0, -1]), Band(5, 1.5), TIMES)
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
    one = on_section(bars(np.ones(1)), loads, np.ones(1), Band(1, factor), times)
    creep = np.array([0.0, factor * (load - extra) * end])[:, None, None]
    assert one.bound(extra, creep)[0] == pytest.approx(load + factor * load * end, rel=1e-7)


@pytest.mark.parametrize("name", DIRECTIONS)
@pytest.mark.parametrize("reversing", [False, True], ids=["steady", "reversing"])
def test_no_material_in_the_band_passes_the_bound(name: str, reversing: bool):
    band, rng = Band(5, 1.5), np.random.default_rng(11)
    along = np.cos(4 * TIMES) if reversing else np.ones(len(TIMES))
    one = on_section(SECTION, along[:, None] * TENSION, DIRECTIONS[name], band, TIMES)
    bad = one.worst()
    recipe = one.recipe(bad)
    # any start of the trial gives a bound too
    shifted = recipe.creep + 0.05 * rng.normal(size=(1, 6, 1))
    bounds = [recipe.bound, one.search(bad, recipe, 60).bound, one.bound(recipe.extra, shifted)[0]]
    assert bounds[1] <= bounds[0]

    def load(time: float) -> np.ndarray:
        return np.interp(time, TIMES, along) * TENSION

    mixtures = [band.scaled(1.5 ** np.array(m)) for m in itertools.product((1, -1), repeat=6)]
    materials = [*mixtures[::7], *(band.hidden(6, rng) for _ in range(3))]
    ends = [history(SECTION, load, rate, np.array([0.0, 1.0]))[-1] for rate in materials]
    found = max(one.displacement(end[:, None]) for end in ends)
    assert max(found, bad.displacement) <= min(bounds) + 1e-7


@pytest.mark.parametrize(
    ("factor", "share"), [(1.02, 0.002), (1.1, 0.03), (1.5, 0.12), (2.0, 0.15)]
)
@pytest.mark.parametrize("name", ["stretch", "least stressed face"])
def test_the_bound_is_close_to_a_material_that_exists(name: str, factor: float, share: float):
    """Within this share of the effect of the scatter: almost exact for a narrow band."""
    times = np.linspace(0, 1, 101)
    loads = np.tile(TENSION, (len(times), 1))
    one = on_section(SECTION, loads, DIRECTIONS[name], Band(5, factor), times)
    bad, middle = one.worst(), one.displacement(one.forward(np.ones((100, 6)))[-1])
    bound = one.search(bad, one.recipe(bad)).bound
    assert bad.displacement <= bound <= bad.displacement + share * (bad.displacement - middle)


def test_the_mesh_of_the_plate_carries_its_load():
    solid, unit = plate_with_hole(4, 3)
    carried = np.einsum("e,eki,ek->i", solid.volume, solid.strain, solid.stress(unit))
    np.testing.assert_allclose(carried, unit, atol=1e-12)
    assert solid.volume.sum() == pytest.approx(0.4 * (9 - np.sin(np.pi / 8) * 2), rel=1e-12)
    # stresses that creep leaves do no work on any displacement
    creep = np.random.default_rng(1).normal(size=solid.couple.shape[0])
    left = (solid.couple @ creep).reshape(-1, 6)
    work = np.einsum("e,eki,ek->i", solid.volume, solid.strain, left)
    np.testing.assert_allclose(work, 0, atol=1e-10)


@pytest.mark.parametrize("factor", [1.2, 2.0])
def test_a_solid_with_a_hole_stays_below_its_bound(factor: float):
    solid, unit = plate_with_hole(4, 3)
    load, times, rng = 0.6 * unit, np.linspace(0, 1, 16) ** 1.5, np.random.default_rng(2)
    hoop = solid.strain[np.argmax(solid.stress(load)[:, 1]), 1]
    for direction in (unit, hoop, -hoop):
        one = solid.one_run(load, direction, Band(5, factor), times, 12)
        bad = one.worst(3)
        recipe = one.recipe(bad)
        bound = one.search(bad, recipe, 40).bound
        assert bound <= recipe.bound
        mixtures = factor ** rng.choice([1, 0, -1], (3, 15, len(solid.cells)))
        found = [one.displacement(one.forward(m)[-1]) for m in mixtures]
        assert max(*found, bad.displacement) <= bound
        assert bound <= bad.displacement + 0.2 * abs(bad.displacement)
