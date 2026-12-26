"""Part VII: one run bounds a displacement for every material in a band (statements J and K)."""

import itertools

import numpy as np
import pytest

from part7.materials import Band
from part7.one_run import OneRun, gap
from part7.runs import history
from part7.solid import DEVIATOR, UNIT, mises_gap, plate_with_hole
from part7.structure import Structure, bars, section

DEPTH = np.linspace(-1, 1, 6)
SECTION = section(DEPTH, np.full(6, 1 / 6))
TENSION = np.array([1.0, 0.0]) + (SECTION.modes.T * SECTION.weight) @ (0.2 * DEPTH)
TIMES = np.linspace(0, 1, 41)
DIRECTIONS = {
    "stretch": np.array([1.0, 0]),
    "curvature": np.array([0.0, 1]),
    "less curvature": np.array([0.0, -1]),
    "least stressed face": np.array([1.0, -1]),
}


def test_the_gap_is_the_most_that_a_dense_search_finds():
    rng, band = np.random.default_rng(3), Band(5, 1.5)
    stress, rate = rng.normal(size=60), rng.normal(size=60)
    x = np.linspace(-6, 6, 60001)
    low, high = band.slow(x, 0.0, x), band.fast(x, 0.0, x)
    away = stress[:, None] - x
    dense = np.maximum(away * (low - rate[:, None]), away * (high - rate[:, None])).max(axis=1)
    found, *_ = gap(band, stress, rate)
    assert np.all(found >= dense - 1e-12)
    np.testing.assert_allclose(found, dense, rtol=1e-5, atol=1e-9)


def test_one_bar_in_linear_creep_is_bounded_exactly():
    # by hand: under the load q, a bar of rate `F * stress` stretches to q + F q T. The best trial
    # carries q + k and creeps at the rate F (q - k). Against that trial the fast edge of the band
    # has a larger gap than the slow one when k >= q (F - 1) / (F + 1), here 0.26
    load, factor, extra, end = 1.3, 1.5, 0.3, 2.0
    one = OneRun(
        bars(np.ones(1)), np.full((2, 1), load), np.ones(1), Band(1, factor), np.array([0, end])
    )
    creep = np.array([[0.0], [factor * (load - extra) * end]])
    assert one.bound(extra, creep)[0] == pytest.approx(load + factor * load * end, abs=1e-12)


@pytest.mark.parametrize("name", DIRECTIONS)
@pytest.mark.parametrize("reversing", [False, True], ids=["steady", "reversing"])
def test_no_material_in_the_band_passes_the_bound(name: str, reversing: bool):
    band, rng = Band(5, 1.5), np.random.default_rng(11)
    along = np.cos(4 * TIMES) if reversing else np.ones(len(TIMES))
    one = OneRun(SECTION, along[:, None] * TENSION, DIRECTIONS[name], band, TIMES)
    bounds = [one.bound(k, one.follow(k))[0] for k in (0.01, 0.03)] + [one.best(0.03, 100)]
    assert bounds[-1] <= bounds[1]

    def load(time: float) -> np.ndarray:
        return np.interp(time, TIMES, along) * TENSION

    mixtures = [band.scaled(1.5 ** np.array(m)) for m in itertools.product((1, -1), repeat=6)]
    materials = [*mixtures[::7], *(band.hidden(6, rng) for _ in range(3))]
    ends = [history(SECTION, load, rate, np.array([0.0, 1.0]))[-1] for rate in materials]
    assert max(one.displacement(end) for end in ends) <= min(bounds) + 1e-7


def test_the_bound_is_close_where_the_fast_run_is_not_safe():
    band, two_faced = Band(5, 1.5), DIRECTIONS["least stressed face"]
    one = OneRun(SECTION, np.tile(TENSION, (len(TIMES), 1)), two_faced, band, TIMES)

    def stretch(rate) -> float:
        times = np.array([0.0, 1.0])
        return one.displacement(history(SECTION, lambda _time: TENSION, rate, times)[-1])

    middle, fast = stretch(band.scaled(np.ones(6))), stretch(band.fast)
    signs = itertools.product((1, -1), repeat=6)
    worst = max(stretch(band.scaled(1.5 ** np.array(m))) for m in signs)
    bound = one.best(0.04)
    assert fast < middle + 0.5 * (worst - middle)
    assert worst <= bound <= middle + 1.25 * (worst - middle)


def test_the_gap_of_tensors_is_never_passed_by_a_tensor_in_the_band():
    rng, band = np.random.default_rng(4), Band(5, 1.5)
    stress = rng.normal(size=(40, 6))
    rate = rng.normal(size=(40, 6)) @ DEVIATOR
    found = mises_gap(band, stress, rate)
    for _ in range(3000):
        x = rng.normal(size=6) * rng.uniform(0, 1.5) + rng.normal() * UNIT
        deviator = x @ DEVIATOR
        size = (1.5 * deviator @ deviator) ** ((band.exponent - 1) / 2)
        y = 1.5 * rng.choice([1.5, 1 / 1.5]) * size * deviator
        assert np.all(np.sum((stress - x) * (y - rate), axis=1) <= found + 1e-9)


@pytest.mark.parametrize("factor", [1.2, 2.0])
def test_a_solid_with_a_hole_stays_below_its_bound(factor: float):
    solid, unit = plate_with_hole(4, 3)
    load, band, rng = 0.6 * unit, Band(5, factor), np.random.default_rng(2)
    times, cells = np.linspace(0, 1, 21) ** 2, len(solid.cells)
    ends, one = np.array([0.0, 1.0]), np.ones(cells)
    hoop = np.zeros(len(solid.free))
    hoop += solid.strain[np.argmax(solid.stress(load, np.zeros((cells, 6)))[:, 1]), 1]
    fast_slow = [factor * one, one / factor, *(factor ** rng.choice([1, -1], (4, cells)))]
    creep = [solid.history(load, band, m, ends, 160)[-1] for m in fast_slow]
    for direction, extra in ((unit, 0.05), (hoop, 0.02)):
        middle = solid.history(load + extra * direction, band, one, times, 8)
        bound = solid.bound(load, direction, band, times, extra, middle)
        found = [direction @ solid.displacements(load, end) for end in creep]
        assert max(found) <= bound


def test_the_mesh_of_the_plate_carries_its_load():
    solid, unit = plate_with_hole(4, 3)
    stress = solid.stress(unit, np.zeros((len(solid.cells), 6)))
    carried = np.einsum("e,eki,ek->i", solid.volume, solid.strain, stress)
    np.testing.assert_allclose(carried, unit, atol=1e-12)
    assert solid.volume.sum() == pytest.approx(0.4 * (9 - np.sin(np.pi / 8) * 2), rel=1e-12)
    assert isinstance(SECTION, Structure)
