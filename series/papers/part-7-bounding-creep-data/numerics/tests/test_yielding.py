"""Part VII: metal that yields and hardens under loads that come and go (statements P and Q)."""

from itertools import pairwise

import numpy as np
import pytest

from part7.materials import Band
from part7.one_run import OneRun, on_section
from part7.service import service
from part7.solid import plate_with_hole
from part7.structure import Structure, bars, section
from part7.yielding import Metal

NO_CREEP = Band(5, 1.0, 1e-9)
HELD = Structure(np.array([1.0]), np.zeros((1, 0)))
"""A bar between walls: its strain is only what is imposed on it."""


def imposed(strain: list[float], metal: Metal, band: Band = NO_CREEP) -> OneRun:
    """A bar whose length follows these strains, one unit of time from one to the next."""
    times = np.arange(len(strain), dtype=float)
    mismatch = -np.array(strain)[:, None]
    loads = np.zeros((len(strain), 0))
    return on_section(HELD, loads, band, times, metal=metal, mismatch=mismatch, harm=np.ones(1))


def test_a_bar_that_yields_both_ways_as_found_by_hand():
    # Modulus 1, yield stress 1. Pulled to 1.5 it flows by 0.5. Pushed back to 0 it carries -0.5.
    # At -1 it has reached -1 and flows by -0.5, back to where it began.
    one = imposed([0, 1.5, 0, -1, 0], Metal(1.0, 1.0))
    run = one.run(1.0)
    np.testing.assert_allclose(run.plastic[:, 0, 0], [0, 0.5, 0.5, 0, 0], atol=1e-5)
    np.testing.assert_allclose(run.stress[:, 0, 0], [0, 1, -0.5, -1, 0], atol=1e-5)


def test_a_bar_that_hardens_as_found_by_hand():
    # The yield surface moves by H p, H = 1/4. Pulled to 2: 2 - p = 1 + p / 4, so p = 0.8 and the
    # stress is 1.2. It yields again at 1.2 - 2 = -0.8: at the strain -1.2, -1.2 - p = -1 + p / 4,
    # so p = -0.16 and the stress is -1.04.
    one = imposed([0, 2, -1.2], Metal(1.0, 1.0, 0.25))
    run = one.run(1.0)
    np.testing.assert_allclose(run.plastic[:, 0, 0], [0, 0.8, -0.16], atol=1e-5)
    np.testing.assert_allclose(run.stress[:, 0, 0], [0, 1.2, -1.04], atol=1e-5)


def test_a_dwell_after_yield_relaxes_as_found_by_hand():
    # Held at the strain 1.5 the stress starts at the yield stress 1 and falls by the creep. For
    # the exponent 3: 1 / s**2 = 1 + 2 t.
    times = np.concatenate([[0.0, 1e-3], 1e-3 + np.linspace(0, 1, 21)[1:]])
    mismatch = -1.5 * np.minimum(times / 1e-3, 1)[:, None]
    loads = np.zeros((len(times), 0))
    one = on_section(HELD, loads, Band(3, 1.0), times, metal=Metal(1.0, 1.0), mismatch=mismatch)
    np.testing.assert_allclose(one.run(1.0).stress[-1, 0, 0], 3**-0.5, rtol=2e-3)


def test_creep_a_little_earlier_does_what_the_backward_run_says():
    """The backward run is the derivative of the harm, also through yield."""
    depth = np.linspace(-1, 1, 5)
    layers = section(depth, np.full(5, 0.2))
    times = np.array([0, 0.02, 0.5, 1, 1.02, 1.5, 2])
    along = np.array([0, 1, 1, 1, -0.6, -0.6, -0.6])
    loads = along[:, None] * np.array([0.55, 0.25])
    harm = np.array([0, 0, 0, 0, 5.0])
    metal = Metal(1.0, 1.0, 0.1)
    fine = np.unique(np.concatenate([np.linspace(a, b, 21) for a, b in pairwise(times)]))
    loads = np.stack([np.interp(fine, times, column) for column in loads.T], axis=1)
    one = on_section(layers, loads, Band(3, 1.0, 0.5), fine, metal=metal, harm=harm)
    run = one.run(1.0)
    assert np.abs(run.plastic).max() > 0.05
    push = 1e-3 * np.array([1.0, -1, 0.5, 1, -1])
    effect = one.relax(run.backward.creep + run.backward.plastic)[..., 0]
    for step in (10, 30, 70, 110):
        later = np.arange(len(fine)) > step  # a strain that comes in this step and stays
        question = {"metal": metal, "harm": harm, "mismatch": np.outer(later, push)}
        other = on_section(layers, loads, Band(3, 1.0, 0.5), fine, **question)
        expected = one.weight * (effect[step] + effect[step + 1]) / 2 @ push
        assert other.run(1.0).value - run.value == pytest.approx(expected, rel=0.05)


@pytest.mark.parametrize("hardening", [0.0, 0.2])
@pytest.mark.parametrize("scatter", [1.0, 1.25], ids=["one yield stress", "a range"])
@pytest.mark.parametrize("pull", [0.0, 0.5], ids=["locked-in only", "with a load"])
def test_no_metal_passes_the_bound_when_the_wall_is_heated_and_cooled(
    hardening: float, scatter: float, pull: float
):
    rng, depth = np.random.default_rng(5), np.linspace(-1, 1, 6)
    wall = Structure(np.full(6, 1 / 6), np.ones((6, 1)))  # it may stretch and not bend
    times, share = service(3, 1.0, moving=0.01, steps=(12, 8))
    band, least = Band(5, 1.5, 0.4), 1.0
    question = {
        "loads": pull * share[:, None],
        "times": times,
        "mismatch": 1.6 * np.outer(share, depth),  # hot at depth 1, which is pushed
        "harm": 6.0 * (depth == -1),
    }
    metal = Metal(least, scatter * least, hardening)
    one = on_section(wall, band=band, metal=metal, **question)
    run = one.run(1.0)
    assert np.abs(run.plastic).max() > 0.1
    recipe = one.recipe(run)
    bound = one.search(run, recipe, 96).bound
    assert bound <= recipe.bound
    found = [one.worst().value]
    for _ in range(12):
        yields = rng.uniform(least, scatter * least, 6)
        multiplier = 1.5 ** rng.choice([-1, 0, 1], (len(times) - 1, 6))
        other = on_section(wall, band=band, metal=Metal(yields, yields, hardening), **question)
        found.append(other.run(multiplier).value)
    # close for a known yield stress. A range of them costs more than it can do.
    assert max(found) <= bound < (1.6 if scatter == 1 else 4) * max(found)


@pytest.mark.parametrize(
    ("factor", "yields"),
    [
        (1.02, 1.0),
        (1.2, 1.0),
        (1.5, 1.0),
        (2.0, 1.0),
        (1.5, 1.02),
        (1.5, 1.05),
        (1.5, 1.1),
        (1.5, 1.25),
    ],
)
def test_the_heated_wall_of_the_table_flows_at_the_first_start_up_only(
    factor: float, yields: float
):
    """The table of the heated wall: the later start-ups and the shut-downs change no plastic
    strain in the most adverse material found, at the lowest or at the highest yield stress."""
    depth, share = np.linspace(-1, 1, 6), np.full(6, 1 / 6)
    times, heated = service(3, 1.0, moving=0.01, steps=(24, 10))
    wall, loads = Structure(share, np.ones((6, 1))), np.zeros((len(times), 1))
    question = {
        "times": times,
        "mismatch": 1.6 * np.outer(heated, depth),
        "harm": (depth == -1) / share,
        "band": Band(5, factor, 0.4),
    }
    found = [
        on_section(wall, loads, metal=Metal(size, size), **question).worst(4)
        for size in (1.0, yields)
    ]
    plastic = max(found, key=lambda run: run.value).plastic
    first = np.flatnonzero(heated == 1)[0]
    assert np.abs(plastic[first]).max() > 0.3
    assert np.abs(np.diff(plastic[first:], axis=0)).max() < 1e-9


def test_an_unknown_residual_stress_at_the_start_costs_its_energy():
    pair, times = bars(np.array([0.5, 0.5])), np.linspace(0, 1, 21)
    loads = np.full((21, 1), 0.7)
    question = {"band": Band(5, 1.5), "times": times, "harm": np.array([2.0, 0.0])}
    one = on_section(pair, loads, **question)
    trial = one.recipe(one.run(1.0))
    locked = 0.3 * np.array([1.0, -1.0])  # balances itself, and adds to the first bar
    metal = on_section(pair, loads, mismatch=np.tile(-locked, (21, 1)), **question)
    energy = one.work(locked[:, None], locked[:, None]) / 2
    start = trial.creep[0] + locked[:, None]
    # by P1 the energy of the difference of the starts takes the place of that of the trial's own
    before = -one.work(trial.creep[0], one.relax(trial.creep[0])) / 2
    after = -one.work(start, one.relax(start)) / 2
    assert energy == pytest.approx(0.045)
    assert metal.worst().value <= trial.bound + (after - before) / trial.extra


def test_a_stress_the_trial_may_not_have_is_refused():
    one = imposed([0, 1.5, 1.5], Metal(1.0, 1.0))
    still = np.zeros((3, 1, 1))
    with pytest.raises(ValueError, match="yield"):
        one.bound(0.1, still, still)


def test_locked_in_stress_does_no_more_than_its_energy_whatever_the_creep_law():
    """Q2 and Q3 on a plate with a hole that was stretched and let go."""
    solid, unit = plate_with_hole(4, 3)
    first = solid.one_run(unit, NO_CREEP, np.array([0.0, 1]), metal=Metal(1.3, 1.3))
    locked = first.run(1.0).plastic[-1]
    stress = first.relax(locked)
    energy = first.work(stress, solid.compliance(stress)) / 2
    assert energy > 0.01
    near = np.hypot(solid.points[:, 0] - 1, solid.points[:, 1]) < 0.5
    volume = solid.volume @ near
    for exponent, speed in ((1.0, 5.0), (5.0, 3.0), (8.0, 100.0)):
        times = np.linspace(0, 1, 41) ** 3
        band = Band(exponent, 1.0, speed)
        one = solid.one_run(0 * unit, band, times, mismatch=np.tile(locked, (41, 1, 1)))
        run = one.run(1.0)
        middle = (run.stress[1:] + run.stress[:-1]) / 2
        done = sum(one.work(s, c) for s, c in zip(middle, np.diff(run.creep, axis=0), strict=True))
        after = one.work(run.stress[-1], solid.compliance(run.stress[-1])) / 2
        assert done == pytest.approx(energy - after, rel=2e-2)  # all of it comes from the store
        assert done <= energy * 1.001
        strain = one.flow.equivalent(np.diff(run.creep, axis=0)).sum(axis=0)
        mean = solid.volume * near @ strain / volume
        for level in (0.1, 0.3, 0.5, 0.8):  # any stress that one likes to choose
            assert mean <= energy / volume / level + speed * level**exponent


def test_one_longer_run_gives_every_creep_rate():
    """Q4: twice the creep rate for a time is the usual one for twice the time."""
    solid, unit = plate_with_hole(4, 3)
    ramp, dwell = np.linspace(0, 1e-6, 5), np.linspace(0, 1, 31) ** 2
    share = np.concatenate([np.linspace(0, 1, 5), np.ones(30)])
    near = np.hypot(solid.points[:, 0] - 1, solid.points[:, 1]) < 0.5
    values = []
    for speed, hours in ((1.0, 2.0), (2.0, 1.0)):
        times = np.concatenate([ramp, ramp[-1] + hours * dwell[1:]])
        metal, load = Metal(0.8, 0.8), 0.6 * np.outer(share, unit)
        one = solid.one_run(load, Band(5, 1.0, speed), times, harm=solid.mean(near), metal=metal)
        values.append(one.run(1.0).value)
    assert values[0] == pytest.approx(values[1], rel=1e-4)


def test_a_layer_yields_as_found_by_hand(layered_bar):
    # Both carry the stress 1. The weaker one takes the strain 2 along the load and -0.8 across.
    # The other yields at 1 and flows by 1 and -0.5, on top of its elastic strains 1 and -0.3.
    bar, second = layered_bar(0.5, 0.4)
    load = np.array([[0.0], [1.0]]) * bar.forces(np.ones((12, 1)) * np.eye(6)[0])
    yields = np.where(second, 5.0, 1.0)
    one = bar.one_run(load, NO_CREEP, np.array([0.0, 1]), metal=Metal(yields, yields))
    flowed, along = one.run(1.0).plastic[-1], np.where(second, 0.0, 1.0)
    np.testing.assert_allclose(flowed[:, :3], np.outer(along, [1, -0.5, -0.5]), atol=1e-5)
    np.testing.assert_allclose(flowed[:, 3:], 0, atol=1e-5)
    with pytest.raises(ValueError, match="more than the solid can carry"):
        bar.one_run(load, NO_CREEP, np.array([0.0, 1]), metal=Metal(0.9, 0.9)).run(1.0)
