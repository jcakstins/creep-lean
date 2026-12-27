"""The run of a growing body against other methods, and its bound against materials in the band."""

import numpy as np
import pytest
from scipy.integrate import solve_ivp

from part7.carburised import BULK_MODULUS, EXPONENT, LAYER_MODULUS, RATE, STRESS
from part7.materials import Band
from part7.one_run import on_section
from part7.structure import Structure
from part8.growing import Growing
from part8.layer import ALL, Course, hours_of
from part8.wall import STRAIN, Strip

LIFE = 100000.0


def forward(strip: Strip, hours: np.ndarray, **options):
    question = strip.question(hours, strip.face())
    return question, question.forward(**options)


def by_solver(strip: Strip, hours: np.ndarray) -> np.ndarray:
    """The stress at each time, in units of `STRESS`, by an implicit solver from scipy. Its unknowns
    are the stresses, whose rates follow from the strain rate of the section at each instant."""
    states, load = strip.states(hours), strip.question(hours, strip.face()).loads[0]
    stress = [strip.section(states[0]).loaded(load)[:, 0]]
    for state, start, end in zip(states, hours[:-1], hours[1:], strict=True):
        modulus, modes = state.modulus / LAYER_MODULUS, strip.section(state).modes
        pull = modes.T * (strip.share * modulus)

        def rate(_time, now, state=state, modulus=modulus, modes=modes, pull=pull):
            creep = state.creep * np.abs(now) ** (EXPONENT - 1) * now
            strain = modes @ np.linalg.solve(pull @ modes, pull @ creep)
            return RATE / STRAIN * modulus * (strain - creep)

        done = solve_ivp(rate, (start, end), stress[-1], method="Radau", rtol=1e-9, atol=1e-11)
        stress.append(done.y[:, -1])
    return np.array(stress)


@pytest.mark.parametrize("straight", [True, False])
@pytest.mark.parametrize("formed", [0.0, 3000.0, 40000.0])
def test_the_stress_agrees_with_an_implicit_solver(straight, formed):
    course = Course(formed)
    strip, hours = Strip(course, 140.0, straight), hours_of(course, LIFE)
    _, path = forward(strip, hours)
    np.testing.assert_allclose(path.stress[..., 0], by_solver(strip, hours), rtol=2e-5)


def test_a_body_that_does_not_change_is_one_of_part_seven():
    strip, hours = Strip(Course(0.0), 120.0, False, scatter=(2.0, 44.0)), np.linspace(0, LIFE, 13)
    here, state = strip.question(hours, strip.face()), strip.states(hours)[0]
    root = np.sqrt(state.modulus / LAYER_MODULUS)
    section, factor = strip.section(state), here.flows[0].band.factor
    there = on_section(
        Structure(strip.share, root[:, None] * section.modes),
        here.loads,
        Band(EXPONENT, factor, state.creep * root ** (EXPONENT + 1)),
        here.times,
        harm=here.harm[0] / root,
    )
    path, run = here.forward(), there.run(1.0)
    assert here.value(path) == pytest.approx(run.value, rel=1e-10)
    first, other = here.recipe(path, here.backward(path)), there.recipe(run)
    assert first.bound == pytest.approx(other.bound, rel=1e-3)
    assert here.search(path, first).bound == pytest.approx(there.search(run, other).bound, rel=5e-3)


@pytest.fixture
def question() -> Growing:
    course = Course(20000.0)
    strip = Strip(course, 130.0, False, slices=(3, 5), scatter=(2.0, 44.0))
    return strip.question(hours_of(course, LIFE, 8, 8), strip.face())


def test_the_slopes_of_the_bound_agree_with_differences(question):
    rng, path = np.random.default_rng(1), question.forward()
    backward = question.backward(path)
    start = 0.3 * backward.stress[0]
    creep, plastic = path.creep - 0.3 * backward.creep, np.zeros_like(path.creep)
    _, by_start, by_creep, by_extra = question._bound(0.3, start, creep, plastic)
    more = question.bodies[0].relax(rng.normal(size=start.shape))
    small = 1e-6
    for slope, step in (
        (np.sum(by_start * more), (0.0, more, 0.0)),
        (np.sum(by_creep * path.creep), (0.0, 0.0, path.creep)),
        (by_extra, (1.0, 0.0, 0.0)),
    ):
        ends = [
            question.bound(0.3 + s * step[0], start + s * step[1], creep + s * step[2], plastic)
            for s in (small, -small)
        ]
        assert slope == pytest.approx((ends[0] - ends[1]) / (2 * small), rel=2e-3)


def test_no_material_in_the_band_passes_the_bound(question):
    rng, path = np.random.default_rng(2), question.forward()
    trial = question.search(path, question.recipe(path, question.backward(path)), 200)
    factor = question.flows[0].band.factor
    found = [question.worst()[0]]
    for _ in range(20):
        multiplier = factor ** rng.uniform(-1, 1, (len(question.steps), len(factor)))
        found.append(question.value(question.forward(multiplier)))
    assert max(found) < trial.bound < 3 * max(found)


@pytest.mark.parametrize("yields", [False, True])
def test_the_energy_between_two_histories_never_grows(yields):
    """W3: the same creep law and loads, with two starts. The load of the metal that yields rises,
    so that some of it flows."""
    course = Course(30000.0)
    strip = Strip(course, 129.0 if yields else 120.0, False, slices=(4, 8), yields=yields)
    hours = hours_of(course, LIFE, 10, 10)
    loads = np.minimum(0.85 + np.arange(len(hours)) / 10, 1) if yields else 1.0
    question = strip.question(hours, strip.face(), loads)
    one = question.forward()
    pushed = question.bodies[0].relax(0.3 * np.sin(np.arange(12.0))[:, None])
    if yields:  # as far as the metal can go without flowing at once
        pushed *= np.min((question.metals[0].least[:, None] - question.begin) / np.abs(pushed))
    question.__dict__["begin"] = question.begin + pushed  # another stress at the start
    other = question.forward()
    assert not yields or other.plastic.any()
    energy = [
        question.work(body.compliance(difference), difference)
        for body, difference in zip(question.bodies, other.stress[1:] - one.stress[1:], strict=True)
    ]
    assert np.all(np.diff(energy) <= 1e-12)


def test_new_stiffness_takes_up_stress_only_in_the_total_form():
    """Within minutes nothing creeps. The layer that forms then keeps the stress of the metal, or in
    the total form takes the stress of a layer that was there before the load."""
    course = Course(0.1, changed=frozenset({"modulus"}))
    strip, hours = Strip(course, 100.0), np.array([0.0, 0.05, 0.1, 0.2])
    _, grown = forward(strip, hours)
    _, total = forward(strip, hours, total=True)
    before = Strip(Course(0.0, changed=course.changed), 100.0)
    _, there = forward(before, hours)
    np.testing.assert_allclose(grown.stress[-1], 100.0 / STRESS, rtol=1e-6)
    np.testing.assert_allclose(total.stress[-1], there.stress[0], rtol=1e-6)
    assert there.stress[0][0, 0] == pytest.approx(
        205 / (157 + 48 * 0.25 / 3) * 100 / STRESS, rel=1e-12
    )


@pytest.mark.parametrize("formed", [3000.0, 200000.0, 5e6])
def test_over_the_whole_life_the_later_layer_has_less_stress(formed):
    """W15: a layer of one slice, so long under load that it creeps many elastic strains."""
    tension, hours = 125.0, hours_of(Course(formed), 2e7, 20, 60)
    before, under = (
        Strip(Course(start, changed=ALL - {"yield stress"}), tension, slices=(1, 12))
        for start in (0.0, formed)
    )
    first, later = (strip.question(hours, strip.face()).forward() for strip in (before, under))
    stress = STRESS * later.stress[:, 0, 0]
    assert np.all(stress <= STRESS * first.stress[:, 0, 0] * (1 + 1e-9))
    apart = before.creep(first) - under.creep(later)
    limit = stress.max() * (1 / BULK_MODULUS - 1 / LAYER_MODULUS)
    assert np.all(apart <= limit)
    assert formed > 3000 or apart[-1] > 0.5 * limit
