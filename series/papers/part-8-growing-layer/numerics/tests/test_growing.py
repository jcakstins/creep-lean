"""The run of a growing body against other methods, and its bound against materials in the band."""

from dataclasses import replace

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
    factor = np.array([flow.band.factor for flow in question.flows])
    found = [question.worst()[0]]
    for _ in range(20):
        multiplier = factor ** rng.uniform(-1, 1, factor.shape)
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


@pytest.mark.parametrize("before", [False, True])
def test_the_stress_left_without_load_is_that_of_the_formula(before):
    """eq:left, for a layer that has not crept: the wall is unloaded within an hour. A layer that
    was there before the load is left without stress."""
    course = Course(0.0 if before else 0.1, changed=frozenset({"modulus"}))
    strip, hours = Strip(course, 120.0), np.array([0.0, 0.05, 0.1, 0.2, 0.3])
    question = strip.question(hours, strip.face(), np.array([1.0, 1, 1, 1, 0]))
    share, stiff, soft = 0.25 / 3, LAYER_MODULUS, BULK_MODULUS
    left = -(1 - share) * (stiff - soft) / (share * stiff + (1 - share) * soft) * 120.0
    found = STRESS * question.forward().stress[-1, 0, 0]
    assert found == pytest.approx(0 if before else left, abs=1e-3)


@pytest.mark.parametrize(("straight", "tension"), [(True, 133.0), (False, 130.0)])
def test_no_metal_in_the_band_passes_the_bound_for_a_wall_that_yields(straight, tension):
    """W18: when the face has hardened, the load rises until the metal below it flows."""
    course = Course(20000.0)
    strip = Strip(course, tension, straight, slices=(3, 5), scatter=(2.0, 44.0), yields=True)
    hours = hours_of(course, LIFE, 8, 8)
    loads = np.interp(np.arange(len(hours)), [8, 12], [0.8, 1.0])
    question = strip.question(hours, strip.face(), loads)
    path = question.forward()
    assert path.plastic.any()
    trial = question.recipe(path, question.backward(path))
    rng = np.random.default_rng(5)
    factor = np.array([flow.band.factor for flow in question.flows])
    found = [question.worst()[0]]
    for _ in range(20):
        multiplier = factor ** rng.uniform(-1, 1, factor.shape)
        found.append(question.value(question.forward(multiplier)))
    assert max(found) < trial.bound < 6 * max(found)


def test_no_metal_in_the_band_moves_the_load_further_than_the_bound(question):
    """W6: the trial is the usual metal under the load P and 0.1 or 0.3 of it more."""
    rng, first, last = np.random.default_rng(4), question.bodies[0], question.bodies[-1]
    load, factor = question.loads[0], np.array([flow.band.factor for flow in question.flows])

    def moved(path) -> float:
        """The work of the load P on the displacement at the end."""
        strain = first.compliance(path.stress[0]) + np.sum(path.creep, axis=0)
        for body, change in zip(question.bodies, np.diff(path.stress, axis=0), strict=True):
            strain = strain + body.compliance(change)
        return question.work(first.loaded(load), strain)

    found = [question.forward(factor ** rng.uniform(-1, 1, factor.shape)) for _ in range(10)]
    most = max(moved(path) for path in [*found, question.forward(factor)])
    elastic = sum(
        question.work(b.loaded(load), b.compliance(b.loaded(load))) for b in (first, last)
    )
    bounds = []
    for extra in (0.1, 0.3):
        trial = replace(question, loads=(1 + extra) * question.loads).forward()
        gaps = sum(
            step / 2 * float(question.weight @ flow.gap(stress, creep / step, 0.0, np.inf)[0])
            for k, (flow, creep, step) in enumerate(
                zip(question.flows, trial.creep, question.steps, strict=True)
            )
            for stress in trial.stress[k : k + 2]
        )
        bounds.append(moved(trial) - extra * elastic / 2 + gaps / extra)
    assert most < min(bounds) < 2 * most


@pytest.mark.parametrize("grows", [False, True])
def test_a_stress_without_load_spends_only_what_it_stored(grows):
    """W7 and W20: the work of the stress on the creep. If the stiffness does not grow, it is just
    the energy that has gone. If it grows, some energy is lost without work."""
    course = Course(30000.0, changed=frozenset({"modulus"} if grows else {}))
    strip, hours = Strip(course, 120.0, False, slices=(4, 8)), hours_of(course, LIFE, 200, 50)
    question = strip.question(hours, strip.face(), 0.0)
    push = question.bodies[0].relax(np.sin(np.arange(12.0))[:, None])
    question.__dict__["begin"] = push / np.abs(push).max()  # a stress of up to 200 MPa
    path = question.forward()
    middle = (path.stress[1:] + path.stress[:-1]) / 2
    work = np.sum(question.weight[:, None] * middle * path.creep)
    start, end = (
        question.work(question.bodies[k].compliance(path.stress[k]), path.stress[k]) / 2
        for k in (0, -1)
    )
    assert work <= (start - end) * (1 + 1e-9)
    assert end < 0.7 * start
    assert grows == (work < 0.999 * (start - end))


@pytest.mark.parametrize("in_rates", [True, False])
def test_growth_of_the_hardening_costs_nothing_only_if_the_back_stress_follows_rates(in_rates):
    """W5 and W20: two bars of unit volume in parallel, without load. The first yields at 0.001 and
    has the plastic strain 1, the second creeps at a rate equal to its stress. Then the modulus H of
    the hardening grows from 1 to 100. With X' = H p' the creep work and the damage stay below the
    bounds, with X = H p they pass them. Each step is one of the backward Euler method."""
    modulus, limit = 1e4, 1e-3
    times = np.concatenate([np.linspace(0, 0.01, 2000), np.geomspace(0.01, 0.1, 2000)[1:]])
    hardening = 1 + 99 * np.minimum(times / 0.01, 1)
    stress = back = plastic = 1.0
    stored, work, crept = stress**2 / modulus + back**2 / 2, 0.0, 0.0
    for step, hard in zip(np.diff(times), hardening[1:], strict=True):
        soft, elastic = 2 / modulus + step, 2 * stress / modulus
        rest = back if in_rates else hard * plastic
        beyond = elastic / soft - rest
        flow = soft * np.sign(beyond) * max(abs(beyond) - limit, 0) / (1 + soft * hard)
        plastic, back = plastic + flow, rest + hard * flow
        stress = (elastic - flow) / soft  # of the first bar; the second has the opposite one
        work, crept = work + step * stress**2, crept + step * abs(stress)
    # the damage for the ductility 1, by a trial at rest: k^2 / 4 is its gap, and k the best one
    bound = np.sqrt(times[-1] * stored)
    assert abs(stress - back) <= limit * (1 + 1e-9)
    assert (work <= stored) == in_rates
    assert (crept <= bound) == in_rates
    assert in_rates or work > 50 * stored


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
    # a layer that takes long to form has crept as plain metal for so long that it creeps more
    assert (apart[-1] < 0) == (formed == 5e6)
