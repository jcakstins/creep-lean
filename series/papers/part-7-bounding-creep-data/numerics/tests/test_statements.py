"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions and checks the printed conclusion. The model below is written from the two
equations of the paper, balance and fit, and shares no code with the package."""

import itertools
from collections.abc import Callable
from contextlib import suppress
from dataclasses import dataclass
from functools import partial

import numpy as np
import pytest
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq, linprog, minimize, root

Fields = Callable[[float], np.ndarray]
Rate = Callable[[np.ndarray, float, np.ndarray], np.ndarray]
"""The creep rate at each point from the stress, the time and the creep strain."""


def between(rng, low, high, size=None):
    """Numbers whose logarithms are even between these limits."""
    return np.exp(rng.uniform(np.log(low), np.log(high), size))


def compliance(modulus, poisson, dimension):
    """Hooke's law on tensors written as rows of `dimension**2` numbers."""
    unit = np.eye(dimension).ravel()
    return ((1 + poisson) * np.eye(len(unit)) - poisson * np.outer(unit, unit)) / modulus


def dev(stress):
    """The deviator of tensors written as rows. A single stress is its own."""
    if stress.shape[-1] == 1:
        return stress
    unit = np.eye(int(stress.shape[-1] ** 0.5)).ravel()
    return stress - (stress @ unit)[..., None] * unit / unit.sum()


def size(tensor):
    return np.linalg.norm(tensor, axis=-1)


TIMES = np.linspace(0, 1, 201)


@dataclass
class Model:
    """Points with the weights `weight`, the compliances `soft[i]` and the strain matrices
    `shape[i]`, each with one row for a component of the strain."""

    weight: np.ndarray
    soft: np.ndarray
    shape: np.ndarray

    def __post_init__(self):
        self.stiff = np.linalg.inv(self.soft)
        self.pull = np.einsum("i,iap,iab->pib", self.weight, self.shape, self.stiff)
        self.whole = np.einsum("pib,ibq->pq", self.pull, self.shape)

    def displacement(self, load, strain):
        """Under this load and with these creep, plastic and given strains together."""
        force = load + np.einsum("pib,...ib->...p", self.pull, strain)
        return np.linalg.solve(self.whole, force[..., None])[..., 0]

    def stress(self, load, strain):
        moved = np.einsum("iap,...p->...ia", self.shape, self.displacement(load, strain))
        return np.einsum("iab,...ib->...ia", self.stiff, moved - strain)

    def add(self, first, second):
        """The sum over the points of a scalar product of two tensors."""
        return np.einsum("i,...ia,...ia->...", self.weight, first, second)

    def energy(self, stress):
        return self.add(stress, np.einsum("iab,...ib->...ia", self.soft, stress)) / 2


def one_stress(weight, modulus, shape) -> Model:
    """Points that carry one stress each."""
    return Model(weight, 1 / modulus[:, None, None], shape[:, None, :])


def bars(rng, points, displacements) -> Model:
    return one_stress(
        between(rng, 0.1, 1, points),
        between(rng, 0.3, 3, points),
        rng.normal(size=(points, displacements)),
    )


def solid(rng, dimension, points=3, displacements=2) -> Model:
    """Points with full tensors, in two or three dimensions."""
    most = 1 / (dimension - 1)
    soft = [
        compliance(between(rng, 0.3, 3), rng.uniform(-0.8, 0.95 * most), dimension)
        for _ in range(points)
    ]
    slope = rng.normal(size=(points, displacements, dimension, dimension))
    strain = (slope + slope.swapaxes(2, 3)) / 2
    shape = strain.reshape(points, displacements, -1).swapaxes(1, 2)
    return Model(between(rng, 0.1, 1, points), np.array(soft), shape)


def moving(rng, *shape, steady=False) -> Fields:
    """A smooth function of time that comes and goes, or that does not change."""
    first, second, shift = (rng.normal(size=shape) for _ in range(3))
    speed = 0.0 if steady else rng.uniform(1, 8)
    return lambda time: first + (0 if steady else 1) * second * np.sin(speed * time + shift)


def pulled(rng, model, most=1.5, steady=False):
    """A load and given strains that come and go or stay, with this largest stress before creep."""
    points, parts, displacements = model.shape.shape
    load = moving(rng, displacements, steady=steady)
    given = moving(rng, points, parts, steady=steady)
    top = max(np.abs(model.stress(load(time), given(time))).max() for time in TIMES)
    return (lambda time: most / top * load(time)), (lambda time: most / top * given(time))


def asked(rng, model):
    """A displacement to ask for, whose unit load gives the largest stress 1."""
    question = rng.normal(size=model.shape.shape[2])
    return question / np.abs(model.stress(question, np.zeros(model.shape.shape[:2]))).max()


def deviators(rng, model, scale=1.0):
    """Strains without a change of volume at the points of this model."""
    tensor = rng.normal(size=model.shape.shape[:2])
    if tensor.shape[1] > 1:
        side = int(tensor.shape[1] ** 0.5)
        square = tensor.reshape(-1, side, side)
        tensor = ((square + square.swapaxes(1, 2)) / 2).reshape(tensor.shape)
    return scale * dev(tensor)


@dataclass
class Mises:
    """The band at each point: the size of the creep rate is between `low` and `high` times
    `norm(dev stress)**power`, and both move with time."""

    low: np.ndarray
    high: np.ndarray
    power: np.ndarray
    speed: float

    @classmethod
    def drawn(cls, rng, points, steady=False, fastest=3.0, powers=(1.0, 2.0, 3.0, 5.0)):
        middle = between(rng, fastest / 10, fastest, points)
        factor, power = between(rng, 1, 3, points), rng.choice(powers, points)
        return cls(middle / factor, middle * factor, power, 0 if steady else rng.uniform(0, 5))

    def edges(self, stress, time):
        """The curves at these sizes of the deviator; the last axis of `stress` is the points."""
        moved = (1 + 0.5 * np.sin(self.speed * np.asarray(time)))[..., None] * stress**self.power
        return self.low * moved, self.high * moved

    def material(self, rng) -> Rate:
        """A material without a law: its place in the band moves with stress, time and strain."""
        speeds, shift = rng.uniform(-9, 9, 3), rng.uniform(0, 6, len(self.low))

        def rate(stress, time, creep):
            deviator = dev(stress)
            low, high = self.edges(size(deviator), time)
            angle = speeds[0] * stress[..., 0] + speeds[1] * time + speeds[2] * creep[..., 0]
            place = 0.5 + 0.5 * np.sin(angle + shift)
            length = np.maximum(size(deviator), 1e-300)
            return ((low + place * (high - low)) / length)[..., None] * deviator

        return rate

    def gap(self, stress, rate, times, harm=0.0):
        """The gap at each time and point, by a search over the size `p` of the deviator. For each
        `p` the bracket is convex in the size `y` of the rate, so it is largest on an edge.
        `harm` times `y` is added."""
        deviator, reach = dev(stress), size(dev(stress)) + harm + 1e-9
        rest = np.sum(stress * rate, axis=-1)
        beyond = (16 * (size(rate) + 1e-9) / self.low) ** (1 / self.power)  # the time adds 1/2
        most = 4 * np.maximum(reach, beyond)
        near, width = most / 2, most / 2
        for _ in range(4):
            p = np.clip(near[..., None] + width[..., None] * np.linspace(-1, 1, 401), 0, None)
            best = []
            for y in self.edges(np.moveaxis(p, -1, 0), times):
                y = np.moveaxis(y, 0, -1)
                length = size(
                    y[..., None] * deviator[..., None, :] + p[..., None] * rate[..., None, :]
                )
                best.append(
                    length - p * y + harm * y
                    if np.ndim(harm) == 0
                    else length - p * y + harm[..., None] * y
                )
            value = np.maximum(*best)
            at = value.argmax(axis=-1)[..., None]
            near, width = np.take_along_axis(p, at, -1)[..., 0], width / 100
        return value.max(axis=-1) - rest


def creep_run(model, load: Fields, given: Fields, rate: Rate, times, start=0.0, method="LSODA"):
    """The creep strains at these times, from `start` on."""
    form = model.shape.shape[:2]

    def slope(time, state):
        creep = state.reshape(form)
        return rate(model.stress(load(time), creep + given(time)), time, creep).ravel()

    begin = np.broadcast_to(start, form).ravel().astype(float)
    done = solve_ivp(slope, times[[0, -1]], begin, method, t_eval=times, rtol=1e-9, atol=1e-11)
    assert done.success
    return done.y.T.reshape(len(times), *form)


def held(value) -> Fields:
    """A load or given strains that do not change."""
    return lambda _time: value


def slowed(factor, power=1.0) -> Rate:
    """Points with one stress that creep at this factor times a power of it."""
    return lambda stress, _time, _creep: factor[:, None] * np.sign(stress) * np.abs(stress) ** power


def along(values) -> Fields:
    """A load that follows a smooth line through its values at the TIMES."""
    return CubicSpline(TIMES, values)


def over(times, field):
    return np.array([field(time) for time in times])


def integral(times, values):
    """By the trapezoidal rule, and how far it may be off."""
    fine, coarse = np.trapezoid(values, times), np.trapezoid(values[::2], times[::2])
    return fine, abs(fine - coarse) + 1e-7


# The model


@pytest.mark.parametrize("dimension", [1, 2, 3])
def test_mesh(dimension):
    rng = np.random.default_rng(dimension)
    for _ in range(60):
        poisson = rng.uniform(-0.999, 0.499) if dimension == 3 else rng.uniform(-0.999, 0.999)
        soft = compliance(between(rng, 1e-2, 1e2), poisson, dimension)
        np.testing.assert_allclose(soft, soft.T)
        assert np.linalg.eigvalsh(soft).min() > 0
        points = int(rng.integers(2, 6))
        displacements = int(rng.integers(1, points + 1))
        model = bars(rng, points, displacements)
        if dimension > 1:
            model = solid(rng, dimension, points, displacements)
        load, strain = rng.normal(size=displacements), rng.normal(size=model.shape.shape[:2])
        moved, stress = model.displacement(load, strain), model.stress(load, strain)
        # balance on every displacement, and fit at every point
        work = np.einsum("i,ia,iap->p", model.weight, stress, model.shape)
        np.testing.assert_allclose(work, load, atol=1e-8 * (1 + np.abs(stress).max()))
        own = np.einsum("iab,ib->ia", model.soft, stress) + strain
        np.testing.assert_allclose(own, model.shape @ moved, atol=1e-8 * (1 + np.abs(own).max()))
        if dimension > 1:
            continue
        # R by its meaning: the strain that a unit of creep at one point gives to all
        nothing = np.zeros(displacements)
        units = np.eye(points)[:, :, None]
        redistribution = (model.displacement(nothing, units) @ model.shape[:, 0].T).T
        np.testing.assert_allclose(redistribution @ redistribution, redistribution, atol=1e-9)
        modulus = 1 / model.soft[:, 0, 0]
        energy = (model.weight * modulus)[:, None] * redistribution
        np.testing.assert_allclose(energy, energy.T, atol=1e-9)
        creep, elastic = strain[:, 0], model.stress(load, 0 * strain)[:, 0]
        printed = elastic + modulus * (redistribution @ creep - creep)
        np.testing.assert_allclose(stress[:, 0], printed, atol=1e-9 * (1 + np.abs(stress).max()))


def monotone_law(rng, points, parts, norton):
    """Norton creep with a factor that moves with time and may be zero, or linear creep that is not
    along the deviator."""
    power, factor = rng.uniform(1, 6, points), between(rng, 0.1, 3, points)
    square = rng.normal(size=(points, parts, parts))
    linear = 0.2 * np.einsum("iab,icb->iac", square, square)

    def rate(stress, time, _creep=None):
        if not norton:
            return np.einsum("iab,...ib->...ia", linear, stress)
        speed = factor * np.sin(4 * time) ** 2 * size(dev(stress)) ** (power - 1)
        return speed[..., None] * dev(stress)

    return rate


def test_history():
    """For one stress at each point and for tensors."""
    rng = np.random.default_rng(1)
    for case in range(12):
        model = solid(rng, 3) if case % 2 else bars(rng, 4, 2)
        points, parts = model.shape.shape[:2]
        rate = monotone_law(rng, points, parts, norton=case % 4 < 2)
        one, other = 3 * rng.normal(size=(2, 500, points, parts))
        gained = np.sum((rate(one, 0.7) - rate(other, 0.7)) * (one - other), axis=-1)
        assert gained.min() >= -1e-9
        load, given = pulled(rng, model)
        ways = [creep_run(model, load, given, rate, TIMES, method=m) for m in ("LSODA", "Radau")]
        np.testing.assert_allclose(*ways, atol=1e-5)
        # from another start: the energy of the difference never grows, so from the same start
        # there is no difference
        apart = creep_run(model, load, given, rate, TIMES, deviators(rng, model)) - ways[0]
        energy = model.energy(model.stress(0 * load(0), apart))
        assert np.all(np.diff(energy) <= 1e-7)


# Two runs


def groups(rng) -> Model:
    """One to three structures with one displacement each, side by side. Some strains per unit
    displacement are zero, but not all of a group."""
    counts = rng.integers(1, 4, int(rng.integers(1, 4)))
    number = np.repeat(np.arange(len(counts)), counts)
    shape = np.zeros((len(number), len(counts)))
    shape[np.arange(len(number)), number] = between(rng, 0.2, 3, len(number))
    for group in np.flatnonzero(counts > 1):
        shape[np.flatnonzero(number == group)[0], group] *= rng.integers(2)
    return one_stress(between(rng, 0.1, 1, len(number)), between(rng, 0.3, 3, len(number)), shape)


@dataclass
class Curves:
    """Two signed curves at each point that do not decrease with stress and may move with time:
    a power of the stress, zero up to a threshold, with a factor of its own on each side, and, if
    asked for, a rate at zero stress."""

    power: np.ndarray
    threshold: np.ndarray
    factor: np.ndarray  # for each curve, side and point
    shift: np.ndarray  # for each curve and point
    speed: float

    @classmethod
    def drawn(cls, rng, points, zero_at_zero):
        ordered = np.sort(between(rng, 0.2, 3, (2, 2, points)), axis=0)
        factor = np.stack([ordered[:, 0], ordered[::-1, 1]], axis=1)  # the slow one pushes faster
        shift = np.zeros((2, points)) if zero_at_zero else np.sort(rng.normal(size=(2, points)), 0)
        power = rng.choice([1.0, 2.0, 5.0], points)
        return cls(power, 0.3 * rng.integers(0, 2, points), factor, shift, rng.uniform(0, 5))

    def curve(self, which, stress, time):
        beyond = np.maximum(np.abs(stress) - self.threshold, 0) ** self.power
        factor = np.where(stress > 0, self.factor[which, 0], self.factor[which, 1])
        moved = 1 + 0.5 * np.sin(self.speed * time)
        return moved * np.sign(stress) * factor * beyond + 0.3 * self.shift[which]

    def edge(self, which) -> Rate:
        return lambda stress, time, _creep: self.curve(which, stress, time)

    def material(self, rng) -> Rate:
        speeds, shift = rng.uniform(-9, 9, 3), rng.uniform(0, 6, len(self.power))

        def rate(stress, time, creep):
            low, high = (self.curve(which, stress[:, 0], time) for which in (0, 1))
            angle = speeds[0] * stress[:, 0] + speeds[1] * time + speeds[2] * creep[:, 0] + shift
            return (low + (0.5 + 0.5 * np.sin(angle)) * (high - low))[:, None]

        return rate

    def three(self, rng, model, load, given):
        """The creep strains of the slow run, of a material in the band and of the fast run."""
        laws = [
            lambda stress, time, _creep, which=which: self.curve(which, stress[:, 0], time)[:, None]
            for which in (0, 1)
        ]
        laws.insert(1, self.material(rng))
        return [creep_run(model, load, given, law, TIMES)[..., 0] for law in laws]


def test_two_runs():
    rng = np.random.default_rng(2)
    for _ in range(40):
        model = groups(rng)
        curves = Curves.drawn(rng, len(model.weight), zero_at_zero=False)
        load, given = pulled(rng, model)
        slow, creep, fast = curves.three(rng, model, load, given)
        assert np.all(slow <= creep + 1e-6)
        assert np.all(creep <= fast + 1e-6)
        assert (fast - slow).max() > 1e-3
        ends = [
            model.displacement(over(TIMES, load), run[..., None] + over(TIMES, given))
            for run in (slow, creep, fast)
        ]
        assert np.all(ends[0] <= ends[1] + 1e-6)
        assert np.all(ends[1] <= ends[2] + 1e-6)


def equivalent_damage(times, creep, ductility):
    """The damage of points with one stress, from their creep strains at these times."""
    middle = (ductility[1:] + ductility[:-1]) / 2
    steps = np.abs(np.diff(creep, axis=0)) / middle
    return np.concatenate([0 * steps[:1], np.cumsum(steps, axis=0)])


def test_two_runs_damage():
    rng, checked, turned = np.random.default_rng(3), 0, 0
    while checked < 30:
        count = int(rng.integers(2, 5))
        shape = between(rng, 0.2, 3, (count, 1))
        shape[0] *= rng.integers(2)
        model = one_stress(between(rng, 0.1, 1, count), between(rng, 0.3, 3, count), shape)
        load, given = pulled(rng, model, steady=True)
        if model.stress(load(0), given(0)).min() < 0:
            continue
        checked += 1
        curves = Curves.drawn(rng, count, zero_at_zero=True)
        slow, creep, fast = curves.three(rng, model, load, given)
        assert model.stress(load(0), creep[..., None] + given(0)).min() >= -1e-6
        least = between(rng, 0.1, 1, count)
        ductility = least * (1 + rng.uniform(0, 2) * np.sin(9 * TIMES) ** 2)[:, None]
        assert np.all(equivalent_damage(TIMES, creep, ductility) <= fast / least + 1e-5)
        assert np.all(equivalent_damage(TIMES, creep, 0 * ductility + least) >= slow / least - 1e-5)
    # under any load, at the points that never creep back
    for _ in range(40):
        model = groups(rng)
        points = len(model.weight)
        curves = Curves.drawn(rng, points, zero_at_zero=False)
        load, given = pulled(rng, model)
        slow, creep, fast = curves.three(rng, model, load, given)
        forward = np.all(np.diff(creep, axis=0) >= 0, axis=0)
        damage = equivalent_damage(TIMES, creep, np.ones_like(creep))
        assert np.all((damage <= fast + 1e-5)[:, forward])
        assert np.all((damage >= slow - 1e-5)[:, forward])
        turned += np.sum(damage[-1] > fast[-1] + 1e-2)
    assert turned > 5  # where a point creeps back, everything fast is often not the worst case


def redistribution(model):
    weight, modulus, shape = model.weight, 1 / model.soft[:, 0, 0], model.shape[:, 0]
    return (
        shape @ np.linalg.inv((shape.T * weight * modulus) @ shape) @ (shape.T * weight * modulus)
    )


def directions(points):
    return (np.array(signs) for signs in itertools.product((1.0, -1.0), repeat=points))


def two_materials(model, signs, law, first, load, time, faster=3.0):
    """The creep strains, in the chosen directions, of a material and of one that creeps `faster`
    at the point `first`, a short time after loading."""
    factor = np.where(np.arange(len(signs)) == first, faster, 1.0)
    turned = one_stress(model.weight, 1 / model.soft[:, 0, 0], signs[:, None] * model.shape[:, 0])
    runs = [
        creep_run(
            turned,
            lambda _time: load,
            lambda _time: np.zeros((len(signs), 1)),
            lambda stress, _time, _creep, own=own: own[:, None] * law(stress),
            np.array([0, time]),
        )[-1, :, 0]
        for own in (np.ones(len(signs)), factor)
    ]
    return runs, turned.stress(load, np.zeros((len(signs), 1)))[:, 0]


def unloads(matrix):
    """The pair of points of which one unloads the other most when it creeps."""
    away = np.where(np.eye(len(matrix)) > 0, 0, matrix)
    return np.unravel_index(away.argmin(), away.shape)


def test_exactly():
    rng, answers = np.random.default_rng(4), []
    for case in range(60):
        model = groups(rng) if case % 2 else bars(rng, int(rng.integers(2, 6)), 2)
        matrix = redistribution(model)
        points = len(matrix)
        turned = [signs[:, None] * matrix * signs for signs in directions(points)]
        # in the first directions: a pair with R_ij < 0 breaks the two runs of some band
        i, j = unloads(matrix)
        if matrix[i, j] < -1e-6:
            load = model.shape[j, 0]
            (usual, faster), start = two_materials(
                model, np.ones(points), lambda s: s, j, load, 1e-2
            )
            assert start[j] > 0
            assert faster[i] < usual[i]  # the usual one is slow at j and below the slow run at i
        # the right directions exist just when every group of coupled points has one displacement
        coupled = np.linalg.matrix_power(np.abs(matrix) > 1e-9, points) > 0
        alone = all(
            np.linalg.matrix_rank(matrix[np.ix_(group, group)], tol=1e-9) <= 1 for group in coupled
        )
        expected = any(np.min(m) >= -1e-9 for m in turned)
        assert alone == expected
        answers.append(expected)
    assert 15 < sum(answers) < 50


def test_slower():
    rng = np.random.default_rng(5)
    laws = [lambda s: s, np.sinh, lambda s: np.abs(s) * s, lambda s: s + s**3]
    checked = 0
    while checked < 60:
        points = int(rng.integers(2, 6))
        model = bars(rng, points, int(rng.integers(1, 3)))
        signs = rng.choice([1.0, -1.0], points)
        matrix = signs[:, None] * redistribution(model) * signs
        load = rng.normal(size=model.shape.shape[2])
        i, j = unloads(matrix)
        if matrix[i, j] > -0.02:
            continue
        law, more = laws[checked % 4], between(rng, 1.1, 5)
        (usual, faster), start = two_materials(model, signs, law, j, load, 1e-2, more)
        if start[j] < 0.1 or abs(start[i]) < 0.1:
            continue
        checked += 1
        assert usual[i] > faster[i]
    for _ in range(60):  # sections that stretch and bend, with three depths or more
        depth = np.sort(rng.uniform(-1, 1, int(rng.integers(3, 6))))
        shape = np.column_stack([np.ones(len(depth)), depth])
        points = len(depth)
        beam = one_stress(between(rng, 0.1, 1, points), between(rng, 0.3, 3, points), shape)
        matrix = redistribution(beam)
        assert all(np.min(s[:, None] * matrix * s) < 0 for s in directions(points))


def test_fibres():
    rng = np.random.default_rng(6)
    for _ in range(60):
        n, k = between(rng, 0.2, 20), rng.uniform(0, 0.95)

        def bent(extra, n=n, k=k):
            """How far the three steady rates are from a straight line."""
            outer = (1 + extra) ** n
            return outer - 2 * (1 - 2 * extra) ** n + k * outer

        extra = brentq(bent, -0.4, 0.5)
        ratio = (2 / (1 + k)) ** (1 / n)
        assert extra == pytest.approx((ratio - 1) / (1 + 2 * ratio), abs=1e-9)
        assert (1 + extra) ** n > 1
    three = one_stress(np.ones(3), np.ones(3), np.array([[1.0, 1], [1, 0], [1, -1]]))
    for k in (0.0, 0.3, 0.9):
        load, nothing, times = np.array([3.0, 0]), np.zeros((3, 1)), np.linspace(0, 40, 401)
        creep = creep_run(three, held(load), held(nothing), slowed(np.array([1, 1, k])), times)
        assert np.all(creep[1:, 0, 0] > times[1:])
        assert three.stress(load, creep[-1])[0, 0] == pytest.approx(6 / (5 + k), abs=1e-6)


# One run


@dataclass
class Case:
    """A model under a load that comes and goes, a material in the band, and a trial that starts
    with creep strain and creeps in some way without a change of volume."""

    model: Model
    band: Mises
    load: np.ndarray  # at the TIMES
    given: np.ndarray
    creep: np.ndarray
    trial: np.ndarray
    trial_rate: np.ndarray
    question: np.ndarray  # the displacement P
    extra: float

    @classmethod
    def drawn(cls, rng, model, fastest=3.0):
        band = Mises.drawn(rng, len(model.weight), fastest=fastest)
        load, given = pulled(rng, model)
        creep = creep_run(model, load, given, band.material(rng), TIMES)
        # the trial follows another material, more or less
        other = band.material(rng)
        start, wrong = (
            deviators(rng, model, 0.1),
            deviators(rng, model, rng.choice([0, 0.1]) * fastest),
        )

        def rate(stress, time, strain):
            return other(stress, time, strain) + wrong * np.cos(3 * time)

        question, extra = asked(rng, model), between(rng, 0.03, 1)
        trial = creep_run(model, load, given, rate, TIMES, start)
        whole = model.stress(over(TIMES, load), trial + over(TIMES, given))
        speed = np.array([rate(*now) for now in zip(whole, TIMES, trial, strict=True)])
        return cls(
            model, band, over(TIMES, load), over(TIMES, given), creep, trial, speed, question, extra
        )

    @classmethod
    def best(cls, rng, model):
        """One linear creep law, and the trial that is the truth plus `extra` times the backward run
        of the question. That run is a run of the same law under the unit load, read backwards."""
        speed = between(rng, 0.3, 3, len(model.weight))
        band = Mises(speed, speed, np.ones(len(speed)), 0.0)
        load, given = pulled(rng, model)

        def law(stress, _time=0.0, _creep=None):
            return speed[:, None] * dev(stress)

        creep = creep_run(model, load, given, law, TIMES)
        question, extra = asked(rng, model), between(rng, 0.1, 1)
        back = creep_run(model, held(question), held(0 * creep[0]), law, TIMES)[::-1]
        loads, mismatch = over(TIMES, load), over(TIMES, given)
        rates = law(model.stress(loads, creep + mismatch)) - extra * law(
            model.stress(question, back)
        )
        trial = creep + extra * back
        return cls(model, band, loads, mismatch, creep, trial, rates, question, extra)

    @classmethod
    def near(cls, rng, model):
        """One creep law, a trial that is the truth, and a small `extra`."""
        middle, power = (
            between(rng, 0.3, 3, len(model.weight)),
            rng.uniform(1, 5, len(model.weight)),
        )
        band = Mises(middle, middle, power, 0.0)
        (load, given), law = pulled(rng, model), band.material(rng)
        creep = creep_run(model, load, given, law, TIMES)
        loads, mismatch = over(TIMES, load), over(TIMES, given)
        rates = law(model.stress(loads, creep + mismatch), 0.0, creep)
        return cls(model, band, loads, mismatch, creep, creep, rates, asked(rng, model), 1e-3)

    def gaps(self, load, harm=0.0):
        """The integral over time of the sum of the gaps, and how far it may be off."""
        stress = self.model.stress(load, self.trial + self.given)
        gap = self.band.gap(stress, self.trial_rate, TIMES, harm)
        return integral(TIMES, gap @ self.model.weight)

    def check_displacement(self):
        """The printed bound from above and, with -P in place of P, from below. The answer is how
        far the first is above the truth."""
        model, nothing = self.model, np.zeros_like(self.trial[0])
        found = model.displacement(self.load, self.creep + self.given)[-1] @ self.question
        for question in (self.question, -self.question):
            more = self.load + self.extra * question
            unit = model.stress(question, nothing)
            flexible = model.displacement(question, nothing) @ question
            assert flexible >= 0
            residual = model.stress(0 * question, self.trial[0])
            total, error = self.gaps(more)
            bound = (
                model.displacement(more, self.trial + self.given)[-1] @ question
                - self.extra * flexible
                + (total + model.energy(residual)) / self.extra
                - model.add(unit, self.trial[0])
            )
            sign = np.sign(question @ self.question)
            assert sign * found <= bound + error / self.extra
            if sign > 0:
                above = bound - found
        return above

    def check_damage(self, weight, ductility):
        """The harm of the least ductility, with `ductility >= 1` over it at each time and point.
        The answer is the share of the bound that the damage is."""
        share = 1.0 if self.creep.shape[-1] == 1 else np.sqrt(2 / 3)
        middle = (ductility[1:] + ductility[:-1]) / 2
        steps = share * size(np.diff(self.creep, axis=0)) / middle
        found = steps.sum(axis=0) @ (self.model.weight * weight)
        total, error = self.gaps(self.load, self.extra * share * weight)
        residual = self.model.stress(0 * self.question, self.trial[0])
        bound = (total + self.model.energy(residual)) / self.extra
        assert found <= bound + error / self.extra
        return found / bound


def test_one_run():
    rng = np.random.default_rng(7)
    for _ in range(25):
        points = int(rng.integers(1, 5))
        Case.drawn(rng, bars(rng, points, int(rng.integers(1, points + 1)))).check_displacement()
        # the bound can be exact, so nothing in it can be left out
        assert abs(Case.best(rng, bars(rng, 3, 2)).check_displacement()) < 2e-3


@pytest.mark.parametrize("dimension", [1, 2, 3])
def test_any_element(dimension):
    """For the displacement and, as the statement says, for the damage."""
    rng = np.random.default_rng(80 + dimension)
    for _ in range(6):
        case = Case.drawn(rng, solid(rng, dimension) if dimension > 1 else bars(rng, 4, 2))
        weight, brittle = rng.uniform(0, 3, len(case.model.weight)), np.ones(case.creep.shape[:2])
        case.check_displacement()
        case.check_damage(weight, brittle)
        assert abs(Case.best(rng, case.model).check_displacement()) < 5e-3
        assert Case.near(rng, case.model).check_damage(weight, brittle) > 0.95
        # where little creeps, the energy of the wrong start is most of the bound
        Case.drawn(rng, case.model, fastest=1e-3).check_damage(weight, brittle)


def test_damage():
    """The harm may depend on the stress as well, in any way and with either sign. The gap is
    searched for over a grid of stresses and the two edges, on which a harm that is linear in the
    rate is largest."""
    rng = np.random.default_rng(9)
    for _ in range(25):
        case = Case.drawn(rng, bars(rng, 3, 2))
        model, factors = case.model, rng.normal(size=(2, 3))

        def harm(stress, rate, factors=factors):
            return (factors[0] + factors[1] * np.cos(3 * stress)) * np.abs(rate)

        stress = model.stress(case.load, case.creep + case.given)[..., 0]
        rates = np.gradient(case.creep[..., 0], TIMES, axis=0)
        found, wrong = integral(TIMES, harm(stress, rates) @ model.weight)
        carried = model.stress(case.load, case.trial + case.given)[..., 0]
        speed, gap = case.trial_rate[..., 0], np.full(carried.shape, -np.inf)
        for x in np.linspace(-1, 1, 6001) * (6 + 4 * np.abs(carried).max()):
            for y in case.band.edges(np.abs(np.full(carried.shape, x)), TIMES):
                y = np.sign(x) * y
                gap = np.maximum(gap, (carried - x) * (y - speed) + case.extra * harm(x, y))
        total, error = integral(TIMES, gap @ model.weight)
        residual = model.energy(model.stress(0 * case.question, case.trial[0]))
        assert found <= (total + residual + error + 1e-3) / case.extra + wrong
        # a displacement is a harm too
        unit = model.stress(case.question, 0 * case.trial[0])
        moved = model.displacement(case.load, case.creep + case.given)[-1] @ case.question
        elastic = case.load[-1] @ model.displacement(case.question, 0 * case.trial[0])
        assert model.add(unit, case.creep[-1]) == pytest.approx(
            moved - elastic - model.add(unit, case.given[-1]), abs=1e-7
        )


def test_exhaustion():
    rng = np.random.default_rng(10)
    for number in range(16):
        case = Case.drawn(rng, solid(rng, 3) if number % 2 else bars(rng, 4, 2))
        stress = size(case.model.stress(case.load, case.creep + case.given))
        ductility = 1 + rng.uniform(0, 1) * np.sin(5 * stress + 9 * TIMES[:, None]) ** 2
        case.check_damage(rng.uniform(0, 3, len(case.model.weight)), ductility)
        close = Case.near(rng, case.model)
        assert close.check_damage(rng.uniform(0, 3, len(stress[0])), 0 * ductility + 1) > 0.95


def drawn_gap(rng, count, harm):
    """Trials of one solid point each, the band and the gap by the search over two numbers."""
    band = Mises.drawn(rng, count, steady=True)
    square = rng.normal(size=(2, count, 3, 3))
    stress, rate = ((square + square.swapaxes(2, 3)) / 2).reshape(2, count, 9)
    return band, stress, dev(rate), harm * rng.uniform(0, 1, count)


@pytest.mark.parametrize("harm", [0.0, 1.0], ids=["without harm", "with harm"])
def test_gap(harm):
    rng = np.random.default_rng(11)
    band, stress, rate, own = drawn_gap(rng, 40, harm)
    now = np.zeros(1)
    gap = band.gap(stress[None], rate[None], now, own)[0]

    def bracket(x, y, i):
        return np.sum((stress[i] - x) * (y - rate[i]), axis=-1) + own[i] * size(y)

    # (a) no pair of tensors in the band does better, and some pair does as well
    for i in range(40):

        def pair(x, place, i=i):
            low, high = (
                edge[..., i] for edge in band.edges(size(dev(x))[..., None] * np.ones(40), 0.0)
            )
            speed = (low + place * (high - low)) / np.maximum(size(dev(x)), 1e-300)
            return np.asarray(speed)[..., None] * dev(x)

        many = stress[i] + between(rng, 1e-2, 5, (4000, 1)) * rng.normal(size=(4000, 9))
        many = (many + many.reshape(-1, 3, 3).swapaxes(1, 2).reshape(-1, 9)) / 2
        place = rng.choice([0.0, 0.3, 1.0], 4000)
        found = bracket(many, pair(many, place), i)
        assert found.max() <= gap[i] + 1e-9
        ends = [
            minimize(
                lambda x, edge=edge, i=i: -bracket(x, pair(x, edge), i),
                many[np.where(place == edge, found, -np.inf).argmax()],
                options={"gtol": 1e-9},
            ).fun
            for edge in (0.0, 1.0)
        ]
        assert -min(ends) == pytest.approx(gap[i], rel=1e-4, abs=1e-6)
        # (b) plane stress: the element knows the three rates in its plane only
        plane = np.array([1.0, 1, 0, 1, 1, 0, 0, 0, 0])
        flat = band.gap((plane * stress)[None], rate[None], now, own)[0][i]
        x = plane * many
        y = pair(x, place)
        inside = np.sum((plane * stress[i] - x) * plane * (y - rate[i]), axis=-1) + own[i] * size(y)
        assert inside.max() <= flat + 1e-9
    # (c) one curve, and a trial that follows it
    single = Mises(band.low, band.low, band.power, 0.0)
    follows = (band.low * size(dev(stress)) ** (band.power - 1))[:, None] * dev(stress)
    np.testing.assert_allclose(single.gap(stress[None], follows[None], now), 0, atol=1e-7)
    # (d) along a step the gap stays below the line between its ends
    later = stress + rng.normal(size=(1, 9)) * np.eye(3).ravel() + deviators(rng, solid(rng, 3, 40))
    share = np.linspace(0, 1, 21)[:, None, None]
    steps = band.gap(stress + share * (later - stress), 0 * share + rate, np.zeros(21), own)
    line = steps[0] + share[..., 0] * (steps[-1] - steps[0])
    assert np.all(steps <= line + 1e-7)


# A body without a mesh


class Polynomial:
    """A polynomial in three variables at most, with its derivatives."""

    def __init__(self, factors):
        self.factors = factors

    def __call__(self, points):
        powers = np.indices(self.factors.shape).reshape(self.factors.ndim, -1).T
        return np.prod(points[:, None, :] ** powers, axis=2) @ self.factors.ravel()

    def slope(self, axis):
        first = np.moveaxis(self.factors, axis, 0)
        lower = np.arange(1, len(first)).reshape(-1, *[1] * (first.ndim - 1)) * first[1:]
        return Polynomial(np.moveaxis(lower, 0, axis))


def quadrature(edges):
    """Gauss points and weights in a block, exact for the polynomials used here."""
    points, weights = np.polynomial.legendre.leggauss(6)
    along = [(a + b) / 2 + (b - a) / 2 * points for a, b in edges]
    share = [(b - a) / 2 * weights for a, b in edges]
    grid = np.stack(np.meshgrid(*along, indexing="ij"), axis=-1).reshape(-1, len(edges))
    return grid, np.prod(np.stack(np.meshgrid(*share, indexing="ij")), axis=0).ravel()


def works(edges, stress, moved, leave_out=()):
    """The work of the stress on the strain in a block, and that of the force that it balances and
    of the tractions on its faces but those left out."""
    size_, points_weights = len(edges), quadrature(edges)
    points, weights = points_weights
    inner = outer = 0.0
    for i in range(size_):
        push = -sum(stress[i][j].slope(j)(points) for j in range(size_))
        outer += weights @ (push * moved[i](points))
        for j in range(size_):
            strain = (moved[i].slope(j)(points) + moved[j].slope(i)(points)) / 2
            inner += weights @ (stress[i][j](points) * strain)
            for side in (0, 1):
                if (j, side) in leave_out:
                    continue
                rest = [edge for axis, edge in enumerate(edges) if axis != j]
                on_face, area = quadrature(rest) if rest else (np.zeros((1, 0)), np.ones(1))
                face = np.insert(on_face, j, edges[j][side], axis=1)
                outer += (2 * side - 1) * area @ (stress[i][j](face) * moved[i](face))
    return inner, outer


@pytest.mark.parametrize("dimension", [1, 2, 3])
def test_weak_form(dimension):
    rng = np.random.default_rng(12)

    def drawn():
        return Polynomial(rng.normal(size=(3,) * dimension))

    def vanishing(first, at):
        """This polynomial plus one that is zero on the shared face, where the first variable is
        `at`."""
        extra = rng.normal(size=(3,) * dimension)
        extra[2] = 0
        times_x = np.roll(extra, 1, axis=0)
        return Polynomial(first.factors + times_x - at * extra)

    for _ in range(10):
        lower, shared, upper = np.cumsum(rng.uniform(0.3, 1, 3))
        others = [tuple(np.cumsum(rng.uniform(0.3, 1, 2))) for _ in range(dimension - 1)]
        stress = [[drawn() for _ in range(dimension)] for _ in range(dimension)]
        stress = [
            [stress[min(i, j)][max(i, j)] for j in range(dimension)] for i in range(dimension)
        ]
        moved = [drawn() for _ in range(dimension)]
        inner, outer = works([(lower, shared), *others], stress, moved)
        assert inner == pytest.approx(outer, rel=1e-9, abs=1e-9)
        # a second block, with the same traction on the shared face and other stresses beside it
        beyond = [
            [vanishing(stress[i][j], shared) if 0 in (i, j) else drawn() for j in range(dimension)]
            for i in range(dimension)
        ]
        beyond = [
            [beyond[min(i, j)][max(i, j)] for j in range(dimension)] for i in range(dimension)
        ]
        on = [vanishing(part, shared) for part in moved]
        first = works([(lower, shared), *others], stress, moved, {(0, 1)})
        second = works([(shared, upper), *others], beyond, on, {(0, 0)})
        assert first[0] + second[0] == pytest.approx(first[1] + second[1], rel=1e-8, abs=1e-8)


def test_body():
    """The section of a beam as a body: a modulus, a creep rate and creep strains that vary through
    the depth, with integrals by Gauss's rule. Both sides of the two bounds hardly change when there
    are twice as many points, and the bounds hold."""
    rng = np.random.default_rng(13)
    for _ in range(3):
        share, wave, turn = rng.uniform(0.1, 0.6), rng.uniform(1, 6), rng.uniform(2, 8)
        pull, bend, question = 0.4 * rng.normal(size=(3, 2))
        extra, sides = between(rng, 0.1, 1), []
        for count in (16, 32):
            depth, weight = np.polynomial.legendre.leggauss(count)
            shape = np.column_stack([np.ones(count), depth])
            model = one_stress(weight, 1 + share * np.sin(wave * depth), shape)
            times = np.stack([np.ones(len(TIMES)), np.sin(turn * TIMES)], axis=1)
            loads, nothing = times @ np.stack([pull, bend]), np.zeros((count, 1))
            start = 0.1 * np.cos(3 * depth)[:, None]
            creep, trial = (
                creep_run(model, along(loads), held(nothing), slowed(own, 3), TIMES, begin)
                for own, begin in ((1 + 0.5 * np.sin(4 * depth), 0.0), (np.ones(count), start))
            )
            speed = model.stress(over(TIMES, along(loads)), trial) ** 3
            band = Mises(np.full(count, 0.4), np.full(count, 1.6), np.full(count, 3.0), 0.0)
            case = Case(model, band, loads, 0 * creep, creep, trial, speed, question, extra)
            case.check_displacement()
            case.check_damage(np.where(depth > 0.5, 1.0, 0.0), np.ones((len(TIMES), count)))
            moved = model.displacement(loads, creep)[-1] @ question
            sides.append([moved, case.gaps(loads + extra * question)[0]])
        np.testing.assert_allclose(*sides, rtol=1e-2, atol=1e-3)


def test_weak_damage():
    rng = np.random.default_rng(14)
    for _ in range(10):
        case = Case.drawn(rng, solid(rng, 3))
        weight = rng.uniform(0, 3, len(case.model.weight))
        case.check_damage(weight, 1 + rng.uniform(0, 1, case.creep.shape[:2]))
        # two fields of damage that differ somewhere: the weight of some region tells them apart
        volume = between(rng, 0.1, 1, 50)
        one = rng.uniform(0, 1, 50)
        other = one + rng.normal(size=50) * (rng.uniform(size=50) < 0.1)
        regions = [1.0 * (one > other), 1.0 * (one < other)]
        told = max(abs(volume * region @ (one - other)) for region in regions)
        assert (told > 0) == np.any(one != other)


# Metal that yields


class Collapse(Exception):
    """The load is more than the metal can carry, so it has no history."""


@dataclass
class Metal:
    """A creeping metal that yields where the deviator of `stress - hardening * plastic` reaches
    `limit(time)`, at each point."""

    model: Model
    hardening: np.ndarray
    limit: Fields

    def __post_init__(self):
        points, parts, displacements = self.model.shape.shape
        units = np.eye(points * parts).reshape(-1, points, parts)
        relaxed = self.model.stress(np.zeros(displacements), units)
        self.relaxed = relaxed.reshape(points * parts, -1).T
        self.step = 1 / (
            np.linalg.norm(self.model.stiff, 2, axis=(1, 2)).max() + self.hardening.max()
        )

    def flow(self, elastic, creep, plastic, limit):
        """The plastic strain after a step: it changes by as little as keeps the stress inside,
        along the deviator. This is the least point of a convex function, found by proximal steps.
        There is none if the metal cannot carry the load."""
        found, ahead, speed = plastic, plastic, 1.0
        for _ in range(4000):
            stress = elastic + (self.relaxed @ (creep + ahead).ravel()).reshape(elastic.shape)
            back = dev(stress - self.hardening[:, None] * ahead)
            change = ahead + self.step * back - plastic
            length = size(change)
            keep = np.maximum(1 - self.step * limit / np.maximum(length, 1e-300), 0)
            new = plastic + keep[:, None] * change
            moved = np.abs(new - found).max()
            faster = (1 + np.sqrt(1 + 4 * speed**2)) / 2
            restart = np.sum((ahead - new) * (new - found)) > 0
            ahead = new if restart else new + (speed - 1) / faster * (new - found)
            found, speed = new, 1.0 if restart else faster
            if moved < 1e-12:
                return found
        raise Collapse

    def run(self, load, given, rate, times, creep, plastic):
        """Stress, creep strain, creep rate and plastic strain at these times. The plastic strain
        at the start is brought to the yield surface first."""
        stress, history = None, []
        for step, time in enumerate(times):
            if step:
                creep = creep + (time - times[step - 1]) * history[-1][2]
            elastic = self.model.stress(load(time), given(time))
            plastic = self.flow(elastic, creep, plastic, self.limit(time))
            stress = self.model.stress(load(time), given(time) + creep + plastic)
            history.append((stress, creep, rate(stress, time, creep), plastic))
        return [np.array(part) for part in zip(*history, strict=True)]


FEW = np.linspace(0, 1, 121)


def metal_case(rng, number):
    """A model, its hardening, and the least and greatest yield value as functions of time."""
    model = solid(rng, 3, 3, 1) if number % 2 else bars(rng, 3, 1)
    points = len(model.weight)
    hardening = between(rng, 0.05, 1, points) * rng.integers(0, 2, points)
    least, wave = rng.uniform(0.6, 1.2, points), rng.uniform(0, 6)

    def low(time):
        return least * (1 + 0.2 * np.sin(wave * time))

    return model, hardening, low


def wandering(rng, model, hardening, load, given, creep, plastic, low):
    """A plastic strain for a trial that flows in other directions too, as far as its stress stays
    within the least yield value."""
    aside = (
        deviators(rng, model, rng.integers(0, 2))[None]
        * np.sin(rng.uniform(1, 6) * FEW)[:, None, None]
    )
    least = np.array([low(time) for time in FEW])
    for part in (0.3, 0.1, 0.03, 0.0):
        changed = plastic + part * aside
        stress = model.stress(load, given + creep + changed)
        if np.all(size(dev(stress - hardening[:, None] * changed)) <= least * (1 + 1e-6)):
            return changed, stress
    raise AssertionError("the trial does not keep within the yield value")


def yield_case(rng, number):
    """The two bounds for a metal and for two trials, from starts of their own. In one case of
    three the trial is the metal itself and `extra` is small, so the bound on the damage is close.
    In another the metal hardly creeps, so what the flow of the trial costs is most of the bound.
    The answer is how much the metal flows, and the share of the bound that its damage is."""
    model, hardening, low = metal_case(rng, number)
    points, parts, _ = model.shape.shape
    near, quiet = number % 3 == 0, number % 3 == 1
    wide, place = rng.uniform(0, 0.0 if near else 0.5, points), rng.uniform(0, 1, points)
    slow = {"fastest": 1e-3 if quiet else 0.5, "powers": (1.0, 2.0, 3.0)}
    band, (load, _) = Mises.drawn(rng, points, **slow), pulled(rng, model, 0.4 if quiet else 0.8)
    given = pulled(rng, model, 0.1 if quiet else 2.5)[1]
    metal = Metal(model, hardening, lambda time: low(time) * (1 + place * wide))
    starts = [[deviators(rng, model, 0.2) for _ in range(2)] for _ in range(2)]
    material = band.material(rng)
    _, creep, _, plastic = metal.run(load, given, material, FEW, *starts[0])
    question, extra = asked(rng, model), between(rng, 0.1, 0.5)
    if near:
        extra, starts[1] = 0.1, starts[0]
    share = 1.0 if parts == 1 else np.sqrt(2 / 3)
    weight = rng.uniform(0, 2, points)
    loads, mismatch = over(FEW, load), over(FEW, given)
    most = np.array([low(time) * (1 + wide) for time in FEW])
    for push, harm in ((0.0, extra * share * weight), (extra, 0.0)):
        trial = Metal(model, hardening, lambda time: (1.0 if near else 0.8) * low(time))
        _, hat_creep, hat_rate, hat = trial.run(
            lambda time, push=push: load(time) + push * question,
            given,
            material if near else band.material(rng),
            FEW,
            *starts[1],
        )
        more = loads + push * question
        if near:
            stress = model.stress(more, hat_creep + hat + mismatch)
        else:
            hat, stress = wandering(rng, model, hardening, more, mismatch, hat_creep, hat, low)
        gap = np.trapezoid(band.gap(stress, hat_rate, FEW, harm) @ model.weight, FEW)
        # what the flow costs: the most the metal can resist it with, less its own work
        change = np.diff(hat, axis=0)
        own = np.sum((stress - hardening[:, None] * hat)[1:] * change, axis=-1)
        cost = ((most[1:] * size(change) - own) @ model.weight).sum()
        assert cost >= -1e-6
        before = hat_creep[0] + hat[0] - creep[0] - plastic[0]
        stored = model.weight * hardening @ size(hat[0] - plastic[0]) ** 2 / 2
        total = (gap + cost + model.energy(model.stress(0 * question, before)) + stored) / extra
        if push:
            found, reached = (
                model.displacement(force[-1], strain[-1] + mismatch[-1]) @ question
                for force, strain in ((loads, creep + plastic), (more, hat_creep + hat))
            )
            flexible = model.displacement(question, 0 * before) @ question
            unit = model.stress(question, 0 * before)
            bound = reached - extra * flexible + total - model.add(unit, before)
        else:
            steps = share * size(np.diff(creep, axis=0)).sum(axis=0)
            found, bound = steps @ (model.weight * weight), total
            spent = found / bound
        assert found <= bound + 0.01 * abs(bound)  # the error of the time steps
    return size(np.diff(plastic, axis=0)).sum(), spent


def test_yield():
    rng, cases = np.random.default_rng(15), []
    for number in range(30):
        with suppress(Collapse):
            cases.append(yield_case(rng, number))
    flow, spent = np.array(cases).T
    assert sum(flow > 0.1) >= 10
    assert max(spent[flow > 0.1]) > 0.5


def steady_metal(rng, number, loaded):
    """A metal under a steady load, or none, and steady temperatures, and its history."""
    model, hardening, low = metal_case(rng, number)
    points, parts, displacements = model.shape.shape
    band = Mises.drawn(rng, points, steady=True, fastest=rng.choice([0.5, 5]), powers=(1, 2, 3))
    load, given = rng.normal(size=displacements) * loaded, rng.normal(size=(points, parts))
    starts = [deviators(rng, model), deviators(rng, model) * rng.integers(0, 2)]
    top = np.abs(model.stress(load, given + sum(starts))).max()
    load, given, *starts = (part / top for part in (load, given, *starts))
    metal = Metal(model, hardening, low)
    material = band.material(rng)
    history = metal.run(lambda _t: load, lambda _t: given, material, FEW, *starts)
    stored = model.weight * hardening @ size(history[3][0]) ** 2 / 2
    return model, band, low, load, history, stored


def test_steady():
    rng, checked, close = np.random.default_rng(16), 0, []
    while checked < 24:
        model, band, low, load, (stress, creep, _, _), stored = steady_metal(rng, checked, 1)
        points, parts, _ = model.shape.shape
        balanced = model.stress(load, deviators(rng, model, rng.choice([0, 0.1])))
        if np.any(size(dev(balanced)) > np.min([low(t) for t in FEW], axis=0)):
            continue
        checked += 1
        share = 1.0 if parts == 1 else np.sqrt(2 / 3)
        weight = rng.uniform(0, 2, points)
        done = (share * size(np.diff(creep, axis=0)).sum(axis=0)) @ (model.weight * weight)
        start = model.energy(stress[0] - balanced) + stored
        extra = np.geomspace(1e-2, 10, 40)[:, None]
        still = np.zeros((40, points, parts))
        gap = band.gap(still + balanced, still, np.zeros(40), extra * share * weight)
        bounds = (gap @ model.weight + start) / extra[:, 0]
        assert np.all(done <= 1.01 * bounds)
        close.append(done / bounds.min())
    assert max(close) > 0.6


def test_locked_in():
    rng, share_spent, close = np.random.default_rng(17), [], []
    for number in range(40):
        model, band, _, _, (stress, creep, _, _), stored = steady_metal(rng, number, 0)
        parts = model.shape.shape[1]
        energy = model.energy(stress[0]) + stored
        middle = (stress[1:] + stress[:-1]) / 2
        done = model.add(middle, np.diff(creep, axis=0)).sum()
        assert done <= 1.01 * energy
        share_spent.append(done / energy)
        # (b) the fastest curve of the points, for the von Mises stress and the equivalent rate
        to_stress, to_rate = (1.0, 1.0) if parts == 1 else (np.sqrt(3 / 2), np.sqrt(2 / 3))
        inside = rng.integers(0, 2, len(model.weight))
        inside[rng.integers(len(inside))] = 1
        volume = model.weight @ inside
        strain = to_rate * size(np.diff(creep, axis=0)).sum(axis=0)
        mean = model.weight * inside @ strain / volume
        level = np.geomspace(1e-2, 10, 60)
        _, high = band.edges(level[:, None] / to_stress * np.ones(len(inside)), np.zeros(60))
        limits = energy / (level * volume) + to_rate * high.max(axis=1)
        assert np.all(mean <= 1.01 * limits)
        close.append(mean / limits.min())
    assert max(share_spent) > 0.8
    assert max(close) > 0.3


def faster_case(rng, number):
    model, hardening, low = metal_case(rng, number)
    points, parts, displacements = model.shape.shape
    given, load = 0.5 * rng.normal(size=(points, parts)), 0.4 * rng.normal(size=displacements)
    power, factor = rng.choice([1.0, 2.0, 3.0], points), between(rng, 0.05, 0.5, points)
    times = between(rng, 0.2, 5)
    starts = deviators(rng, model, 0.5), deviators(rng, model, 0.5)
    metal = Metal(model, hardening, held(low(0.0)))

    def ran(speed, grid):
        def rate(stress, _time, _creep):
            return speed * (factor * size(dev(stress)) ** (power - 1))[:, None] * dev(stress)

        return metal.run(held(load), held(given), rate, grid, *starts)

    # other time steps in each, so the two agree only if the statement is right
    first = ran(1.0, times * np.linspace(0, 1, 481))
    second = ran(times, np.linspace(0, 1, 321))
    firm = hardening > 0
    for part, at in ((0, slice(None)), (1, firm), (3, firm)):  # stress, creep, plastic strain
        one, other = first[part][::3][:, at], second[part][::2][:, at]
        np.testing.assert_allclose(one, other, atol=0.02 * (1 + np.abs(one).max(initial=0)))
    return size(first[3][-1] - first[3][0]).max()


def test_faster():
    rng, flows = np.random.default_rng(18), []
    for number in range(16):
        with suppress(Collapse):
            flows.append(faster_case(rng, number))
    assert len(flows) >= 10
    assert max(flows) > 0.01


# The tube, lives, a held bar and a layer


def tube_run(inner, outer, modulus, law, pressure, times):
    """A long tube from its equations: a radial displacement C/r, no axial strain, no change of
    volume, and equilibrium. `law` is the equivalent creep rate from the von Mises stress, the time
    and the creep strain. The strains are the radial, hoop and axial ones."""
    points, weights = np.polynomial.legendre.leggauss(16)
    radius = (inner + outer) / 2 + (outer - inner) / 2 * points
    weights = (outer - inner) / 2 * weights
    form = (len(radius), 3)
    stretch = np.column_stack([-1 / radius**2, 1 / radius**2, 0 * radius])

    def deviator(time, creep):
        """The deviator of the stress, which is 2 E / 3 times the elastic strain."""
        rest = 2 * modulus / 3 * (creep[:, 1] - creep[:, 0])
        unit = 2 * modulus / 3 * (stretch[:, 1] - stretch[:, 0])
        bore = (pressure(time) + weights @ (rest / radius)) / (weights @ (unit / radius))
        return 2 * modulus / 3 * (bore * stretch - creep), bore

    def slope(time, state):
        creep = state.reshape(form)
        stress, _ = deviator(time, creep)
        mises = np.sqrt(1.5) * size(stress)
        speed = 1.5 * law(mises, time, creep) / np.maximum(mises, 1e-300)
        return (speed[:, None] * stress).ravel()

    span = times[[0, -1]]
    done = solve_ivp(slope, span, np.zeros(3 * len(radius)), "LSODA", times, rtol=1e-9, atol=1e-11)
    creep = done.y.T.reshape(-1, *form)
    stress, bore = zip(*(deviator(t, c) for t, c in zip(times, creep, strict=True)), strict=True)
    return radius, weights, creep, np.array(stress), np.array(bore)


def tube_between(rng, inner, outer, modulus):
    """A material between two power laws, under a pressure that may change its sign, against the
    slow and the fast run."""
    power, factor, shift = rng.choice([1.0, 3.0, 5.0]), rng.uniform(1.2, 3), rng.uniform(0, 6)
    swing, wave = rng.uniform(0, 3), rng.uniform(1, 9)

    def pressure(time):
        return 0.5 * (1 + swing * np.sin(wave * time))

    def law(mises, time, creep):
        return mises**power * factor ** np.sin(9 * time + 20 * creep[:, 1] + shift)

    radius, weights, creep, stress, bore = tube_run(inner, outer, modulus, law, pressure, TIMES)
    # the axial stress is halfway, the volume is kept, and the hoop strain falls with r^2
    np.testing.assert_allclose(stress[..., 2], 0, atol=1e-8)
    np.testing.assert_allclose(creep.sum(axis=-1), 0, atol=1e-8)
    across = stress[..., 1] - stress[..., 0]
    pressures = np.array([pressure(t) for t in TIMES])
    np.testing.assert_allclose((across / radius) @ weights, pressures, atol=1e-9)
    mises = np.sqrt(1.5) * size(stress)
    np.testing.assert_allclose(mises, np.sqrt(3) / 2 * np.abs(across), atol=1e-7)
    # the axial force: sigma_z = sigma_r + across / 2, and sigma_r from the bore on
    grid = np.linspace(inner, outer, 4001)
    last = np.polynomial.legendre.Legendre.fit(radius, across[-1], 15)(grid)
    steps = np.diff(grid) * (last[1:] / grid[1:] + last[:-1] / grid[:-1]) / 2
    radial = -pressures[-1] + np.concatenate([[0], np.cumsum(steps)])
    assert radial[-1] == pytest.approx(0, abs=1e-4)
    axial = np.trapezoid(2 * np.pi * grid * (radial + last / 2), grid)
    assert axial == pytest.approx(np.pi * inner**2 * pressures[-1], abs=1e-3)
    # the hoop creep strain, and the hoop strain by its size at the bore
    slow, fast = (
        signed_tube(inner, outer, modulus, power, factor, signed, pressure) for signed in (-1, 1)
    )
    for part, own in enumerate((creep[..., 1], bore)):
        assert np.all(slow[part] <= own + 1e-6)
        assert np.all(own <= fast[part] + 1e-6)


def test_tube():
    rng = np.random.default_rng(19)
    for _ in range(6):
        inner, modulus = between(rng, 0.5, 2), between(rng, 0.3, 3)
        outer = inner * rng.uniform(1.1, 3)
        tube_between(rng, inner, outer, modulus)
        n, load = between(rng, 0.7, 5), between(rng, 0.3, 1)
        radius, _, _, stress, _ = tube_run(
            inner, outer, modulus, lambda s, _t, _c, n=n: s**n, held(load), np.array([0, 3e3])
        )
        at_bore = np.sqrt(1.5) * size(stress[-1]) * (radius / inner) ** (2 / n)
        printed = np.sqrt(3) * load / n / (1 - (outer / inner) ** (-2 / n))
        np.testing.assert_allclose(at_bore, printed, rtol=1e-6)  # the state is steady by then


def signed_tube(inner, outer, modulus, power, factor, signed, pressure):
    """The slow or the fast run of the tube, as a structure with the one stress `hoop - radial`
    at each radius, the modulus 4 E / 3 and the strain 1 / r^2 per unit displacement."""
    points, weights = np.polynomial.legendre.leggauss(16)
    radius = (inner + outer) / 2 + (outer - inner) / 2 * points
    weights = (outer - inner) / 2 * weights * radius
    model = one_stress(weights, np.full(16, 4 * modulus / 3), (1 / radius**2)[:, None])

    def rate(stress, _time, _creep):
        speed = np.sqrt(3) / 2 * (np.sqrt(3) / 2 * np.abs(stress)) ** power
        return np.sign(stress) * speed * factor ** (signed * np.sign(stress))

    nothing = np.zeros((16, 1))
    creep = creep_run(model, lambda t: np.array([pressure(t)]), lambda _t: nothing, rate, TIMES)
    loads = np.array([[pressure(t)] for t in TIMES])
    return creep[..., 0], model.displacement(loads, creep)[:, 0]


def when(strain, limit):
    """The first of the TIMES at which a strain has reached a limit, or infinity."""
    reached = np.flatnonzero(strain >= limit)
    return TIMES[reached[0]] if len(reached) else np.inf


def test_life():
    """At a point of a structure that two runs bound, with a limit for each of two mechanisms."""
    rng, ordered, both = np.random.default_rng(20), 0, 0
    for _ in range(60):
        model = groups(rng)
        points = len(model.weight)
        curves = Curves.drawn(rng, points, zero_at_zero=True)
        load, given = pulled(rng, model)
        point = int(rng.integers(points))
        slow, creep, fast = (run[:, point] for run in curves.three(rng, model, load, given))
        slow, fast = slow - 1e-6, fast + 1e-6  # the error of the runs
        top = max(slow.max(), 0.2 * fast.max(), 1e-3)
        limits = np.sort(rng.uniform(0, 1, (2, 2)), axis=1) * top * [[0.5], [3]]
        true = rng.uniform(limits[:, 0], limits[:, 1])  # between the least and the most of each
        lives = [when(creep, limit) for limit in true]
        for (least, most), life in zip(limits, lives, strict=True):
            assert when(fast, least) <= life <= when(slow, most)
            both += np.isfinite(life)
        if when(slow, limits[0, 1]) < when(fast, limits[1, 0]):
            ordered += 1
            assert lives[0] < lives[1]
    assert ordered >= 5
    assert both >= 20


def solved(slope, count):
    """The solution at the TIMES that starts from zero."""
    return solve_ivp(slope, (0, 1), np.zeros(count), "LSODA", TIMES, rtol=1e-10, atol=1e-12).y


def held_case(rng):
    """A bar held at a fixed length whose creep hardens with strain, with any delayed strain that
    stays between zero and another one and grows no faster than that."""
    start, modulus, power = between(rng, 0.5, 2), between(rng, 0.3, 3), rng.choice([1, 3, 5])
    low, high = np.sort(between(rng, 0.3, 5, 2))
    soften, speeds, shift = rng.uniform(0, 5), rng.uniform(-9, 9, 3), rng.uniform(0, 6)
    parts, delays = 0.2 * rng.uniform(0, 1, 3), between(rng, 0.05, 2, 3)

    def most(time):
        """The other delayed strain, and its rate."""
        decay = np.exp(-time / delays)
        return parts @ (1 - decay), parts @ (decay / delays)

    def curve(factor, stress, creep):
        return factor * np.sign(stress) * np.abs(stress) ** power / (1 + soften * abs(creep))

    def bar(time, state):
        creep, delayed = state
        stress = start - modulus * (creep + delayed)
        slow, fast = np.sort([curve(factor, stress, creep) for factor in (low, high)])
        place = 0.5 + 0.5 * np.sin(speeds @ [stress, time, creep] + shift)
        grows = most(time)[1] * (1 - 3 * np.sin(speeds[1] * time) ** 2)
        return [slow + place * (fast - slow), max(grows, -20 * delayed)]

    def edge(pulled_by, pushed_by):
        """The creep strain of a run on one curve, which creeps faster or more slowly than the
        other according to the sign of its stress."""

        def slope(time, state):
            stress = start - modulus * (state[0] + most(time)[0])
            return [curve(pulled_by if stress > 0 else pushed_by, stress, state[0])]

        return solved(slope, 1)[0]

    ceiling = np.array([most(time)[0] for time in TIMES])
    creep, delayed = solved(bar, 2)
    assert np.all((delayed >= -1e-9) & (delayed <= ceiling + 1e-9))
    stress = start - modulus * (creep + delayed)
    assert np.all(start - modulus * (edge(high, low) + ceiling) <= stress + 1e-6)
    assert np.all(stress <= start - modulus * edge(low, high) + 1e-6)


def delayed_case(rng):
    """Delayed strain in parts that follow the stress, from a rest at a lower stress on. The answer
    is whether the stress never rises, which the statement asks for."""
    rest, start = np.sort(rng.uniform(0, 2, 2))
    count, speed = int(rng.integers(1, 4)), between(rng, 0.1, 5)
    gain, delay = between(rng, 0.05, 1, count), between(rng, 0.05, 5, count)
    left = rng.uniform(0, 0.3, count) * rng.integers(0, 2, count)  # still to be lost

    def rates(_time, state):
        stress = start - state.sum()
        parts = (gain * (stress - rest) - left - state[:-1]) / delay
        return np.array([*parts, speed * stress**3])

    found = solved(rates, count + 1)
    if np.any(np.diff(found.sum(axis=0)) < 0):
        return False
    decay = np.exp(-TIMES[:, None] / delay)
    grows = np.array([rates(0, state)[:-1].sum() for state in found.T])
    assert np.all(found[:-1].sum(axis=0) <= (start - rest) * (1 - decay) @ gain + 1e-8)
    assert np.all(grows <= (start - rest) * (decay / delay) @ gain + 1e-8)
    return True


def recovering_case(rng):
    """A bar with a delayed strain in parts, which has had a higher stress before. The answer is how
    far its stress goes from the limit without what comes back towards the printed one, as a share
    of the distance between the two."""
    rest, start, highest = np.sort(rng.uniform(0, 2, 3))
    modulus, power = between(rng, 0.3, 3), rng.choice([1, 3, 5])
    slow, own, fast = np.sort(between(rng, 0.1, 5, 3))
    count = int(rng.integers(1, 4))
    gain, delay = between(rng, 0.05, 1, count), between(rng, 0.01, 5, count)
    # no part grows at rest, and none is above its value at the highest stress
    begun = gain * rng.uniform(rest, highest, count)
    if rng.random() < 0.5:  # a slow metal that rested for long at its highest stress
        rest, highest, own, begun = start, start, slow, gain * start
    decay = np.exp(-TIMES[:, None] / delay)
    back = (1 - decay) @ gain

    def bar(_time, state):
        stress = start - modulus * (state.sum() - begun.sum())
        return np.array([*(gain * stress - state[:-1]) / delay, own * stress**power])

    def edge(factor):
        def slope(time, state):
            most = (start - rest) * (1 - np.exp(-time / delay)) @ gain
            return factor * (start - modulus * (state + most)) ** power

        return solve_ivp(slope, (0, 1), [0], "LSODA", TIMES, rtol=1e-10, atol=1e-12).y[0]

    found = solve_ivp(bar, (0, 1), [*begun, 0], "LSODA", TIMES, rtol=1e-10, atol=1e-12).y
    stress = start - modulus * (found.sum(axis=0) - begun.sum())
    if np.any(np.diff(stress) > 0):
        return 0.0
    delayed = found[:-1].sum(axis=0) - begun.sum()
    assert np.all(delayed >= -back * (highest - stress) - 1e-8)
    assert np.all(stress >= start - modulus * (edge(fast) + back * (start - rest)) - 1e-6)
    left = edge(slow) - back * (highest - start)
    limit = start - modulus * left / (1 + modulus * back)
    assert np.all(stress <= limit + 1e-6)
    bare = start - modulus * edge(slow)[-1]
    return (stress[-1] - bare) / (limit[-1] - bare)


def test_held():
    rng = np.random.default_rng(21)
    for _ in range(40):
        held_case(rng)
    assert sum(delayed_case(rng) for _ in range(80)) > 40
    shares = np.array([recovering_case(rng) for _ in range(150)])
    assert np.sum(shares > 0) > 30
    assert shares.max() > 0.95


def layered(share, balance, metal, layer):
    """The force and the moment, less those of a unit mean stress, of a wall whose creep rate goes
    on this straight line through the depth. `metal` and `layer` give the stress for a rate."""
    points, weights = np.polynomial.legendre.leggauss(24)
    total = np.zeros(2)
    for low, high, law in ((0, share, layer), (share, 1, metal)):
        depth = (low + high) / 2 + (high - low) / 2 * points
        stress = law(balance[0] + balance[1] * depth) * weights * (high - low) / 2
        total += [stress.sum(), stress @ depth]
    return total - [1, 0.5]


def test_layer():
    rng = np.random.default_rng(22)
    for _ in range(60):
        n, slower, share = between(rng, 0.5, 12), between(rng, 0.2, 50), rng.uniform(0, 0.9)
        ratio = slower ** (1 / n)
        # (a) one rate r in both, under a unit mean stress
        logarithm = brentq(
            lambda u, n=n, q=ratio, s=share: ((1 - s) + s * q) * np.exp(u / n) - 1, -200, 200
        )
        rate = np.exp(logarithm)
        assert rate == pytest.approx((1 + share * (ratio - 1)) ** (-n), rel=1e-6)
        # (b) any stresses that balance the tension without a moment, with the layer pulled
        depth, share = (np.arange(200) + 0.5) / 200, rng.integers(0, 150) / 200
        inside = depth < share
        stress = np.where(inside, np.abs(rng.normal(size=200)) * rng.uniform(0, 3), 0)
        shapes = np.column_stack(
            [1 + 0 * depth, depth, *np.sin(np.outer(rng.uniform(1, 9, 3), depth))]
        )
        free = np.where(inside[:, None], 0, shapes)
        fixed = free[:, 2:] @ rng.normal(size=3) + stress
        need = np.array([1, 0.5]) - np.array([fixed.mean(), depth @ fixed / 200])
        moments = np.array([[1 + 0 * depth], [depth]])[:, 0] @ free[:, :2] / 200
        whole = fixed + free[:, :2] @ np.linalg.solve(moments, need)
        assert whole.mean() == pytest.approx(1)
        assert depth @ whole / 200 == pytest.approx(0.5)
        # the depths are the middles of slices, which adds the small second term
        least = 1 - (share / (1 - share)) ** 2
        assert whole[~inside].max() >= least - 1e-9
        # as little as that is enough if the layer pulls next to the metal only
        nearly = np.where(inside, 0.0, least)
        beside = np.array([1, 0.5]) - np.array([nearly.mean(), depth @ nearly / 200])
        assert beside[1] == pytest.approx(share * beside[0], abs=1e-9)
    for _ in range(20):  # (c) by a difference in the share, at two sizes
        n, slower = between(rng, 0.7, 12), between(rng, 0.3, 50)
        ratio, slopes = slower ** (1 / n), []
        for share in (2e-5, 1e-5):
            found = root(
                lambda line, n=n, q=ratio, s=share: layered(
                    s, line, lambda r: r ** (1 / n), lambda r: q * r ** (1 / n)
                ),
                [1.0, 0.0],
                tol=1e-13,
            )
            slopes.append([(found.x.sum() - 1) / share, (found.x[0] - 1) / share])
        limit = 2 * np.array(slopes[1]) - np.array(slopes[0])
        printed = np.array([2, -4]) * n * (ratio - 1)
        np.testing.assert_allclose(limit, printed, rtol=1e-2, atol=1e-3)


# A second model and a second set of tests, by a referee of the results from mesh to one-run


class RefBody:
    """Points with a weight, a compliance matrix on `m` numbers and a strain matrix each. Balance
    and fit are solved together as one system of equations in the stresses and displacements."""

    def __init__(self, weight, compliances, strains):
        self.weight, self.compliances, self.strains = weight, compliances, strains
        self.points, self.parts, self.moves = strains.shape
        inner = self.points * self.parts
        system = np.zeros((inner + self.moves, inner + self.moves))
        for i in range(self.points):
            here = slice(i * self.parts, (i + 1) * self.parts)
            system[here, here] = compliances[i]
            system[here, inner:] = -strains[i]
            system[inner:, here] = weight[i] * strains[i].T
        self.system = system
        self.inverse = np.linalg.inv(system)

    def solve(self, load, strain):
        """The stresses and displacements for a load and the sum of creep and given strains."""
        full = self.inverse @ np.concatenate([-np.ravel(strain), load])
        inner = self.points * self.parts
        return full[:inner].reshape(self.points, self.parts), full[inner:]

    def energy(self, stress):
        return 0.5 * np.einsum("i,ia,iab,ib", self.weight, stress, self.compliances, stress)

    def work(self, stress, strain):
        return float(np.einsum("i,ia,ia", self.weight, stress, strain))


def ref_hooke(modulus, ratio, dimension):
    """S sigma = ((1 + nu) sigma - nu tr(sigma) I) / E, on the `dimension**2` components."""
    size = dimension**2
    matrix = np.zeros((size, size))
    for column in range(size):
        stress = np.zeros(size)
        stress[column] = 1.0
        tensor = stress.reshape(dimension, dimension)
        strain = ((1 + ratio) * tensor - ratio * np.trace(tensor) * np.eye(dimension)) / modulus
        matrix[:, column] = strain.ravel()
    return matrix


def ref_symmetric(rng, dimension, *shape):
    """Symmetric tensors as rows of `dimension**2` numbers."""
    tensor = rng.normal(size=(*shape, dimension, dimension))
    return ((tensor + np.swapaxes(tensor, -1, -2)) / 2).reshape(*shape, dimension**2)


def ref_solid(rng, dimension, points, moves):
    """A body whose supports hold it: Hooke's law at each point and random strains."""
    top = 1.0 if dimension == 1 else 1 / (dimension - 1)
    ratio = rng.uniform(-1, top, points) * (1 - 1e-2)
    laws = [ref_hooke(10 ** rng.uniform(-1, 1), nu, dimension) for nu in ratio]
    strains = np.moveaxis(ref_symmetric(rng, dimension, points, moves), 1, 2)
    return RefBody(10 ** rng.uniform(-1, 0.5, points), np.array(laws), strains)


def ref_bars(rng, shapes):
    """One stress at each point. The rows of `shapes` are the points."""
    modulus = 10 ** rng.uniform(-0.7, 0.7, len(shapes))
    weight = 10 ** rng.uniform(-0.7, 0.7, len(shapes))
    return RefBody(weight, (1 / modulus)[:, None, None], np.asarray(shapes, float)[:, None, :])


def ref_answer(body):
    """The strain at each point for a unit creep strain at one point, and no load."""
    columns = []
    for j in range(body.points):
        creep = np.zeros((body.points, 1))
        creep[j] = 1.0
        columns.append(body.strains[:, 0, :] @ body.solve(np.zeros(body.moves), creep)[1])
    return np.array(columns).T


@pytest.mark.parametrize("dimension", [1, 2, 3])
def test_mesh_by_referee(dimension):
    """Draws 60 bodies in each dimension with ratios over the whole range, loads, creep strains and
    given strains; and 60 with one stress at each point, some with points that nothing strains."""
    rng = np.random.default_rng(710 + dimension)
    top = 1.0 if dimension == 1 else 1 / (dimension - 1)
    for _ in range(60):
        nu = rng.choice([rng.uniform(-1, top), -1 + 1e-6, top - 1e-6])
        law = ref_hooke(10 ** rng.uniform(-6, 6), nu, dimension)
        assert np.array_equal(law, law.T)
        for stress in ref_symmetric(rng, dimension, 20) * 10 ** rng.uniform(-3, 3, (20, 1)):
            assert stress @ law @ stress > 0
        assert np.eye(dimension).ravel() @ law @ np.eye(dimension).ravel() > 0

        body = ref_solid(rng, dimension, int(rng.integers(3, 6)), int(rng.integers(1, 4)))
        load = rng.normal(size=body.moves)
        creep, given = ref_symmetric(rng, dimension, 2, body.points)
        stress, moved = body.solve(load, creep + given)
        balance = np.einsum("i,iav,ia->v", body.weight, body.strains, stress)
        strain = np.einsum("iab,ib->ia", body.compliances, stress) + creep + given
        assert balance == pytest.approx(load, abs=1e-9)
        assert strain == pytest.approx(body.strains @ moved, abs=1e-9)

        shapes = rng.normal(size=(int(rng.integers(3, 7)), int(rng.integers(1, 4))))
        shapes[-1] *= rng.random() < 0.7
        if np.linalg.matrix_rank(shapes) < shapes.shape[1]:
            continue
        one = ref_bars(rng, shapes)
        answer = ref_answer(one)
        load, modulus = rng.normal(size=one.moves), 1 / one.compliances[:, 0, 0]
        creep, given = rng.normal(size=(2, one.points, 1))
        with_creep, _ = one.solve(load, creep + given)
        elastic, _ = one.solve(load, given)
        change = modulus * (answer @ creep[:, 0] - creep[:, 0])
        assert with_creep[:, 0] == pytest.approx(elastic[:, 0] + change, abs=1e-8)
        assert answer @ answer == pytest.approx(answer, abs=1e-8)
        energy = (one.weight * modulus)[:, None] * answer
        assert energy == pytest.approx(energy.T, abs=1e-8)


def ref_wave(rng, *shape):
    """A field that is continuous in time, turns round, and has kinks."""
    first, second = rng.normal(size=(2, *shape))
    speed, kink = rng.uniform(1, 9), rng.uniform(0.2, 0.8)
    return lambda t: first * np.sin(speed * t) + second * abs(t - kink)


def ref_monotone(rng, dimension):
    """A creep law with more creep for more stress that is not Norton's: slips along some
    directions beyond a threshold, a turning part that does no work, and creep without stress."""
    count, size = 3, dimension**2
    slips = ref_symmetric(rng, dimension, count)
    limits, powers = rng.uniform(0, 1, count), rng.uniform(1, 4, count)
    mix = ref_symmetric(rng, dimension, 2)
    turn = np.outer(mix[0], mix[1]) - np.outer(mix[1], mix[0])
    base, speed = 0.3 * ref_symmetric(rng, dimension), rng.uniform(1, 9)
    assert turn.shape == (size, size)

    def rate(stress, t):
        beyond = np.maximum(slips @ stress - limits, 0) ** powers
        return (1 + np.sin(speed * t)) * (beyond @ slips) + turn @ stress + base * np.cos(t)

    return rate


def ref_norton(rng, dimension):
    """Norton creep of a von Mises material with a factor that varies and may be zero."""
    power, size, speed = rng.uniform(1, 8), 10 ** rng.uniform(-1, 1), rng.uniform(1, 9)
    unit = np.eye(dimension).ravel()

    def rate(stress, t):
        dev = stress - (stress @ unit) / dimension * unit
        return size * max(np.sin(speed * t), 0) * np.linalg.norm(dev) ** (power - 1) * dev

    return rate


def test_history_by_referee():
    """Draws 16 bodies in two and three dimensions under loads and given strains with kinks, half
    with Norton creep and half with another monotone law, and starts each from none and from a
    second creep strain. A history exists up to the end, two methods find the same one, and the
    energy of the difference between two histories never grows, so there is only one."""
    rng = np.random.default_rng(720)
    times = np.linspace(0, 1, 21)
    for case in range(16):
        dimension = 2 + case % 2
        body = ref_solid(rng, dimension, int(rng.integers(2, 5)), int(rng.integers(1, 4)))
        draw = ref_norton if case % 4 < 2 else ref_monotone
        laws = [draw(rng, dimension) for _ in range(body.points)]
        scale = 10 ** rng.uniform(-0.5, 0.7)
        load, mixed = ref_wave(rng, body.moves), ref_wave(rng, body.points, dimension**2)
        unsymmetric = np.arange(dimension**2).reshape(dimension, dimension).T.ravel()

        def given(t, mixed=mixed, swap=unsymmetric):
            return (mixed(t) + mixed(t)[:, swap]) / 2

        def stress(t, creep, body=body, load=load, given=given, scale=scale):
            strain = creep.reshape(body.points, -1) + given(t)
            return body.solve(scale * load(t), strain)[0]

        def rate(t, creep, laws=laws, stress=stress):
            now = stress(t, creep)
            return np.concatenate([law(x, t) for law, x in zip(laws, now, strict=True)])

        for law in laws:
            for size in (0.1, 1.0, 5.0):
                x, y = size * ref_symmetric(rng, dimension, 2)
                assert (law(x, 0.3) - law(y, 0.3)) @ (x - y) >= -1e-9 * (1 + size**9)

        zero = np.zeros(body.points * dimension**2)
        far = ref_symmetric(rng, dimension, body.points).ravel()
        runs = {
            name: solve_ivp(rate, (0, 1), start, method, times, rtol=1e-7, atol=1e-9, max_step=0.05)
            for name, start, method in (
                ("first", zero, "LSODA"),
                ("second", zero, "Radau"),
                ("far", far, "LSODA"),
            )
        }
        assert all(run.success for run in runs.values())
        assert runs["second"].y == pytest.approx(runs["first"].y, abs=1e-5, rel=1e-5)
        apart = [
            body.energy(stress(t, runs["far"].y[:, k]) - stress(t, runs["first"].y[:, k]))
            for k, t in enumerate(times)
        ]
        assert np.all(np.diff(apart) <= 1e-6 * (1 + apart[0]))


def ref_curves(rng, points, at_zero=False, forward=0.0):
    """A band of two curves at each point that do not decrease with stress. They bend, have level
    parts, vary with time, and need not vanish at zero stress unless asked. At a share `forward` of
    the points they are never negative. Returns the band and a slope that neither exceeds."""
    knots = np.linspace(-6, 6, 13)
    steps = rng.exponential(size=(2, points, 12)) * (rng.random((2, points, 12)) < 0.6)
    climb = np.concatenate([np.zeros((2, points, 1)), np.cumsum(steps, axis=2)], axis=2)
    climb -= climb[:, :, 6:7]
    if not at_zero:
        climb += rng.normal(size=(2, points, 1))
        raised = rng.random(points) < forward
        climb[:, raised] -= climb[:, raised, :1]
    lower, upper = np.minimum(*climb), np.maximum(*climb)
    speed = rng.uniform(1, 9)

    def band(stress, t):
        factor = 1 + 0.9 * np.sin(speed * t)
        low, high = (
            np.array([np.interp(x, knots, row) for x, row in zip(stress, rows, strict=True)])
            for rows in (lower, upper)
        )
        return factor * low, factor * high

    return band, 1.9 * steps.max()


def ref_groups(rng):
    """The strain shapes of a set of structures with one displacement, some points with b = 0, and
    the displacements mixed so that the groups cannot be read off."""
    sizes = rng.integers(1, 5, int(rng.integers(1, 4)))
    shapes = np.zeros((sizes.sum(), len(sizes)))
    start = 0
    for k, size in enumerate(sizes):
        shapes[start : start + size, k] = 10 ** rng.uniform(-1, 0.5, size)
        shapes[start + 1 : start + size, k] *= rng.random(size - 1) < 0.8
        start += size
    return shapes @ (np.eye(len(sizes)) + 0.3 * rng.normal(size=(len(sizes),) * 2))


def ref_edges(band):
    """The slow run follows the lower curve and the fast run the upper one."""
    return (lambda stress, t: band(stress, t)[0]), (lambda stress, t: band(stress, t)[1])


def ref_steps(body, load, given, rates, span, slope, extra=()):
    """Follows several runs side by side by Euler steps so short that a step keeps the order of
    two runs, if the equations do. `rates` maps stresses and time to creep rates for each run."""
    stiffest = (1 / body.compliances[:, 0, 0]).max()
    count = int(np.ceil(span * slope * stiffest * 1.05)) + 150
    creep = np.zeros((len(rates), body.points))
    step = span / count
    for t in np.arange(count) * step:
        found = [body.solve(load(t), row[:, None] + given(t)) for row in creep]
        stress = np.array([s[:, 0] for s, _ in found])
        rate = np.array([law(s, t) for law, s in zip(rates, stress, strict=True)])
        for look in extra:
            look(t, step, stress, rate, creep, [u for _, u in found])
        creep = creep + step * rate
    return creep


def ref_jumps(rng, *shape):
    """A field that varies, reverses and jumps."""
    levels, times = 2 * rng.normal(size=(6, *shape)), np.sort(rng.random(5))
    wave = ref_wave(rng, *shape)
    return lambda t: levels[int(np.searchsorted(times, t, side="right"))] + wave(t)


def ref_material(rng, band, points):
    """A material without a law: its place in the band jumps with time at each point."""
    places = rng.random((40, points))
    places = np.where(rng.random((40, points)) < 0.7, places.round(), places)

    def rate(stress, t):
        low, high = band(stress, t)
        return low + places[int(40 * t) % 40] * (high - low)

    return rate


def test_two_runs_by_referee():
    """Draws 60 sets of structures with one displacement, some points that nothing strains, bands
    of bent curves that need not vanish at zero stress, loads and given strains that jump and
    reverse, and three materials without a law in each; and one body of 150 points."""
    rng = np.random.default_rng(730)
    for case in range(61):
        shapes = ref_groups(rng) if case < 60 else rng.random((150, 1))
        body = ref_bars(rng, shapes)
        answer = ref_answer(body)
        assert np.all(answer - np.diag(np.diag(answer)) >= -1e-10)
        band, slope = ref_curves(rng, body.points)
        load, given = ref_jumps(rng, body.moves), ref_jumps(rng, body.points, 1)
        rates = [*ref_edges(band), *(ref_material(rng, band, body.points) for _ in range(3))]

        def inside(_t, _step, _stress, _rate, creep, moved, shapes=shapes):
            assert np.all(creep[2:] >= creep[0] - 1e-9)
            assert np.all(creep[2:] <= creep[1] + 1e-9)
            if shapes.shape[1] == 1:
                turned = np.sign(shapes.sum()) * np.array(moved)
                assert np.all(turned[2:] >= turned[0] - 1e-9)
                assert np.all(turned[2:] <= turned[1] + 1e-9)

        final = ref_steps(body, load, given, rates, 1.0, slope, [inside])
        assert np.any(final[1] > final[0])


def test_two_runs_of_a_body_by_referee():
    """A body with one displacement, cut into 120 cells between 1e-4 and 1. Towards zero its strain
    and its creep rates grow as x**(-1/3). So the rates of two materials have no common limit in
    the body, but their difference times weight, strain and modulus has a finite integral."""
    rng = np.random.default_rng(731)
    edges = np.geomspace(1e-4, 1, 121)
    steep = np.sqrt(edges[1:] * edges[:-1]) ** (-1 / 3)
    for _ in range(4):
        modulus = 1 + rng.random(120)
        body = RefBody(np.diff(edges), (1 / modulus)[:, None, None], steep[:, None, None])
        curves, slope = ref_curves(rng, 120)

        def band(stress, t, curves=curves):
            low, high = curves(stress, t)
            return steep * low, steep * high

        load, given = ref_jumps(rng, 1), ref_jumps(rng, 120, 1)
        rates = [*ref_edges(band), *(ref_material(rng, band, 120) for _ in range(3))]
        apart = np.zeros(120)

        def inside(_t, _step, _stress, rate, creep, moved, apart=apart):
            np.maximum(apart, np.ptp(rate, axis=0), out=apart)
            assert np.all(creep[2:] >= creep[0] - 1e-9)
            assert np.all(creep[2:] <= creep[1] + 1e-9)
            assert np.all(np.array(moved)[2:] >= moved[0] - 1e-9)
            assert np.all(np.array(moved)[2:] <= moved[1] + 1e-9)

        ref_steps(body, load, given, rates, 0.5, slope * steep.max(), [inside])
        assert apart[:30].max() > 3 * apart[-30:].max()


def ref_count(rng, totals, least, steady):
    """Adds up, for each run and point, the damage with a ductility that varies above `least`, the
    damage with `least` itself, and the steps in which the point creeps back."""

    def look(_t, step, stress, rate, _creep, _moved):
        assert not steady or np.all(stress >= -1e-9)
        totals[0] += step * abs(rate) / (least * (1 + rng.exponential(size=rate.shape)))
        totals[1] += step * abs(rate) / least
        totals[2] += rate < 0

    return look


def test_two_runs_damage_by_referee():
    """Draws 40 structures with one displacement, points that nothing strains among them, any
    stress that is not negative at the start, a steady load and steady given strains, and a
    ductility that varies above its least value; then 40 sets of structures under loads that jump
    and reverse, for the points whose creep rate is never negative."""
    rng = np.random.default_rng(740)
    counted = 0
    for case in range(80):
        steady = case < 40
        shapes = ref_groups(rng)
        if steady:
            shapes = 10 ** rng.uniform(-1, 0.5, (int(rng.integers(1, 7)), 1))
            shapes[1:] *= rng.random((len(shapes) - 1, 1)) < 0.8
        body = ref_bars(rng, shapes)
        band, slope = ref_curves(rng, body.points, at_zero=steady, forward=0.3)
        load, given = ref_jumps(rng, body.moves), ref_jumps(rng, body.points, 1)
        if steady:
            first = rng.exponential(size=(body.points, 1)) * (rng.random((body.points, 1)) < 0.8)
            force = np.einsum("i,ia,iav->v", body.weight, first, body.strains)
            apart = shapes[:, :1] * rng.normal() - body.compliances[:, 0] * first
            load, given = (lambda _t, force=force: force), (lambda _t, apart=apart: apart)
        least = 10 ** rng.uniform(-1, 0, body.points)
        rates = [*ref_edges(band), *(ref_material(rng, band, body.points) for _ in range(3))]
        totals = np.zeros((3, 5, body.points))
        look = ref_count(rng, totals, least, steady)
        final = ref_steps(body, load, given, rates, 1.0, slope, [look])
        damage, exhausted, backward = totals
        held = (backward == 0) | steady
        counted += held[2:].sum() if not steady else 0
        for k in range(2, 5):
            assert np.all((damage[k] <= final[1] / least + 1e-8)[held[k]])
            assert np.all((exhausted[k] <= final[1] / least + 1e-8)[held[k]])
            assert np.all((exhausted[k] >= final[0] / least - 1e-8)[held[k]])
    assert counted > 100


def ref_tensors(strains, shear, weight, force, given, material, least):
    """Follows an incompressible body with one displacement by its full tensors. `material` gives
    the uniaxial rate at the von Mises stress. Returns the creep strains, the damage and a step."""
    two_shear = 2 * shear[:, None, None]
    stiffness = np.einsum("i,iab,iab", weight, two_shear * strains, strains)
    creep, damage = np.zeros(strains.shape), np.zeros(len(strains))

    def step_on(t, step, *_):
        held = np.einsum("i,iab,iab", weight, two_shear * strains, creep + given)
        stress = two_shear * ((force + held) / stiffness * strains - creep - given)
        assert np.all(np.einsum("iab,iab->i", stress, strains) >= -1e-9)
        size = np.sqrt(3 / 2) * np.linalg.norm(stress, axis=(1, 2))
        rate = 1.5 * (material(size, t) / np.maximum(size, 1e-12))[:, None, None] * stress
        damage[:] += step * np.sqrt(2 / 3) * np.linalg.norm(rate, axis=(1, 2)) / least
        creep[:] += step * rate

    return creep, damage, step_on


def test_two_runs_damage_of_a_tube_and_a_shaft_by_referee():
    """An incompressible tube and a shaft with the full tensors at 12 radii, under a steady load
    and steady given strains. The damage is counted from the size of the tensor. The two runs have
    one stress at each point, scaled to the equivalent one: the strain of the shape is 2 / sqrt(3)
    times the hoop strain of the tube, or times the shear component of the shaft."""
    rng = np.random.default_rng(741)
    tube, shaft = np.diag([-1.0, 1.0, 0.0]), np.array([[0, 0.5, 0], [0.5, 0, 0], [0, 0, 0]])
    for case in range(12):
        unit, power, place = (tube, -2, (1, 1)) if case % 2 else (shaft, 1, (0, 1))
        strains = (1 + 1.5 * rng.random(12))[:, None, None] ** power * unit
        weight, shear = rng.uniform(0.2, 2, 12), 10 ** rng.uniform(-0.7, 0.3, 12)
        first, common = rng.exponential(size=12) * (rng.random(12) < 0.8), rng.normal()
        apart = common - first / (2 * shear)
        force = np.einsum("i,iab,iab", weight * first, strains, strains)
        band, slope = ref_curves(rng, 12, at_zero=True)
        material, least = ref_material(rng, band, 12), 10 ** rng.uniform(-1, 0, 12)
        creep, damage, step_on = ref_tensors(
            strains, shear, weight, force, apart[:, None, None] * strains, material, least
        )
        shape = 2 / np.sqrt(3) * strains[:, *place][:, None]
        body = RefBody(weight, (1 / (3 * shear))[:, None, None], shape[:, None, :])
        load, given = np.array([force]), apart[:, None] * shape
        final = ref_steps(
            body,
            lambda _t, load=load: load,
            lambda _t, given=given: given,
            [*ref_edges(band), material],
            1.0,
            slope,
            [step_on],
        )
        np.testing.assert_allclose(2 / np.sqrt(3) * creep[:, *place], final[2], atol=1e-9)
        assert np.all(damage <= final[1] / least + 1e-8)
        assert np.all(damage >= final[0] / least - 1e-8)
        assert damage.max() > 0.01


def ref_lines(shapes):
    """Whether the strains of a structure are a set of lines on separate points. The reduced rows
    of the strain space show it: no point may stand in two of them."""
    rows, lead = shapes.T.copy(), 0
    for column in range(rows.shape[1]):
        if lead == len(rows):
            break
        pivot = lead + int(np.argmax(abs(rows[lead:, column])))
        if abs(rows[pivot, column]) < 1e-9:
            continue
        rows[[lead, pivot]] = rows[[pivot, lead]]
        rows[lead] /= rows[lead, column]
        for other in range(len(rows)):
            if other != lead:
                rows[other] -= rows[other, column] * rows[lead]
        lead += 1
    return bool(np.all((abs(rows) > 1e-9).sum(axis=0) <= 1))


def ref_pair(body, signs, law, first, load, factors, times, given=0.0):
    """The creep strains, in the chosen directions, of the material that follows `law` with these
    factors: from the stresses at once after loading, with tight limits on the error."""

    def rate(_t, creep):
        stress = signs * body.solve(load, (signs * creep)[:, None] + given)[0][:, 0]
        return factors * law(stress)

    run = solve_ivp(
        rate, (0, times[-1]), first, "DOP853", times, rtol=1e-13, atol=1e-16, max_step=times[-1] / 8
    )
    assert run.success
    return run.y


REF_LAWS = (
    lambda s: s,
    lambda s: s * abs(s) ** 2.5,
    lambda s: np.exp(s) - 1,
    np.sinh,
    lambda s: s + s**3,
    np.arctan,
)


def ref_falls_behind(rng, body, signs, answer, i, j, idle=False):
    """Loads the structure so that point `j` is pulled, lets a second material creep faster there,
    and says whether the slower one is ahead at `i` in the chosen direction. If `idle`, the load
    leaves point `i` without stress at the start."""
    law = REF_LAWS[int(rng.integers(len(REF_LAWS)))]
    load = rng.normal(size=body.moves)
    if idle:
        nothing = np.zeros((body.points, 1))
        own = np.array([body.solve(unit, nothing)[0][i, 0] for unit in np.eye(body.moves)])
        load -= own @ load / (own @ own) * own
    pulled = signs * body.solve(load, np.zeros((body.points, 1)))[0][:, 0]
    if pulled[j] < 0:
        load, pulled = -load, -pulled
    size = rng.uniform(0.3, 1.5) / abs(pulled).max()
    load, pulled = size * load, size * pulled
    if pulled[j] < 1e-2 or (abs(pulled[i]) < 1e-2 and not idle):
        return None
    modulus = 1 / body.compliances[:, 0, 0]
    slope = max(abs(law(pulled + 1e-6) - law(pulled)).max() / 1e-6, 1.0)
    times = np.array([0.25, 0.5, 1.0]) * 1e-3 * abs(answer[i, j]) / (slope * modulus.max())
    faster = np.ones(body.points)
    faster[j] = 1 + 10 ** rng.uniform(-1, 1)
    zero = np.zeros(body.points)
    slow = ref_pair(body, signs, law, zero, load, np.ones(body.points), times)
    fast = ref_pair(body, signs, law, zero, load, faster, times)
    return bool(np.all(slow[i] > fast[i]))


def test_exactly_by_referee():
    """Draws 300 structures with one stress at each point: sets of lines, general ones and ones
    with strains of 0 and 1. All choices of directions are tried. They exist if and only if the
    structure is a set of lines. Where an entry is negative, a load, a band and a material in it
    are found that the slow run does not bound; `test_two_runs_by_referee` has the other half."""
    rng = np.random.default_rng(750)
    seen, broken = [0, 0], 0
    for case in range(300):
        points, moves = int(rng.integers(2, 6)), int(rng.integers(1, 4))
        shapes = rng.normal(size=(points, min(points, moves)))
        if case % 3 == 1:
            shapes = ref_groups(rng)
            shapes *= rng.choice([-1, 1], (len(shapes), 1))
        if case % 3 == 2:
            shapes = rng.integers(-1, 2, shapes.shape).astype(float)
        if len(shapes) > 7 or np.linalg.matrix_rank(shapes) < shapes.shape[1]:
            continue
        body = ref_bars(rng, shapes)
        answer = ref_answer(body)
        off = answer - np.diag(np.diag(answer))
        choices = [
            signs
            for signs in itertools.product([1.0, -1.0], repeat=body.points)
            if np.all(np.outer(signs, signs) * off >= -1e-9)
        ]
        assert bool(choices) == ref_lines(shapes)
        seen[bool(choices)] += 1
        signs = rng.choice([1.0, -1.0], body.points)
        turned = np.outer(signs, signs) * off
        if turned.min() < -1e-2:
            i, j = np.unravel_index(turned.argmin(), turned.shape)
            behind = ref_falls_behind(rng, body, signs, turned, i, j)
            assert behind in (True, None)
            broken += behind is True
    assert min(seen) > 50
    assert broken > 60


def test_slower_by_referee():
    """Draws 80 structures with a negative entry in the chosen directions, six creep laws, factors
    up to 11 and constant loads that pull point j, a third of which leave point i without stress at
    the start; and 60 sections with fibres at three to six depths, some of them twice, for every
    choice of directions."""
    rng = np.random.default_rng(760)
    tried = 0
    while tried < 80:
        shapes = rng.normal(size=(int(rng.integers(2, 7)), 2))
        body = ref_bars(rng, shapes)
        signs = rng.choice([1.0, -1.0], body.points)
        turned = np.outer(signs, signs) * ref_answer(body)
        pairs = np.argwhere(turned - np.diag(np.diag(turned)) < -3e-2)
        if len(pairs):
            i, j = pairs[rng.integers(len(pairs))]
            behind = ref_falls_behind(rng, body, signs, turned, i, j, idle=tried % 3 == 0)
            assert behind in (True, None)
            tried += behind is True
    for _ in range(60):
        depths = rng.normal(size=int(rng.integers(3, 7)))
        if min(abs(a - b) for a, b in itertools.combinations(depths, 2)) < 0.05:
            continue
        depths = np.append(depths, rng.choice(depths, int(rng.integers(0, 3))))
        body = ref_bars(rng, np.column_stack([np.ones_like(depths), depths]))
        answer = ref_answer(body)
        for signs in itertools.product([1.0, -1.0], repeat=body.points):
            turned = np.outer(signs, signs) * answer
            assert np.min(turned - np.diag(np.diag(turned))) < 0


def test_fibres_by_referee():
    """Draws 40 factors k from 0 to 1 and exponents from 0.3 to 10 and follows the three fibres
    until their stresses stand still; then linear creep for 20 factors, at 200 instants."""
    rng = np.random.default_rng(770)
    body = RefBody(
        np.full(3, 1 / 3), np.ones((3, 1, 1)), np.array([[[1.0, 1.0]], [[1.0, 0.0]], [[1.0, -1.0]]])
    )
    pull = np.array([1.0, 0.0])

    def follow(k, power, times):
        factors = np.array([1.0, 1.0, k])

        def rate(_t, creep):
            stress = body.solve(pull, creep[:, None])[0][:, 0]
            return factors * np.sign(stress) * abs(stress) ** power

        run = solve_ivp(rate, (0, times[-1]), np.zeros(3), "LSODA", times, rtol=1e-10, atol=1e-12)
        stress = np.array([body.solve(pull, creep[:, None])[0][:, 0] for creep in run.y.T])
        return run.y, stress

    for case in range(40):
        k = 0.0 if case < 4 else 0.999 * rng.random()
        power = rng.uniform(0.3, 1) if case % 3 == 0 else rng.uniform(1, 10)
        creep, stress = follow(k, power, np.linspace(0, 80, 9))
        assert stress[-1] == pytest.approx(stress[-2], abs=1e-7)
        q = (2 / (1 + k)) ** (1 / power)
        x = (q - 1) / (1 + 2 * q)
        assert stress[-1] == pytest.approx([1 + x, 1 - 2 * x, 1 + x], abs=1e-6)
        assert stress[-1, 0] ** power == pytest.approx((1 + x) ** power, abs=1e-5)
        assert (1 + x) ** power > 1
        alike, _ = follow(1.0, power, np.linspace(0, 80, 9))
        assert alike[0] == pytest.approx(np.linspace(0, 80, 9), abs=1e-7)
    for k in [0.0, *0.99 * rng.random(19)]:
        times = np.geomspace(1e-3, 60, 200)
        creep, stress = follow(k, 1.0, np.append(0, times))
        assert np.all(creep[0, 1:] > times)
        assert stress[-1, 0] == pytest.approx(6 / (5 + k), abs=1e-8)
        assert np.all(stress[:, 0] <= 6 / (5 + k) + 1e-9)


class RefTrial:
    """A trial run that creeps at a constant rate over each of some equal steps, from a creep strain
    that need not be zero, and the bound of the theorem from it."""

    def __init__(self, body, load, given, unit, k, start, rates):
        self.body, self.load, self.given = body, load, given
        self.unit, self.k, self.start, self.rates = unit, k, start, rates
        self.count = len(rates)

    def creep(self, t):
        at = min(int(t * self.count), self.count - 1)
        return (
            self.start
            + self.rates[:at].sum(0) / self.count
            + (t - at / self.count) * self.rates[at]
        )

    def state(self, t):
        load = self.load(t) + self.k * self.unit
        return self.body.solve(load, self.creep(t) + self.given(t))

    def bound(self, gap):
        """The right side of the theorem, with the gap summed by three Gauss points a part."""
        body, none = self.body, np.zeros(self.body.moves)
        pull, moved = body.solve(self.unit, 0 * self.start)
        locked, _ = body.solve(none, self.start)
        total, spots = 0.0, np.array([-np.sqrt(0.6), 0, np.sqrt(0.6)]) / 2 + 0.5
        parts = 4
        for step, rate in enumerate(self.rates):
            for part, (spot, share) in itertools.product(
                range(parts), zip(spots, (5 / 18, 8 / 18, 5 / 18), strict=True)
            ):
                t = (step + (part + spot) / parts) / self.count
                total += share * body.weight @ gap(self.state(t)[0], rate, t)
        total /= self.count * parts
        return (
            self.unit @ self.state(1.0)[1]
            - self.k * (self.unit @ moved)
            + total / self.k
            + body.energy(locked) / self.k
            - body.work(pull, self.start)
        )


def ref_stretch(tensors, dimension):
    """The part of tensors that changes the shape. For one stress it is the stress itself."""
    if dimension == 1:
        return tensors
    unit = np.eye(dimension).ravel()
    return tensors - np.outer(tensors @ unit, unit) / dimension


def ref_true(body, dimension, load, given, slopes):
    """The creep strain at the time 1 of a material whose rate is a factor times the deviator of
    the stress. The factors and the fields may jump from one row of `slopes` to the next."""
    steps, creep = len(slopes), np.zeros(body.points * dimension**2)

    def rate(t, creep, slope, first, last):
        now = min(max(t, first), last)
        stress, _ = body.solve(load(now), creep.reshape(body.points, -1) + given(now))
        return (slope[:, None] * ref_stretch(stress, dimension)).ravel()

    for step, slope in enumerate(slopes):
        ends = (step + 1e-9) / steps, (step + 1 - 1e-9) / steps
        run = solve_ivp(rate, ends, creep, "LSODA", rtol=1e-9, atol=1e-11, args=(slope, *ends))
        creep = run.y[:, -1]
    return creep.reshape(body.points, -1)


def test_one_run_by_referee():
    """Draws 40 bodies of bars or solids with a band around a linear law, whose gap has a closed
    form, loads and given strains that jump and reverse, a trial with any creep rates and any creep
    strain at the start, k over two decades, and three materials without a law; both signs of P.
    For a single linear law the trial from the backward run has to give the displacement itself."""
    rng = np.random.default_rng(780)
    for case in range(40):
        dimension = 1 + case % 3
        body = ref_solid(rng, dimension, int(rng.integers(2, 5)), int(rng.integers(1, 4)))
        size, steps = dimension**2, 10
        middle = 10 ** rng.uniform(-1, 0.5, (steps, body.points))
        width = 1 + rng.exponential(size=(steps, body.points)) * (case % 4 > 0)
        levels, times = 2 * rng.normal(size=(steps, body.moves)), rng.uniform(1, 9)
        wild = ref_symmetric(rng, dimension, steps, body.points)

        def at(t, steps=steps):
            return min(int(t * steps + 1e-12), steps - 1)

        def load(t, levels=levels, speed=times, at=at):
            return levels[at(t)] * np.cos(speed * t)

        def given(t, wild=wild, speed=times, at=at):
            return wild[at(t)] * np.sin(speed * t)

        def gap(stress, rate, t, middle=middle, width=width, dimension=dimension, at=at):
            shape, edges = ref_stretch(stress, dimension), []
            for slope in (middle[at(t)] * width[at(t)], middle[at(t)] / width[at(t)]):
                apart = slope[:, None] * shape - rate
                edges.append((apart**2).sum(1) / (4 * slope))
            return np.maximum(*edges)

        unit = rng.normal(size=body.moves)
        k = 10 ** rng.uniform(-1.5, 0.5)
        true = []
        for _ in range(3):
            place = rng.choice([-1.0, 1.0, rng.uniform(-1, 1)], (steps, body.points))
            slopes = middle * width**place
            true.append(ref_true(body, dimension, load, given, slopes))
        rates = ref_stretch(
            ref_symmetric(rng, dimension, steps, body.points).reshape(-1, size), dimension
        ).reshape(steps, body.points, size)
        start = ref_symmetric(rng, dimension, body.points) * (case % 5 > 0)
        for creep in true:
            moved = body.solve(load(1.0), creep + given(1.0))[1]
            for sign in (1, -1):
                trial = RefTrial(body, load, given, sign * unit, k, start, rates)
                assert trial.bound(gap) >= sign * unit @ moved - 1e-6
        if case % 4 == 0:
            ref_exact(body, dimension, load(0.0), unit, k, middle[0])


def ref_exact(body, dimension, load, unit, k, slope):
    """One linear law under a steady load and no given strain: the trial c + k b with the backward
    run b, on a fine grid, comes as close to the true displacement as the grid allows."""
    zero, steps = np.zeros((body.points, dimension**2)), 400

    def march(force):
        path = [zero]
        for _ in range(steps):
            now = path[-1]
            for share in (2 * steps, steps):
                stress = ref_stretch(body.solve(force, now)[0], dimension)
                now = path[-1] + slope[:, None] * stress / share
            path.append(now)
        return np.array(path)

    creep, back = march(load), march(unit)[::-1]
    path = creep + k * back
    rates = np.diff(path, axis=0) * steps
    trial = RefTrial(body, lambda _t: load, lambda _t: zero, unit, k, path[0], rates)

    def gap(stress, rate, _t):
        apart = slope[:, None] * ref_stretch(stress, dimension) - rate
        return (apart**2).sum(1) / (4 * slope)

    true = unit @ body.solve(load, creep[-1])[1]
    assert trial.bound(gap) == pytest.approx(true, abs=2e-3 * (1 + abs(true)))


# The bounds on histories that are drawn backwards. The stresses, the creep strains and the plastic
# strains are drawn, and the given strains follow from the fit, so no creep law is needed. With a
# band of one pair the bound misses the truth by a known energy, so no term can be wrong or missing.


def drawn_hooke(rng, count, dimension):
    """Hooke's law as matrices on flattened tensors, over the whole range of Poisson's ratio."""
    modulus = 10 ** rng.uniform(-1, 1, count)
    poisson = rng.uniform(-0.95, 0.98 / max(dimension - 1, 1), count)
    unit = np.eye(dimension).ravel()
    return (
        (1 + poisson)[:, None, None] * np.eye(dimension**2)
        - poisson[:, None, None] * np.outer(unit, unit)
    ) / modulus[:, None, None]


def drawn_symmetric(rng, shape, dimension):
    """Random symmetric tensors, flattened."""
    tensor = rng.normal(size=(*shape, dimension, dimension))
    return (tensor + np.swapaxes(tensor, -1, -2)).reshape(*shape, dimension**2) / 2


def flat_deviator(tensor):
    """The deviator of flattened tensors of three dimensions."""
    unit = np.eye(3).ravel()
    return tensor - (tensor @ unit)[..., None] * unit / 3


def drawn_mesh(rng, dimension):
    """Two distorted elements with 2^d nodes and 2^d Gauss points each: weights, matrices Y."""
    corners = np.array(list(itertools.product((0, 1), repeat=dimension)))
    nodes = np.array(list(itertools.product((0, 1, 2), *[(0, 1)] * (dimension - 1))), float)
    position = nodes + rng.uniform(-0.15, 0.15, nodes.shape)
    gauss = np.array(list(itertools.product((0.5 - 12**-0.5, 0.5 + 12**-0.5), repeat=dimension)))
    weights, matrices = [], []
    for first in (0, 1):
        shift = np.eye(dimension, dtype=int)[0] * first
        member = [int(np.flatnonzero((nodes == corner + shift).all(1))[0]) for corner in corners]
        for point in gauss:
            factor = np.where(corners == 1, point, 1 - point)
            slope = np.stack(
                [
                    np.where(corners[:, a] == 1, 1, -1) * np.delete(factor, a, 1).prod(1)
                    for a in range(dimension)
                ],
                1,
            )
            jacobian = slope.T @ position[member]
            weights.append(np.linalg.det(jacobian) / 2**dimension)
            slope = np.linalg.solve(jacobian, slope.T).T
            matrix = np.zeros((dimension, dimension, len(nodes), dimension))
            for a, b in itertools.product(range(dimension), repeat=2):
                matrix[a, b, member, a] += slope[:, b] / 2
                matrix[a, b, member, b] += slope[:, a] / 2
            matrices.append(matrix.reshape(dimension**2, -1))
    # The supports hold the first face, and some other displacements at random.
    held = np.repeat(nodes[:, 0] == 0, dimension) | (rng.random(nodes.size) < 0.2)
    if held.all():
        held[-1] = False
    return np.array(weights), np.array(matrices)[:, :, ~held]


def drawn_matrices(rng, dimension):
    """Matrices Y that come from no mesh; more points than displacements hold them."""
    points, moves = rng.integers(2, 5), rng.integers(1, 4)
    matrices = np.moveaxis(drawn_symmetric(rng, (points, moves), dimension), 1, 2)
    if points * dimension * (dimension + 1) / 2 < moves:
        matrices = matrices[:, :, :1]
    return 10 ** rng.uniform(-1, 1, points), matrices


class Elastic:
    """A finite element model that is elastic but for the strains that it is given."""

    def __init__(self, weights, matrices, compliance):
        self.weights, self.matrices, self.compliance = weights, matrices, compliance
        self.stiffness = np.linalg.inv(compliance)
        self.whole = np.einsum(
            "i,iav,iab,ibw->vw", weights, matrices, self.stiffness, matrices, optimize=True
        )

    def solve(self, load, strain):
        """Stresses and displacements for a load and a strain at each point; time comes first."""
        force = load + np.einsum(
            "i,iav,iab,...ib->...v",
            self.weights, self.matrices, self.stiffness, strain, optimize=True,
        )  # fmt: skip
        moved = np.linalg.solve(self.whole, force[..., None])[..., 0]
        fit = np.einsum("iav,...v->...ia", self.matrices, moved) - strain
        return np.einsum("iab,...ib->...ia", self.stiffness, fit), moved

    def energy(self, stress):
        return 0.5 * self.add(stress, np.einsum("iab,...ib->...ia", self.compliance, stress))

    def add(self, first, second):
        """The work of one field on the other, added over the points."""
        return np.einsum("i,...ia,...ia->...", self.weights, first, second)


NODES, SHARES = np.polynomial.legendre.leggauss(6)
NODES, SHARES = (NODES + 1) / 2, SHARES / 2


def drawn_steps(rng, shape, start, jumps, steps=4):
    """A field that is linear in each step, at the Gauss instants, with its rates and its end.
    With `jumps` it jumps between the steps, and otherwise it is continuous."""
    begin = rng.normal(size=(steps, *shape))
    end = rng.normal(size=(steps, *shape))
    if not jumps:
        ends = np.concatenate([start[None], end])
        begin, end = ends[:-1], ends[1:]
    share = NODES.reshape(-1, *[1] * len(shape))
    field = begin[:, None] + share * (end - begin)[:, None]
    rate = np.repeat((end - begin)[:, None], len(NODES), 1)
    return field.reshape(-1, *shape), rate.reshape(-1, *shape), end[-1]


def drawn_harm(rng, count, parts):
    """A rate of harm that depends on stress and creep rate; it need not be positive."""
    kind, factor = rng.integers(4), rng.normal(size=count)
    direction = rng.normal(size=(count, parts))
    return lambda x, y: [
        abs(factor) * np.linalg.norm(y, axis=-1) * (1 + np.linalg.norm(x, axis=-1)),
        factor * (x * y).sum(-1),
        (direction * y).sum(-1),
        factor * np.exp(-(x**2).sum(-1)) - 1,
    ][kind]


def drawn_model(rng, dimension):
    weights, matrices = (drawn_mesh if rng.random() < 0.5 else drawn_matrices)(rng, dimension)
    return Elastic(weights, matrices, drawn_hooke(rng, len(weights), dimension))


def backward_case(rng, dimension, displacement):
    """The bound, the truth and the energy that is left at the end, for one drawn case."""
    model = drawn_model(rng, dimension)
    points, moves, parts = len(model.weights), model.whole.shape[0], dimension**2
    k = 10 ** rng.uniform(-3, 3)
    none = np.zeros((points, parts))
    asked = rng.normal(size=moves)
    unit, unit_moved = model.solve(asked, none)
    pull = k * asked if displacement else 0 * asked

    def tensors(start, jumps):
        field, rate, end = drawn_steps(rng, (points, dimension, dimension), start, jumps)
        return [
            ((part + np.swapaxes(part, -1, -2)) / 2).reshape(*part.shape[:-2], parts)
            for part in (field, rate, end)
        ]

    # Loads and given strains jump and reverse; the creep strains are continuous.
    shape = (points, dimension, dimension)
    load, _, last_load = drawn_steps(rng, (moves,), None, True)
    given, _, last_given = tensors(None, True)
    creep, rate, last = tensors(np.zeros(shape), False)
    first = drawn_symmetric(rng, (points,), dimension) * rng.integers(2)
    trial, trial_rate, trial_last = tensors(first.reshape(shape), False)
    stress, _ = model.solve(load, creep + given)
    trial_stress, _ = model.solve(load + pull, trial + given)

    # The band: the pair of the truth, and sometimes a few more.
    pairs = [(stress, rate)]
    for _ in range(rng.integers(3)):
        pair = drawn_symmetric(rng, (2, points), dimension)
        pairs.append((pair[0] + 0 * stress, pair[1] + 0 * rate))
    harm = (lambda x, y: 0.0) if displacement else drawn_harm(rng, points, parts)
    gap = np.max(
        [((trial_stress - x) * (y - trial_rate)).sum(-1) + k * harm(x, y) for x, y in pairs], 0
    )
    clock = np.tile(SHARES, len(load) // len(SHARES))
    paid = clock @ gap @ model.weights
    residual, _ = model.solve(0 * asked, first)
    end, moved = model.solve(last_load, last + last_given)
    trial_end, trial_moved = model.solve(last_load + pull, trial_last + last_given)
    if displacement:
        flexibility = asked @ unit_moved
        assert flexibility >= 0
        bound = (
            asked @ trial_moved - k * flexibility
            + (paid + model.energy(residual)) / k - model.add(unit, first)
        )  # fmt: skip
        return bound, asked @ moved, model.energy(trial_end - end - k * unit) / k, len(pairs)
    done = clock @ (harm(stress, rate) + np.zeros(gap.shape)) @ model.weights
    # A displacement as a harm.
    harmed = clock @ model.add(np.broadcast_to(unit, rate.shape), rate)
    left = asked @ moved - last_load @ unit_moved - model.add(unit, last_given)
    assert harmed == pytest.approx(left, abs=1e-8 * (1 + abs(asked @ moved) + abs(left)))
    return (paid + model.energy(residual)) / k, done, model.energy(trial_end - end) / k, len(pairs)


@pytest.mark.parametrize("displacement", [True, False], ids=["displacement", "damage"])
@pytest.mark.parametrize("dimension", [1, 2, 3])
def test_any_element_drawn_backwards(dimension, displacement):
    """Draws meshes of distorted elements and matrices that come from no mesh, Hooke's law over the
    whole range, loads and given strains that jump, a creep strain at the start of the trial, bands
    of one to three pairs, harm of both signs, k over six decades."""
    rng = np.random.default_rng(70 + dimension + 10 * displacement)
    for _ in range(150):
        bound, truth, left, pairs = backward_case(rng, dimension, displacement)
        room = 1e-8 * (1 + abs(bound) + abs(truth) + left)
        assert truth <= bound + room
        # With one pair in the band the bound misses the truth by the energy that is left.
        if pairs == 1:
            assert bound - truth == pytest.approx(left, abs=room)


def mises_excess(pull, creep, p, y):
    """What the bracket of the gap is at most for the sizes p and y, by part (a) as printed."""
    best = np.linalg.norm(
        y[..., None] * flat_deviator(pull)[..., None, :] + p[..., None] * creep[..., None, :],
        axis=-1,
    )
    return best - p * y - (pull * creep).sum(-1)[..., None]


def mises_gap(pull, creep, low, high, power, harmed):
    """The gap for the band between two power laws with a harm `harmed` times the rate: the search
    of part (a). For one p the bracket is convex in y, so y is at an end of the band."""
    size, rate = np.linalg.norm(flat_deviator(pull), axis=-1), np.linalg.norm(creep, axis=-1)
    top = 2 * (size + harmed) + (2 * rate / low) ** (1 / power) + 1e-12
    left, right = 0 * top, top
    for _ in range(4):
        p = left[..., None] + np.linspace(0, 1, 201) * (right - left)[..., None]
        value = np.max(
            [
                mises_excess(pull, creep, p, y) + harmed[..., None] * y
                for y in (low[..., None] * p**power, high[..., None] * p**power)
            ],
            0,
        )
        best = np.take_along_axis(p, value.argmax(-1)[..., None], -1)[..., 0]
        step = (right - left) / 100
        left, right = np.maximum(best - step, 0), best + step
    return value.max(-1)


def mises_history(rng, model):
    """A material in a band of von Mises creep that moves in time, and a trial near it or far away.
    The stress of the truth is drawn, and the creep rate of the trial is that of the truth and that
    of a difference, which leaves the residual stress."""
    points = len(model.weights)
    raw, _, _ = drawn_steps(rng, (points, 3, 3), None, True)
    stress = (raw + np.swapaxes(raw, -1, -2)).reshape(-1, points, 9) / 2
    count = len(stress)
    power = rng.uniform(1, 6)
    low = 10 ** rng.uniform(-1, 1, (count, points))
    high = low * (1 + rng.choice([0, 0.01, 1, 20]) * rng.random((count, points)))
    size = np.linalg.norm(flat_deviator(stress), axis=-1)
    rate = low + rng.choice([0, 0.5, 1]) * (high - low)
    creep = (rate * size ** (power - 1))[..., None] * flat_deviator(stress)
    first = flat_deviator(drawn_symmetric(rng, (points,), 3)) * rng.integers(2)
    apart, apart_rate, _ = drawn_steps(rng, (points, 3, 3), first.reshape(points, 3, 3), False)
    far = 10 ** rng.uniform(-4, 0.5)
    apart, apart_rate = (
        far * flat_deviator((part + np.swapaxes(part, -1, -2)).reshape(-1, points, 9) / 2)
        for part in (apart, apart_rate)
    )
    left, _ = model.solve(np.zeros(model.whole.shape[0]), apart)
    start, _ = model.solve(np.zeros(model.whole.shape[0]), far * first)
    return stress, creep, stress + left, creep + apart_rate, (low, high, power), start


def test_exhaustion_drawn_backwards():
    """Draws three-dimensional meshes, bands of von Mises creep of any width that jump in time, true
    rates at the edges and inside, ductilities that jump and touch their least value, weights
    that are zero at some points, k over four decades."""
    rng = np.random.default_rng(723)
    close = 0
    for _ in range(60):
        model = drawn_model(rng, 3)
        points = len(model.weights)
        stress, creep, trial, trial_rate, band, start = mises_history(rng, model)
        least = 10 ** rng.uniform(-2, 1, points)
        ductility = least * (1 + rng.integers(2) * rng.exponential(size=stress.shape[:2]))
        w = rng.random(points) * rng.integers(0, 2, points)
        w[rng.integers(points)] = 1.0
        w /= model.weights @ w
        k = 10 ** rng.uniform(-3, 1)
        clock = np.tile(SHARES, len(stress) // len(SHARES))
        damage = clock @ (np.sqrt(2 / 3) * np.linalg.norm(creep, axis=-1) / ductility)
        harmed = np.broadcast_to(k * w * np.sqrt(2 / 3) / least, stress.shape[:2])
        gap = mises_gap(trial, trial_rate, *band, harmed)
        bound = (clock @ gap @ model.weights + model.energy(start)) / k
        mean = model.weights @ (w * damage)
        assert mean <= bound * (1 + 1e-6)
        close += bound < 2 * mean
    assert close > 3


def bar_gap(pull, creep, low, high, power, harmed):
    """The gap of points with one stress, for the band between two power laws of both signs, with
    a harm `harmed` times the size of the rate: a search over the stress, for each sign and edge."""
    best = np.full(pull.shape, -np.inf)
    top = 2 * (np.abs(pull) + harmed) + (2 * np.abs(creep) / low) ** (1 / power) + 1e-12
    for sign, edge in itertools.product((-1, 1), (low, high)):
        left, right = 0 * top, top
        for _ in range(4):
            x = left[..., None] + np.linspace(0, 1, 201) * (right - left)[..., None]
            y = edge[..., None] * x**power
            value = (pull[..., None] - sign * x) * (sign * y - creep[..., None])
            value += harmed[..., None] * y
            found = np.take_along_axis(x, value.argmax(-1)[..., None], -1)[..., 0]
            step = (right - left) / 100
            left, right = np.maximum(found - step, 0), found + step
        best = np.maximum(best, value.max(-1))
    return best


def filled(part, dimension):
    """The tensors of an element with one or two dimensions, with the stresses that are zero."""
    whole = np.zeros((*part.shape[:-1], 3, 3))
    whole[..., :dimension, :dimension] = part.reshape(*part.shape[:-1], dimension, dimension)
    return whole.reshape(*part.shape[:-1], 9)


@pytest.mark.parametrize("dimension", [1, 2], ids=["one stress", "plane stress"])
def test_exhaustion_where_stresses_are_zero(dimension):
    """Draws bars, where the equivalent rate is the size of the rate, and plates in plane stress,
    where it counts the strain through the thickness that the element leaves out. The bands, the
    truth, the trial and the ductility are as in `test_exhaustion_drawn_backwards`."""
    rng = np.random.default_rng(750 + dimension)
    kept = np.outer(np.arange(3) < dimension, np.arange(3) < dimension).ravel()
    close = 0
    for _ in range(120):
        model = drawn_model(rng, dimension)
        points = len(model.weights)
        shape = (points, dimension, dimension)

        def tensors(field, model=model, size=dimension**2):
            return (field + np.swapaxes(field, -1, -2)).reshape(-1, len(model.weights), size) / 2

        stress = tensors(drawn_steps(rng, shape, None, True)[0])
        count = len(stress)
        power = rng.uniform(1, 6)
        low = 10 ** rng.uniform(-1, 1, (count, points))
        high = low * (1 + rng.choice([0, 0, 0.01, 1, 20]) * rng.random((count, points)))
        speed = low + rng.choice([0, 0.5, 1]) * (high - low)
        first = tensors(rng.normal(size=shape)).reshape(shape) * rng.integers(2)
        far = 10 ** rng.uniform(-4, 0.5)
        apart, apart_rate, _ = drawn_steps(rng, shape, first, False)
        apart, apart_rate = far * tensors(apart), far * tensors(apart_rate)
        none = np.zeros(model.whole.shape[0])
        trial = stress + model.solve(none, apart)[0]
        start = model.solve(none, far * first.reshape(points, -1))[0]

        least = 10 ** rng.uniform(-2, 1, points)
        ductility = least * (1 + rng.integers(2) * rng.exponential(size=(count, points)))
        w = rng.random(points)
        k = 10 ** rng.uniform(-3, 1)
        if dimension == 1:
            creep = speed[..., None] * np.sign(stress) * np.abs(stress) ** power
            equivalent = np.abs(creep[..., 0])
            # The same number from the full tensor of a bar that keeps its volume.
            thin = creep * np.diag([1, -0.5, -0.5]).ravel()
            assert np.allclose(np.sqrt(2 / 3) * np.linalg.norm(thin, axis=-1), equivalent)
            harmed = np.broadcast_to(k * w / least, equivalent.shape)
            rate = (creep + apart_rate)[..., 0]
            gap = bar_gap(trial[..., 0], rate, low, high, power, harmed)
        else:
            shear = flat_deviator(filled(stress, 2))
            strength = np.linalg.norm(shear, axis=-1)
            whole = (speed * strength ** (power - 1))[..., None] * shear
            equivalent = np.sqrt(2 / 3) * np.linalg.norm(whole, axis=-1)
            rate = filled(whole[..., kept] + apart_rate, 2)
            rate[..., 8] = -rate[..., 0] - rate[..., 4]
            harmed = np.broadcast_to(k * w * np.sqrt(2 / 3) / least, equivalent.shape)
            gap = mises_gap(filled(trial, 2), rate, low, high, power, harmed)
        clock = np.tile(SHARES, count // len(SHARES))
        mean = clock @ (equivalent / ductility) @ (model.weights * w)
        bound = (clock @ gap @ model.weights + model.energy(start)) / k
        assert mean <= bound * (1 + 1e-6)
        close += bound < 1.1 * mean
    assert close > 3


def test_gap_two_numbers():
    """(a) Draws trials whose creep has no trace, continuous curves 0 <= g <= h that are zero at
    zero and need not rise, and pairs of the band with any mean stress and direction; harm of p
    and y. (b) Draws the stresses that the element sets to zero, any creep rate in those
    directions, and a harm of the full tensors."""
    rng = np.random.default_rng(743)
    for _ in range(300):
        pull = drawn_symmetric(rng, (), 3) * 10 ** rng.uniform(-1, 1)
        creep = flat_deviator(drawn_symmetric(rng, (), 3)) * rng.choice([0, 0.1, 1, 10])
        lift, wave, power = rng.uniform(0, 2), rng.uniform(0, 0.9), rng.uniform(0.3, 4)
        p = np.concatenate([[0.0], np.geomspace(1e-3, 1e2, 300)])
        low = lift * p**power * (1 + wave * np.sin(p))
        y = low * (1 + rng.uniform(0, 3) * rng.choice([0, 1, *rng.random(5)], len(p)))
        factor, mixed = rng.normal(size=2)
        harm = factor * y + mixed * np.sin(p * y)
        printed = mises_excess(pull, creep, p, y) + harm
        # The pair along the sum reaches it, and no pair with other directions passes it.
        along = y[:, None] * flat_deviator(pull) + p[:, None] * creep
        length = np.linalg.norm(along, axis=-1, keepdims=True)
        other = flat_deviator(drawn_symmetric(rng, (20, len(p)), 3))
        other /= np.linalg.norm(other, axis=-1, keepdims=True)
        direction = np.concatenate(
            [np.where(length > 0, along / (length + 1e-300), other[0])[None], other]
        )
        x = p[:, None] * direction + rng.normal(size=(21, len(p), 1)) * np.eye(3).ravel()
        rate = y[:, None] * direction
        value = ((pull - x) * (rate - creep)).sum(-1) + harm
        room = 1e-9 * (1 + abs(printed) + p * y + abs(pull @ creep) + p * np.abs(x).max((0, 2)))
        assert np.all(value <= printed + room)
        assert np.all(value[0] >= printed - room)

        # (b) A bar, plane stress, or a shell: `kept` are the stresses that the element has.
        kept = np.array([[1, 0, 0], [0, 0, 0], [0, 0, 0]], bool)
        for more in ([(0, 1), (1, 0), (1, 1)], [(0, 2), (2, 0), (1, 2), (2, 1)])[: rng.integers(3)]:
            kept[tuple(zip(*more, strict=True))] = True
        kept = kept.ravel()
        tensor = drawn_symmetric(rng, (40,), 3) * kept
        strength = np.linalg.norm(flat_deviator(tensor), axis=-1)
        speed = rng.uniform(1, 3, 40) * lift * strength ** (power - 1)
        rates = speed[:, None] * flat_deviator(tensor)
        # The work of the element has its own parts only; the harm has those that it leaves out.
        harm = rng.exponential() * rng.integers(2) * np.linalg.norm(rates, axis=-1)
        own = ((pull * kept - tensor) * (rates - creep))[:, kept].sum(-1) + harm
        solid = mises_excess(pull * kept, creep, strength, speed * strength) + harm
        assert np.all(own <= solid + 1e-9 * (1 + abs(solid) + strength**2 * speed))


def test_gap_curve_and_steps():
    """(c) Draws curves that rise in steps, stay flat or are smooth, for one stress of both signs
    and for von Mises creep. (d) Draws bands of any pairs, harm, a stress that moves on a straight
    line at a steady speed, and instants in the step."""
    rng = np.random.default_rng(744)
    for _ in range(300):
        steps, lifts = np.sort(rng.normal(size=6)), rng.exponential(size=6) * rng.integers(0, 2, 6)
        smooth = rng.exponential() * rng.integers(2)
        curve = lambda x: ((x[..., None] >= steps) @ lifts) + smooth * np.sinh(x)  # noqa: B023,E731
        x = np.concatenate([rng.normal(size=200) * 2, steps])
        bracket = (x[:, None] - x) * (curve(x) - curve(x)[:, None])
        assert np.all(bracket <= 1e-12) and np.all(np.diag(bracket) == 0)
        tensor = drawn_symmetric(rng, (100,), 3)
        strength = np.linalg.norm(flat_deviator(tensor), axis=-1)
        floor = curve(np.zeros(1)) * rng.integers(2)
        rate = ((curve(strength) - floor) / strength)[:, None] * flat_deviator(tensor)
        bracket = ((tensor[:, None] - tensor) * (rate - rate[:, None])).sum(-1)
        assert bracket.max() <= 1e-12 * (1 + rate.max())

        parts = rng.integers(1, 10)
        start, end, creep = rng.normal(size=(3, parts)) * 3
        stresses, rates = rng.normal(size=(2, rng.integers(1, 30), parts))
        harm = rng.normal(size=len(rates)) * rng.integers(2)
        instants = np.sort(np.concatenate([[0, 1], rng.random(200)]))
        path = start + instants[:, None] * (end - start)
        gap = np.max(((path[:, None] - stresses) * (rates - creep)).sum(-1) + harm, axis=1)
        chord = gap[0] + instants * (gap[-1] - gap[0])
        assert np.all(gap <= chord + 1e-12 * (1 + abs(gap).max()))
        assert np.trapezoid(gap, instants) <= (gap[0] + gap[-1]) / 2 + 1e-12 * (1 + abs(gap).max())


def power_series(rng, shape, dimension, degree=3):
    """Coefficients of random polynomials of the roots of the coordinates."""
    return rng.normal(size=(*shape, *[degree] * dimension))


def series_at(coefficients, roots, axis=None):
    """The value of such polynomials at the points, or their derivative along one coordinate."""
    dimension, degree = roots.shape[-1], coefficients.shape[-1]
    order = np.arange(degree)
    for a in reversed(range(dimension)):
        root = roots[:, a, None]
        powers = root**order
        if a == axis:
            # The derivative of s^j along s^2 is j s^(j-2) / 2: it has no limit at the face s = 0.
            powers = np.where(order > 0, order * root ** (order - 2.0) / 2, 0)
        coefficients = (
            coefficients @ powers.T
            if a == dimension - 1
            else np.einsum("...jp,pj->...p", coefficients, powers)
        )
    return coefficients


@pytest.mark.parametrize("dimension", [1, 2, 3, 4])
def test_weak_form_roots(dimension):
    """Draws symmetric stresses and displacements that are continuous up to the faces of a block
    from the corner 0, but have no derivative on the faces through 0; and a second block below the
    first, in which every stress but the traction jumps and the slope of v jumps."""
    rng = np.random.default_rng(840 + dimension)
    axes = range(dimension)
    nodes, shares = np.polynomial.legendre.leggauss(6)
    nodes, shares = (nodes + 1) / 2, shares / 2

    def cube(values, count):
        return np.array(list(itertools.product(values, repeat=count))).reshape(
            len(values) ** count, count
        )

    unit, share = cube(nodes, dimension), cube(shares, dimension).prod(1)
    flat, flat_share = cube(nodes, dimension - 1), cube(shares, dimension - 1).prod(1)

    def symmetric(shape_rng):
        raw = power_series(shape_rng, (dimension, dimension), dimension)
        return raw + np.swapaxes(raw, 0, 1)

    for _ in range(8 if dimension < 4 else 2):
        sides = rng.uniform(0.3, 3, dimension)
        ends = np.sqrt(sides)
        stress, moved = symmetric(rng), power_series(rng, (dimension,), dimension)
        # The block below is the mirror image across the face x_0 = 0. There the two agree in the
        # traction and in v, and in nothing else.
        below, moved_below = symmetric(rng), power_series(rng, (dimension,), dimension)
        for a in axes:
            for pair in {(a, 0), (0, a)}:
                below[pair][0] = stress[pair][0]
        moved_below[:, 0] = moved[:, 0]
        depth = rng.uniform(0.3, 3)
        total = np.zeros(2)
        for sign, tensor, field, first in (
            (1, stress, moved, sides[0]),
            (-1, below, moved_below, depth),
        ):
            size = np.array([first, *sides[1:]])
            ends = np.sqrt(size)
            roots = unit * ends
            volume = share * (2 * roots * ends).prod(1)
            turn = np.array([sign, *[1] * (dimension - 1)])
            s = series_at(tensor, roots)
            slope = np.stack([series_at(field, roots, b) * turn[b] for b in axes], 1)
            force = -sum(series_at(tensor[:, b], roots, b) * turn[b] for b in axes)
            strain = (slope + np.swapaxes(slope, 0, 1)) / 2
            inside = (s * strain).sum((0, 1)) @ volume
            outside = (force * series_at(field, roots)).sum(0) @ volume
            faces = 0.0
            shared = 0.0
            for b in axes:
                rest = np.delete(ends, b)
                on = flat * rest
                area = flat_share * (2 * on * rest).prod(1)
                for at, normal in ((ends[b], 1.0), (0.0, -1.0)):
                    where = np.insert(on, b, at, axis=1)
                    traction = series_at(tensor[:, b], where) * normal * turn[b]
                    work = (traction * series_at(field, where)).sum(0) @ area
                    faces += work
                    if b == 0 and at == 0:
                        shared = work
            assert inside == pytest.approx(outside + faces, rel=1e-9, abs=1e-9)
            total += inside - outside - (faces - shared), shared
        # The shared face does no work in the two blocks together.
        assert total == pytest.approx([0, 0], abs=1e-8 * (1 + abs(inside) + abs(faces)))


class Spaces:
    """A model or a body by its two spaces: stresses that carry no load, and strains that fit a
    displacement. Every history of the difference of two materials is made of them."""

    def __init__(self, weights, compliance, free, fitting):
        self.weights, self.compliance, self.free, self.fitting = weights, compliance, free, fitting

    def add(self, first, second):
        return np.einsum("i,ia,ia->", self.weights, first, second)

    def soft(self, stress):
        return np.einsum("iab,ib->ia", self.compliance, stress)


def model_spaces(rng):
    """A finite element model of three dimensions."""
    model = drawn_model(rng, 3)
    points, moves = len(model.weights), model.whole.shape[0]
    whole = np.einsum("i,iav->via", model.weights, model.matrices).reshape(moves, -1)
    raw = drawn_symmetric(rng, (4, points), 3).reshape(4, -1)
    free = raw - raw @ np.linalg.pinv(whole) @ whole
    fitting = np.einsum("iav,jv->jia", model.matrices, rng.normal(size=(3, moves)))
    return Spaces(model.weights, model.compliance, free.reshape(4, points, 9), fitting)


def sphere_spaces(rng):
    """A thick sphere of two layers under any radial loads, with exact integrals over its volume.
    Near the layer's end some stresses and strains grow without limit like the distance to the
    power -1/5, with a finite energy, and the stress along the wall jumps."""
    inner, middle, outer = np.cumsum([1, *rng.uniform(0.2, 1, 2)])
    nodes, shares = np.polynomial.legendre.leggauss(20)
    nodes, shares = (nodes + 1) / 2, shares / 2
    radius, volume, free, fitting, compliance = [], [], [], [], []
    draw = rng.normal(size=(7, 2, 4))
    joint = rng.normal(size=7)
    for side, end in enumerate((inner, outer)):
        depth = end - middle
        r = middle + depth * nodes**5
        slope = 5 * depth * nodes**4
        radius.append(r)
        volume.append(4 * np.pi * r**2 * shares * abs(slope))
        order = np.array([4, 5, 7, 10])
        parts = []
        for j in range(7):
            # A continuous function of the radius with a kink at the end of the layer.
            value = joint[j] + nodes[:, None] ** order @ draw[j, side]
            rate = (order * nodes[:, None] ** (order - 1.0)) @ draw[j, side] / slope
            if j < 4:  # a stress, zero at both surfaces; equilibrium gives the stress around
                value, rate = value * (1 - nodes), rate * (1 - nodes) - value / slope
                parts.append((value, value + r * rate / 2))
            else:  # the strains of a radial displacement
                parts.append((rate, value / r))
        fields = np.zeros((7, len(r), 9))
        for j, (across, around) in enumerate(parts):
            fields[j][:, 0], fields[j][:, 4], fields[j][:, 8] = across, around, around
        free.append(fields[:4])
        fitting.append(fields[4:])
        compliance.append(np.repeat(drawn_hooke(rng, 1, 3), len(r), 0))
    return Spaces(
        np.concatenate(volume), np.concatenate(compliance),
        np.concatenate(free, 1), np.concatenate(fitting, 1),
    )  # fmt: skip


def test_body_sphere():
    """Draws a sphere of two layers without a mesh, whose stresses may grow without limit at the
    face between them, any history of stress that jumps in time, any creep strain, any load, any
    unit load of finite energy, and harm of both signs. The bound misses the truth by the energy
    that is left."""
    rng = np.random.default_rng(850)
    for number in range(120):
        body = sphere_spaces(rng)
        count = len(body.weights)
        displacement = number % 2
        k = 10 ** rng.uniform(-2, 2)
        unit_strain = np.tensordot(rng.normal(size=3), body.fitting, 1)
        unit = np.einsum("iab,ib->ia", np.linalg.inv(body.compliance), unit_strain)
        self_work = body.add(unit, unit_strain)
        a, a_rate, a_end = drawn_steps(rng, (4,), rng.normal(size=4) * rng.integers(2), False)
        b, b_rate, b_end = drawn_steps(rng, (3,), rng.normal(size=3), False)
        shape = drawn_symmetric(rng, (2, count), 3)
        s, _, _ = drawn_steps(rng, (2,), None, True)
        _, c_rate, _ = drawn_steps(rng, (2,), np.zeros(2), False)
        harm = drawn_harm(rng, count, 9)
        paid = done = 0.0
        for q in range(len(a)):
            left = np.tensordot(a[q], body.free, 1) + displacement * k * unit
            stress = np.tensordot(s[q], shape, 1)
            rate = np.tensordot(c_rate[q], shape[::-1], 1)
            # The fit of the difference of the two histories gives the creep rate of the trial.
            trial_rate = (
                rate
                + np.tensordot(b_rate[q], body.fitting, 1)
                - body.soft(np.tensordot(a_rate[q], body.free, 1))
            )
            gap = (left * (rate - trial_rate)).sum(-1)
            amount = 0 * gap if displacement else harm(stress, rate)
            clock = SHARES[q % len(SHARES)]
            paid += clock * body.weights @ (gap + k * amount)
            done += clock * body.weights @ (amount + 0 * gap)
        begin = drawn_begin(a, a_rate)
        residual = np.tensordot(begin, body.free, 1)
        paid += body.add(residual, body.soft(residual)) / 2
        over = np.tensordot(a_end, body.free, 1)
        missed = body.add(over, body.soft(over)) / 2 / k
        if displacement:
            moved = rng.normal()
            strain = np.tensordot(drawn_begin(b, b_rate), body.fitting, 1)
            first = strain - body.soft(residual + k * unit)
            trial_moved = moved + body.add(unit, np.tensordot(b_end, body.fitting, 1))
            bound = trial_moved - k * self_work + paid / k - body.add(unit, first)
            done = moved
        else:
            bound = paid / k
        room = 1e-8 * (1 + abs(bound) + abs(done) + missed + k * self_work)
        assert done <= bound + room
        assert bound - done == pytest.approx(missed, abs=room)


def drawn_begin(field, rate):
    """The start of a field from `drawn_steps`."""
    return field[0] - NODES[0] * rate[0]


def test_weak_damage_sphere():
    """Draws a sphere of two layers without a mesh, creep rates without a change of volume,
    ductilities that differ from point to point and jump in time, weights that pick a region or
    vary, bands of one to three pairs. Then two fields of damage that differ in a small region."""
    rng = np.random.default_rng(914)
    for _ in range(120):
        body = sphere_spaces(rng)
        count = len(body.weights)
        k = 10 ** rng.uniform(-2, 2)
        a, a_rate, a_end = drawn_steps(rng, (4,), rng.normal(size=4) * rng.integers(2), False)
        b_rate = drawn_steps(rng, (3,), np.zeros(3), False)[1]
        weight = rng.exponential(size=count) * (rng.random(count) < rng.choice([0.2, 1]))
        least = 10 ** rng.uniform(-2, 1)
        most = rng.choice([0, 1, 10])
        clock = np.tile(SHARES, len(a) // len(SHARES))
        paid, damage = 0.0, np.zeros(count)
        others = drawn_symmetric(rng, (rng.integers(3), 2, count), 3)
        for q in range(len(a)):
            left = np.tensordot(a[q], body.free, 1)
            stress, rate = drawn_symmetric(rng, (2, count), 3)
            rate = flat_deviator(rate)
            trial_rate = (
                rate
                + np.tensordot(b_rate[q], body.fitting, 1)
                - body.soft(np.tensordot(a_rate[q], body.free, 1))
            )
            pairs = [(stress, rate), *((x, flat_deviator(y)) for x, y in others)]
            gap = np.max(
                [
                    ((stress + left - x) * (y - trial_rate)).sum(-1)
                    + k * weight * np.sqrt(2 / 3) * np.linalg.norm(y, axis=-1) / least
                    for x, y in pairs
                ],
                0,
            )
            ductility = least * (1 + most * rng.random(count))
            paid += clock[q] * body.weights @ gap
            damage += clock[q] * np.sqrt(2 / 3) * np.linalg.norm(rate, axis=-1) / ductility
        residual = np.tensordot(drawn_begin(a, a_rate), body.free, 1)
        bound = (paid + body.add(residual, body.soft(residual)) / 2) / k
        mean = body.weights @ (weight * damage)
        assert mean <= bound * (1 + 1e-9)
        if len(pairs) == 1 and most == 0:
            over = np.tensordot(a_end, body.free, 1)
            assert bound - mean == pytest.approx(
                body.add(over, body.soft(over)) / 2 / k, abs=1e-8 * bound
            )
        # The weak form of one region tells apart two fields that differ where there is volume.
        other = damage + np.where(rng.random(count) < 0.1, rng.normal(size=count), 0)
        region = other > damage if (other > damage).any() else other < damage
        assert not region.any() or body.weights @ (region * (other - damage)) != 0


def yield_backwards(rng, body, displacement, steady):
    """One history of metal that yields, one trial, the bound of the two and the energy left. With
    `steady` stresses, no hardening and a trial that flows along the effective stress of the metal,
    nothing else is lost."""
    count, parts = body.weights.size, 9
    k = 10 ** rng.uniform(-1, 1)
    hardening = 10 ** rng.uniform(-2, 1, count) * rng.integers(0, 2, count) * (not steady)
    unit_strain = np.tensordot(rng.normal(size=len(body.fitting)), body.fitting, 1)
    unit = np.einsum("iab,ib->ia", np.linalg.inv(body.compliance), unit_strain)
    jumps = np.array([0, *np.sort(rng.random(3)), 1])

    def waves(shape):
        """A smooth history and its rate."""
        first, second, speed = rng.normal(size=(3, *shape))
        return (
            lambda t: first + second * np.sin(3 * speed * t),
            lambda t: 3 * speed * second * np.cos(3 * speed * t),
        )

    a, a_rate = waves((len(body.free),))
    if steady:
        a, a_rate = (lambda t, a=a: a(0)), (lambda t: 0 * a(0))
    b, b_rate = waves((len(body.fitting),))
    small = rng.choice([0.1, 1, 5])
    creep = flat_deviator(drawn_symmetric(rng, (2, count), 3))
    trial_plastic = flat_deviator(drawn_symmetric(rng, (2, count), 3)) * rng.integers(2)
    trial_start = drawn_symmetric(rng, (count,), 3) * rng.integers(2)
    inside = drawn_symmetric(rng, (len(jumps) - 1, 2, count), 3)
    # The effective stress of the trial moves on lines and jumps with the load; it stays below 1
    # at its ends and so between them.
    inside /= np.linalg.norm(flat_deviator(inside), axis=-1, keepdims=True).max((0, 1))
    least = rng.uniform(1, 1.5, count)
    speed, beat = 10 ** rng.uniform(-1, 1, count), rng.uniform(0, 20)
    weight = rng.exponential(size=count) * rng.integers(0, 2, count)
    ductility = 10 ** rng.uniform(-1, 1)

    def left(t):
        return small * np.tensordot(a(t), body.free, 1) + displacement * k * unit

    if steady:
        # Then the metal has at each point at least the effective stress of the trial.
        inside[:] = inside[0, 0] * np.linalg.norm(flat_deviator(left(0)), axis=-1)[:, None] / 2

    def at(t, plastic, piece):
        """All fields at one instant."""
        share = (t - jumps[piece]) / (jumps[piece + 1] - jumps[piece])
        trial_inner = inside[piece, 0] + share * (inside[piece, 1] - inside[piece, 0])
        flow = np.cos(beat * t) * trial_plastic[0] + trial_plastic[1]
        trial_all = (
            trial_start
            + trial_plastic[1] * t
            + trial_plastic[0] * (np.sin(beat * t) / beat if beat else t)
        )
        trial_stress = trial_inner + hardening[:, None] * trial_all
        stress = trial_stress - left(t)
        inner = stress - hardening[:, None] * plastic
        size = np.linalg.norm(flat_deviator(inner), axis=-1)
        if steady:
            flow = (1.1 + np.cos(beat * t)) * flat_deviator(inner)
        rate = (not steady) * speed * np.maximum(size - least, 0) * (1 + np.sin(beat * t))
        plastic_rate = (rate / size)[:, None] * flat_deviator(inner)
        creep_rate = creep[0] * np.cos(5 * t) + creep[1]
        trial_creep = (
            creep_rate
            + plastic_rate
            + np.tensordot(b_rate(t), body.fitting, 1)
            - small * body.soft(np.tensordot(a_rate(t), body.free, 1))
            - flow
        )
        return stress, trial_stress, trial_inner, size, creep_rate, plastic_rate, trial_creep, flow

    def rates(t, state, piece):
        plastic = state[: count * parts].reshape(count, parts)
        stress, trial, trial_inner, _, c, p, trial_c, flow = at(t, plastic, piece)
        harm = (1 - displacement) * weight * np.sqrt(2 / 3) * np.linalg.norm(c, axis=-1) / ductility
        gap = ((trial - stress) * (c - trial_c)).sum(-1) + k * harm
        spent = gap - (trial_inner * flow).sum(-1)
        added = [body.weights @ spent, body.weights @ harm]
        return np.concatenate([p.ravel(), np.linalg.norm(flow, axis=-1), added])

    # The yield value of the metal is the size of its effective stress where that is above
    # `least`: so it lies between `least` and the largest size that is met.
    first_plastic = drawn_symmetric(rng, (count,), 3) * rng.integers(2)
    state = np.concatenate([first_plastic.ravel(), np.zeros(count + 2)])
    most = np.zeros(count) if steady else least.copy()
    for piece, ends in enumerate(itertools.pairwise(jumps)):
        run = solve_ivp(rates, ends, state, args=(piece,), rtol=1e-8, atol=1e-9, max_step=0.05)
        for t, y in zip(run.t, run.y.T, strict=True):
            most = np.maximum(most, at(t, y[: count * parts].reshape(count, parts), piece)[3])
        state = run.y[:, -1]
    length = state[count * parts : -2]
    plastic = state[: count * parts].reshape(count, parts)
    _, trial, trial_inner, *_ = at(1.0, plastic, len(jumps) - 2)
    trial_end = (trial - trial_inner) / np.where(hardening > 0, hardening, 1)[:, None]

    def energy(over, between):
        return (
            body.add(over, body.soft(over)) + body.weights @ (hardening * (between**2).sum(-1))
        ) / 2

    residual = left(0) - displacement * k * unit
    begin = energy(residual, trial_start - first_plastic)
    over = energy(left(1) - displacement * k * unit, trial_end - plastic)
    paid, done = body.weights @ (most * length) + state[-2], state[-1]
    bound = (paid + begin) / k
    if displacement:
        apart = np.tensordot(b(0), body.fitting, 1) - body.soft(left(0))
        done = rng.normal()
        trial_moved = done + body.add(unit, np.tensordot(b(1), body.fitting, 1))
        bound += trial_moved - k * body.add(unit, unit_strain) - body.add(unit, apart)
    return bound, done, over / k


@pytest.mark.parametrize("spaces", [model_spaces, sphere_spaces])
def test_yield_backwards(spaces):
    """Draws finite element models and spheres without a mesh; metal that creeps, hardens or not,
    and flows along its deviator with a yield value that changes in time and lies between the two
    limits; loads that jump while the plastic strain does not; trials that flow in any
    direction; any strains at the start of both."""
    rng = np.random.default_rng(1083)
    for number in range(20):
        steady = number % 5 < 2
        bound, done, left = yield_backwards(rng, spaces(rng), number % 2, steady)
        room = 1e-4 * (1 + abs(bound) + abs(done) + left)
        assert done + left <= bound + room
        if steady:
            assert bound - done == pytest.approx(left, abs=room)


# A third model, with yield in backward Euler steps, by a referee of the results from steady to
# layer. For such a step the balance of energy is an inequality in the direction of the theorems.


@dataclass
class Frame:
    """A few points with full stress tensors (six numbers, shears times the root of 2) or with one
    stress, and a few displacements."""

    weight: np.ndarray  # share of the volume of each point
    strain: np.ndarray  # strain of each point for each displacement
    soft: np.ndarray  # compliance of each point
    shape: np.ndarray  # what takes the deviator of a stress; for one stress the stress itself
    harden: np.ndarray  # hardening modulus of each point

    def balanced(self, load):
        """The elastic stress of a load."""
        stiff = np.linalg.inv(self.soft)
        whole = np.einsum("i,iam,iab,ibn->mn", self.weight, self.strain, stiff, self.strain)
        moved = np.linalg.solve(whole, load)
        return np.einsum("iab,ibm,m->ia", stiff, self.strain, moved)

    def locked(self, rng):
        """A random stress that balances no load."""
        stiff = np.linalg.inv(self.soft)
        misfit = np.einsum("iab,ib->ia", stiff, rng.normal(size=self.soft.shape[:2]))
        return misfit - self.balanced(self.carried(misfit))

    def carried(self, stress):
        return np.einsum("i,iam,ia->m", self.weight, self.strain, stress)

    def deviator(self, stress):
        return stress @ self.shape

    def stored(self, stress, plastic):
        """The elastic energy and the energy of hardening."""
        elastic = np.einsum("i,ia,iab,ib->", self.weight, stress, self.soft, stress) / 2
        return elastic + np.einsum("i,i,ia,ia->", self.weight, self.harden, plastic, plastic) / 2


def long(tensors):
    return np.linalg.norm(tensors, axis=-1)


def random_frame(rng, tensors: bool) -> Frame:
    points = int(rng.integers(1, 5))
    weight = rng.dirichlet(np.ones(points))
    modulus = np.exp(rng.uniform(-1, 1, points))
    harden = np.where(rng.random(points) < 0.3, 0.0, np.exp(rng.uniform(-3, 2, points)))
    if not tensors:
        strain = rng.normal(size=(points, 1, int(rng.integers(1, points + 1))))
        return Frame(weight, strain, 1 / modulus[:, None, None], np.eye(1), harden)
    poisson = rng.uniform(-0.8, 0.45, points)
    trace = np.array([1.0, 1, 1, 0, 0, 0])
    soft = np.array(
        [
            ((1 + ratio) * np.eye(6) - ratio * np.outer(trace, trace)) / stiff
            for ratio, stiff in zip(poisson, modulus, strict=True)
        ]
    )
    strain = rng.normal(size=(points, 6, int(rng.integers(1, 4))))
    return Frame(weight, strain, soft, np.eye(6) - np.outer(trace, trace) / 3, harden)


Creep = Callable[[int, np.ndarray], np.ndarray]


def implicit_step(frame: Frame, stress, plastic, load, surface, span, creep, soften=(0.0,)):
    """One backward Euler step at a steady load and steady given strains. `creep(stress)` is the
    creep rate of each point and may be given many stresses at once. The step takes the plastic flow
    along the deviator of the stress less H p, with the yield value `surface`. The energy balance of
    the paper holds for such a step as an inequality in the same direction, however long it is.
    `soften` rounds the corner of the yield condition, less and less, to help Newton's method."""
    points, parts = stress.shape
    moves = frame.strain.shape[2]
    old = np.einsum("iab,ib->ia", frame.soft, stress)

    def parted(unknown):
        new = unknown[..., : points * parts].reshape(*unknown.shape[:-1], points, parts)
        flow = unknown[..., points * parts : points * parts + points]
        reach = np.maximum(flow, 0)
        effective = frame.deviator(new) - frame.harden[:, None] * plastic
        effective = effective / (1 + reach * frame.harden)[..., None]
        return new, flow, reach, effective, unknown[..., points * parts + points :]

    def residual(unknown, rounded):
        new, flow, reach, effective, moved = parted(unknown)
        fit = np.einsum("iab,...ib->...ia", frame.soft, new) - old + span * creep(new)
        fit = fit + reach[..., None] * effective - np.einsum("iam,...m->...ia", frame.strain, moved)
        slack = surface - long(effective)
        # zero where neither is negative and one of them is zero
        yields = slack + flow - np.sqrt(slack**2 + flow**2 + rounded)
        balance = np.einsum("i,iam,...ia->...m", frame.weight, frame.strain, new) - load
        return np.concatenate([fit.reshape(*unknown.shape[:-1], -1), yields, balance], axis=-1)

    active = long(frame.deviator(stress) - frame.harden[:, None] * plastic) > surface - 1e-9
    unknown = np.concatenate([stress.ravel(), 1e-3 * active, np.zeros(moves)])
    for rounded in soften:
        off = residual(unknown, rounded)
        for _ in range(40):
            if np.abs(off).max() < 1e-11:
                break
            turned = residual(unknown + 1e-7 * np.eye(unknown.size), rounded) - off
            change = np.linalg.lstsq(turned.T / 1e-7, -off, rcond=1e-13)[0]
            for part in 0.5 ** np.arange(12):
                tried = residual(unknown + part * change, rounded)
                if np.linalg.norm(tried) < (1 - 0.1 * part) * np.linalg.norm(off):
                    break
            else:
                break
            unknown, off = unknown + part * change, tried
    if not np.abs(off).max() < 1e-9:
        return None
    new, _, reach, effective, _ = parted(unknown)
    return new, plastic + reach[:, None] * effective


def implicit_run(frame, stress, plastic, load, surface, steps, creep: Creep):
    """The stress, the plastic strain, the creep strain gained and the length of each step. `creep`
    gets the number of the step and the stress, `surface` is a function of that number."""
    history = []
    for number, span in enumerate(steps):
        todo = [span]
        while todo:
            part = todo.pop()
            step = (frame, stress, plastic, load, surface(number), part)
            now = implicit_step(*step, lambda s, n=number: creep(n, s))
            now = now or implicit_step(
                *step, lambda s, n=number: creep(n, s), (1e-1, 1e-3, 1e-5, 1e-7, 1e-9, 0.0)
            )
            if now is None:
                assert part > 1e-7 * span, "the step cannot be solved"
                todo += [part / 2, part / 2]
                continue
            stress, plastic = now
            history.append((stress, plastic, part * creep(number, stress), part))
    return tuple(np.array(column) for column in zip(*history, strict=True))


def hardened_start(rng, frame, safe, least=0.0):
    """A stress with the load of `safe`, a plastic strain and the least yield value of each point
    that has both the stress `safe` before hardening and this start within the yield surface. In
    half of the cases hardening has moved the surface towards the start, so that it stores much."""
    points = len(frame.weight)
    shift = rng.choice([least, 0.5, 1.5]) * frame.locked(rng)
    plastic = rng.choice([0, 0.5]) * frame.deviator(rng.normal(size=safe.shape))
    if rng.random() < 0.5:
        towards = frame.deviator(shift) / np.maximum(frame.harden, 0.05)[:, None]
        plastic = rng.uniform(0.5, 1.2) * towards
    plastic = plastic * (rng.random((points, 1)) < 0.8)
    start = safe + shift
    effective = frame.deviator(start) - frame.harden[:, None] * plastic
    needed = np.maximum(long(frame.deviator(safe)), long(effective))
    return start, plastic, np.maximum(needed, 0.05) + 1e-9


def moving_surface(rng, needed, count):
    """A yield value of each point in each step, never below `needed`."""
    surface = needed * rng.choice([1.0, 1.01, 1.5, 20], size=len(needed))
    return surface * (1 + rng.choice([0, 0.5]) * rng.random((count, len(needed))))


def steps_of_time(rng, count):
    return rng.dirichlet(np.ones(count)) * np.exp(rng.uniform(-2, 3))


def scattered(rng, frame, stress, count):
    """A von Mises band whose edges are the powers `slow` and `fast` times p^n of the size p of the
    deviator, and a material that is anywhere in it at each point and in each step."""
    points, power = len(frame.weight), rng.uniform(1, 8)
    usual = (
        np.exp(rng.uniform(-3, 1, points)) / np.maximum(long(frame.deviator(stress)), 0.1) ** power
    )
    slow = usual * (rng.random(points) > 0.2)
    fast = slow * rng.choice([1, 2, 10]) + usual * rng.choice([0, 0.1])
    place = rng.random((count, points)) ** rng.choice([0.01, 1, 3])

    def creep(number, now):
        deviator = frame.deviator(now)
        rate = slow + place[number] * (fast - slow)
        return (rate * long(deviator) ** (power - 1))[..., None] * deviator

    return power, fast, creep


def steady_bound(rng, number):
    """The harm of a material over the least of the printed bounds."""
    frame, count = random_frame(rng, tensors=number % 2 == 0), 40
    sizes = [0.0, 0.0, 0.3, 1] if number % 3 == 0 else [0.0, 0.3, 1, 2]
    load = rng.normal(size=frame.strain.shape[2]) * rng.choice(sizes)
    safe = frame.balanced(load) + rng.choice([0, 0.3, 1]) * frame.locked(rng)
    start, plastic, needed = hardened_start(rng, frame, safe)
    surface = moving_surface(rng, needed, count)
    power, fast, creep = scattered(rng, frame, safe, count)
    steps = steps_of_time(rng, count)
    stress, _, crept, _ = implicit_run(
        frame, start, plastic, load, lambda step: surface[step], steps, creep
    )
    size, start_energy = long(frame.deviator(safe)), frame.stored(start - safe, plastic)
    if number % 3 == 0:
        # the harm is the work of the stress on the creep: y |s| - (1 - k) p y, largest at
        # p = n |s| / ((1 - k) (n + 1)) on the fast edge
        harm = np.einsum("i,tia,tia->", frame.weight, stress, crept)
        numbers = np.linspace(0.01, 0.99, 50)
        gaps = [
            fast * (power * size / ((1 - k) * (power + 1))) ** power * size / (power + 1)
            for k in numbers
        ]
    else:
        # the harm is damage: y (|s| + k w sqrt(2/3) / ductility - p)
        weight = rng.random(len(size)) * (rng.random(len(size)) < 0.7)
        rate = weight * np.sqrt(2 / 3) / np.exp(rng.uniform(-1, 1, len(size)))
        softer = 1 + rng.random(crept.shape[:2]) * rng.choice([0, 1])  # any larger ductility
        harm = np.einsum("i,i,ti->", frame.weight, rate, long(crept) / softer)
        numbers = np.exp(np.linspace(-6, 6, 60))
        reach = [size + k * rate for k in numbers]
        gaps = [fast * (power * b / (power + 1)) ** power * b / (power + 1) for b in reach]
    bounds = [
        (steps.sum() * (frame.weight @ gap) + start_energy) / k
        for k, gap in zip(numbers, gaps, strict=True)
    ]
    assert harm <= min(bounds) * (1 + 1e-7) + 1e-9
    return harm / max(min(bounds), 1e-300)


def test_steady_for_any_balanced_stress():
    """200 structures of one to four points, with full tensors or one stress, a steady load, a
    residual stress and a plastic strain at the start, a yield value that may vary and any stress
    `s` that balances the load below it, a band of power laws and a material that jumps about in it.
    The bound is tried over the whole range of k, for damage and for the work of the stress."""
    rng = np.random.default_rng(71)
    reached = [steady_bound(rng, number) for number in range(200)]
    assert max(reached) > 0.95  # the bound cannot be much smaller


def locked_in_story(rng, number):
    """A structure without load, its energy at the start and its history. In every other case the
    creep law is not a sensible one: any linear function of the stress and a rate of its own."""
    frame, count = random_frame(rng, tensors=number % 4 < 2), 40
    points, parts = frame.strain.shape[:2]
    none = np.zeros((points, parts))
    start, plastic, needed = hardened_start(rng, frame, none, least=0.2)
    surface = moving_surface(rng, needed, count)
    steps = steps_of_time(rng, count)
    if number % 2:
        steps = steps / steps.sum() * rng.uniform(0.1, 2)
        linear = rng.normal(size=(count, points, parts, parts)) * rng.choice([0.1, 1])
        linear = linear + rng.choice([0, 1, 3]) * np.eye(parts)
        own = rng.normal(size=(count, points, parts)) * rng.choice([0, 0.3])

        def creep(step, stress):
            return np.einsum("iab,...ib->...ia", linear[step], stress) + own[step]

    else:
        _, _, creep = scattered(rng, frame, start, count)
    history = implicit_run(
        frame, start, plastic, np.zeros(frame.strain.shape[2]), lambda s: surface[s], steps, creep
    )
    return frame, frame.stored(start, plastic), history


def strain_of_locked_in_stress(rng, tensors):
    """The most that a mean creep strain reaches of the bound of part (b)."""
    frame, count = random_frame(rng, tensors), 40
    points, parts = frame.strain.shape[:2]
    start, plastic, needed = hardened_start(rng, frame, np.zeros((points, parts)), least=0.2)
    surface = moving_surface(rng, needed, count)
    # a rate h that never falls: a power with a sill and a smooth jump
    power = rng.uniform(0.5, 8)
    scale = 1 / max(np.sqrt(1.5) * long(frame.deviator(start)).max(), 0.1)
    sill, jump, where = rng.choice([0, 0.01]), rng.choice([0, 1]), rng.uniform(0.2, 0.9)

    def fastest(mises):
        return sill + (scale * mises) ** power + jump * (1 + np.tanh(20 * (scale * mises - where)))

    share = rng.random((count, points)) ** rng.choice([0.01, 1])

    def creep(step, stress):
        deviator = frame.deviator(stress)
        size = long(deviator)
        rate = share[step] * fastest(np.sqrt(1.5) * size) * np.sqrt(1.5)
        return (rate / (size + 1e-9 / scale))[..., None] * deviator

    history = implicit_run(
        frame,
        start,
        plastic,
        np.zeros(frame.strain.shape[2]),
        lambda step: surface[step],
        steps_of_time(rng, count),
        creep,
    )
    region = rng.random(points) < 0.5
    region[rng.integers(points)] = True
    volume = frame.weight[region].sum()
    strain = np.sqrt(2 / 3) * long(history[2]).sum(axis=0) @ (frame.weight * region) / volume
    level = np.exp(np.linspace(-5, 3, 200)) / scale
    bounds = frame.stored(start, plastic) / (level * volume) + history[3].sum() * fastest(level)
    assert strain <= bounds.min() * (1 + 1e-7) + 1e-9
    return strain / bounds.min()


def test_locked_in_for_any_creep_law():
    """Structures as for a steady load, but without one. (a) 100 cases, half of them with a creep
    law that is any linear function of the stress and may do work on the metal: the work on the
    creep strain is at most the energy at the start, at every time. (b) 80 cases with creep along
    the deviator below a rate that never falls: the mean strain of a random region, for 200 values
    of S."""
    rng = np.random.default_rng(72)
    reached = []
    for number in range(100):
        frame, energy, (stress, _, crept, _) = locked_in_story(rng, number)
        work = np.cumsum(np.einsum("i,tia,tia->t", frame.weight, stress, crept))
        assert work.max() <= energy * (1 + 1e-7) + 1e-9
        reached.append(work.max() / energy if energy else 0)
    assert max(reached) > 0.9
    assert max(strain_of_locked_in_stress(rng, bool(number % 2)) for number in range(80)) > 0.3


def test_locked_in_needs_a_body_without_load():
    """Two equal bars with E = 1 under the mean stress 1 in linear creep, one ten times slower, that
    start with the locked-in stress 0.2 and -0.2. The part of the stress that no load balances
    grows to 9 / 11, and its energy with it."""
    rates, unload = np.array([0.1, 1.0]), np.array([0.2, -0.2])
    run = solve_ivp(
        lambda _, c: rates * (1 + unload + c.mean() - c), (0, 80), [0, 0], rtol=1e-9, atol=1e-11
    )
    locked = unload + run.y[:, -1].mean() - run.y[:, -1]
    assert locked == pytest.approx([9 / 11, -9 / 11], abs=1e-6)


def test_faster_with_other_steps():
    """16 structures of one to four points with their own power laws of creep, a steady load, a
    residual stress and a plastic strain at the start, a steady yield value and hardening or none.
    The second metal, 0.2 to 5 times as fast, is solved with other time steps than the first. Its
    stress is that of the first at the time lambda t everywhere, and its creep strain too. Its
    plastic strain is the same where H > 0 or where nothing flows."""
    rng = np.random.default_rng(73)
    apart = 0
    for number in range(16):
        frame = random_frame(rng, tensors=number % 2 == 0)
        points = len(frame.weight)
        load = rng.normal(size=frame.strain.shape[2])
        load = load * rng.uniform(0.2, 2) / long(frame.balanced(load)).max()
        safe = frame.balanced(load)
        start, plastic, needed = hardened_start(rng, frame, safe, least=0.2)
        surface = needed * rng.choice([1.0, 1.05, 1.5], size=points)
        power, factor = rng.uniform(1, 6, points), np.exp(rng.uniform(-2, 0, points))

        def law(_, stress, frame=frame, power=power, factor=factor):
            deviator = frame.deviator(stress)
            return (factor * long(deviator) ** (power - 1))[..., None] * deviator

        ratio, total, count = np.exp(rng.uniform(-1.6, 1.6)), rng.uniform(0.5, 2), 12
        runs = []
        for speed, parts in ((1, 18), (ratio, 25)):
            # the steps grow with the time, and both runs meet 12 times
            steps = np.diff(total / speed * np.linspace(0, 1, count * parts + 1) ** 2)
            stress, flowed, crept, spans = implicit_run(
                frame,
                start,
                plastic,
                load,
                lambda _, surface=surface: surface,
                steps,
                lambda n, s, speed=speed, law=law: speed * law(n, s),
            )
            at = np.searchsorted(
                np.cumsum(spans) * speed, total * (np.arange(1, 13) / 12) ** 2 - 1e-9
            )
            runs.append((stress[at], np.cumsum(crept, axis=0)[at], flowed[at], flowed))
        (stress, crept, flowed, first), (other, other_crept, other_flowed, _) = runs
        close = 0.01 * (1 + np.abs(stress).max())
        assert np.abs(stress - other).max() < close
        assert np.abs(crept - other_crept).max() < 0.01 * (1 + np.abs(crept).max())
        still = np.abs(first - plastic).max(axis=(0, 2)) < 1e-9
        alike = still | (frame.harden > 0.04)
        assert np.abs(flowed - other_flowed)[:, alike].max(initial=0) < 0.02 * (
            1 + np.abs(flowed).max()
        )
        # read at the same time in place of lambda t the two would differ
        meet = (np.arange(1, 13) / 12) ** 2
        shared = total * meet[5] * min(1, 1 / ratio)
        apart += (
            abs(
                np.interp(shared, total * meet, crept[:, 0, 0])
                - np.interp(shared, total / ratio * meet, other_crept[:, 0, 0])
            )
            > 0.02
        )
    assert apart > 5


def uniaxial(rng):
    """Two curves of the creep rate that do not decrease with the stress and are zero at zero."""
    power, low = rng.uniform(0.5, 8), np.exp(rng.uniform(-2, 1))
    width, sill, where = rng.choice([1.0, 2, 10]), rng.choice([0, 1.0]), rng.uniform(0.2, 1.5)

    def curve(factor, extra):
        return lambda mises: np.minimum(
            factor * mises**power + extra * sill * np.maximum(mises - where, 0) ** 2, 1e3
        )

    return curve(low, 0), curve(low * width, 1)


def test_tube_under_a_pressure_that_jumps():
    """25 long tubes with b / a from 1.05 to 5 and a modulus that may change with the radius, under
    a pressure that jumps between 6 random values of either sign. The three normal stresses follow
    from the deviator at 24 radii and from equilibrium, without any use of the formulas. The metal
    is anywhere between its two uniaxial curves, from radius to radius and from dwell to dwell. The
    slow run and the fast run take the lower and the upper curve of the signed hoop rate. Then the
    steady stress at the bore for 40 tubes and exponents from 0.3 to 20, by its rates alone."""
    rng = np.random.default_rng(74)
    for number in range(25):
        inner, count = np.exp(rng.uniform(-1, 1)), 24
        outer = inner * (1 + np.exp(rng.uniform(-3, 1.4)))
        nodes, share = np.polynomial.legendre.leggauss(count)
        radius = (inner + outer) / 2 + nodes * (outer - inner) / 2
        share = share * (outer - inner) / 2
        modulus = np.exp(rng.uniform(-1, 1)) * (1 + rng.choice([0, 1]) * rng.random(count))
        slowest, fastest = uniaxial(rng)
        dwells = 6
        pressures = rng.uniform(-1, 1, dwells) * rng.choice([0.2, 1]) * np.log(outer / inner)
        if number % 2:
            pressures = np.abs(pressures)
        place = rng.random((dwells, count)) ** rng.choice([0.1, 1, 10])

        def deviator(crept, pressure, radius=radius, share=share, modulus=modulus, inner=inner):
            """The deviator (radial, hoop, axial) and the hoop strain at the bore. With no change of
            volume the deviator is 2 E / 3 times the elastic strain."""
            shape = (inner / radius) ** 2
            stiff = 2 * modulus / 3
            unit = share @ (
                stiff * 2 * shape / radius
            )  # pressure for the hoop strain 1 at the bore
            lost = share @ (stiff * (crept[1] - crept[0]) / radius)
            bore = (pressure + lost) / unit
            strain = np.array([-shape, shape, 0 * shape]) * bore
            return stiff * (strain - crept), bore

        def rate(dwell, stress, choice, place=place, slowest=slowest, fastest=fastest):
            mises = np.sqrt(1.5 * (stress**2).sum(axis=0))
            low, high = slowest(mises), fastest(mises)
            pulled = stress[1] >= stress[0]
            part = {
                "slow": np.where(pulled, 0, 1),
                "fast": np.where(pulled, 1, 0),
                "any": place[dwell],
            }[choice]
            return (low + part * (high - low)) * 1.5 * stress / np.maximum(mises, 1e-12)

        found = {}
        for choice in ("slow", "fast", "any"):
            crept, story = np.zeros((3, count)), []
            for dwell, pressure in enumerate(pressures):
                run = solve_ivp(
                    lambda _, c, dwell=dwell, pressure=pressure, choice=choice: rate(
                        dwell, deviator(c.reshape(3, -1), pressure)[0], choice
                    ).ravel(),
                    (0, 0.5),
                    crept.ravel(),
                    method="LSODA",
                    t_eval=np.linspace(0, 0.5, 6),
                    rtol=1e-8,
                    atol=1e-10,
                )
                assert run.success
                crept = run.y[:, -1].reshape(3, -1)
                for column in run.y.T:
                    now = column.reshape(3, -1)
                    stress, bore = deviator(now, pressure)
                    story.append((now[1], bore * (inner / radius) ** 2))
                    assert np.abs(stress[2]).max() < 1e-9  # halfway: no axial deviator
                    # equilibrium gives the radial stress, and the axial force is pi a^2 p
                    pull = stress[1] - stress[0]
                    assert share @ (pull / radius) == pytest.approx(pressure, abs=1e-9)
                    assert np.sqrt(1.5 * (stress**2).sum(axis=0)) == pytest.approx(
                        np.sqrt(3) / 2 * np.abs(pull), abs=1e-9
                    )
                    # the mean of radial and hoop stress over the ring, by parts:
                    # the integral of 2 r sigma_r is a^2 p less that of r^2 dsigma_r / dr
                    radial = inner**2 * pressure - share @ (radius * pull)
                    axial = radial + share @ (radius * pull)
                    assert axial == pytest.approx(inner**2 * pressure, abs=1e-9)
            found[choice] = np.array(story)
        room = 1e-6 * (1 + np.abs(found["fast"]).max())
        assert np.all(found["slow"] <= found["any"] + room)
        assert np.all(found["any"] <= found["fast"] + room)
    for _ in range(40):
        inner, wall, power = 1.0, 1 + np.exp(rng.uniform(-3, 2)), np.exp(rng.uniform(-1.2, 3))
        pressure = np.exp(rng.uniform(-1, 1))
        nodes, share = np.polynomial.legendre.leggauss(200)
        depth = (nodes + 1) / 2 * np.log(wall)  # ln (r / a)

        def carried(bore, power=power, wall=wall, depth=depth, share=share):
            """The pressure if the metal at the bore creeps under `bore`: the hoop rate falls with
            1 / r^2, so the equivalent rate does, and its stress is the root of order n."""
            mises = (bore**power * np.exp(-2 * depth)) ** (1 / power)
            return share @ (2 / np.sqrt(3) * mises) * np.log(wall) / 2

        bore = pressure / carried(1.0)
        printed = np.sqrt(3) / power * pressure * wall ** (2 / power) / (wall ** (2 / power) - 1)
        assert carried(bore) == pytest.approx(pressure)
        assert bore == pytest.approx(printed, rel=1e-8)


def test_life_of_strains_that_rise_and_fall():
    """2000 triples of continuous curves slow <= c <= fast from zero, which may rise and fall, for
    each of two mechanisms, with limits anywhere in their ranges and lives that may not end in the
    time of the run. (c) is no more than the assumption itself."""
    rng = np.random.default_rng(75)
    decided = 0
    for _ in range(2000):
        lives = []
        for speed in rng.permutation([1.0, rng.choice([0.05, 0.5, 1])]):
            wander = np.cumsum(rng.normal(rng.uniform(0, 0.3), 1, 300)) * speed
            below, above = np.abs(np.cumsum(rng.normal(size=(2, 300)), axis=1)) * rng.uniform(0, 1)
            curves = [wander - speed * below, wander, wander + speed * above]
            least = rng.uniform(0.5, 10)
            most = least * rng.choice([1, 1.2, 3])
            limit = rng.uniform(least, most)
            ends = [
                np.argmax(curve >= level) if np.any(curve >= level) else np.inf
                for curve, level in zip(curves, (most, limit, least), strict=True)
            ]
            assert ends[2] <= ends[1] <= ends[0]
            lives.append(ends)
        (slow, life, _), (_, other, fast) = lives
        if slow < fast:
            decided += 1
            assert life < other
    assert decided > 100


def creep_curves(rng):
    """Two curves g <= h of the creep rate that do not fall with stress or rise with strain."""
    power, soft = rng.uniform(1, 6), rng.uniform(0, 3)
    low = np.exp(rng.uniform(-3, 1))
    high, shift = low * rng.choice([1, 2, 10]), rng.choice([0, 0.3])

    def curve(factor, push):
        def rate(stress, strain):
            pushed = np.clip(stress + push, -4, 4)
            forward = np.sign(pushed) * np.abs(pushed) ** power
            # hardening slows forward creep and speeds recovery up, so more strain is less rate
            return factor * forward - soft * strain + push

        return rate

    if low != high and shift == 0 and rng.random() < 0.5:
        # for a stress of either sign the lower curve is the slower metal in tension only
        slow, fast = curve(low, 0), curve(high, 0)
        return (
            lambda s, c: np.minimum(slow(s, c), fast(s, c)),
            lambda s, c: np.maximum(slow(s, c), fast(s, c)),
        )
    return curve(low, -shift), curve(low, shift)


def rising(speed, time):
    return 1 - np.exp(-speed * time)


def largest(size, speed, wave, time):
    return size * rising(speed, time) * (1 + 0.3 * np.sin(wave * time))


def smaller(most, less, speed, time):
    return most(time) - less * rising(speed, time)


def held_at(first, modulus, creep, delayed):
    """The creep strain of a bar at a fixed length, at 81 times."""
    run = solve_ivp(
        lambda t, c: [creep(first - modulus * (c[0] + delayed(t)), c[0], t)],
        (0, 2),
        [0.0],
        method="LSODA",
        max_step=0.05,
        rtol=1e-9,
        atol=1e-11,
        t_eval=np.linspace(0, 2, 81),
    )
    assert run.success
    return run.y[0]


def test_held_with_a_stress_of_either_sign():
    """60 bars with a stress of either sign at the start, creep anywhere between two curves that
    move with stress and strain, and a delayed strain that is any function between zero and its
    limit and grows no faster than that. Then 300 delayed strains of one to three parts after a
    past of drawn stresses, under a stress that never rises, falls also in jumps and may change
    its sign. In half of them the bar has also rested, and no part still grows."""
    rng = np.random.default_rng(76)
    times = np.linspace(0, 2, 81)
    for _ in range(60):
        modulus, first = np.exp(rng.uniform(-1, 1)), rng.uniform(-1, 2)
        lower, upper = creep_curves(rng)
        # The largest delayed strain need not grow all the time. What the bar is short of it never
        # falls and is less than all of it.
        size, speed, wave = rng.choice([0, 0.2, 1]), np.exp(rng.uniform(-1, 3)), rng.uniform(0, 9)
        less, late = 0.7 * rng.random(), rng.uniform(0.2, 1) * speed
        most = partial(largest, size, speed, wave)
        delayed = partial(smaller, most, size * less, late)
        assert np.all((delayed(times) >= 0) & (delayed(times) <= most(times)))
        own, beat = rng.random(), rng.uniform(0, 20)

        def within(stress, strain, t, lower=lower, upper=upper, own=own, beat=beat):
            low, high = lower(stress, strain), upper(stress, strain)
            assert low <= high + 1e-12
            return low + np.clip(own + np.sin(beat * t), 0, 1) * (high - low)

        crept = held_at(first, modulus, within, delayed)
        edges = [
            held_at(
                first, modulus, lambda stress, strain, _, curve=curve: curve(stress, strain), most
            )
            for curve in (lower, upper)
        ]
        ceiling = most(times)
        stress = first - modulus * (crept + delayed(times))
        room = 1e-6 * (1 + np.abs(stress).max())
        assert np.all(first - modulus * (edges[1] + ceiling) <= stress + room)
        assert np.all(stress <= first - modulus * edges[0] + room)
    for _ in range(300):
        parts = int(rng.integers(1, 4))
        gain, slow = np.exp(rng.uniform(-2, 1, parts)), np.exp(rng.uniform(-3, 2, parts))
        *past, rest, first = rng.uniform(-1, 1, rng.integers(2, 6))
        now, highest, rested = np.zeros(parts), max(0, *past, rest, first), rng.random() < 0.5
        for stress in (*past, rest):
            span = np.exp(rng.uniform(-3, 2))
            now = gain * stress + (now - gain * stress) * np.exp(-span / slow)
        if rested:  # each part has at least its value for the stress at rest
            now = np.maximum(now, gain * rest)
        begun, stress, time = now.copy(), first, 0.0
        for _ in range(12):
            span = np.exp(rng.uniform(-4, 1))
            for part in np.linspace(0, 1, 5)[1:]:
                then = gain * stress + (now - gain * stress) * np.exp(-part * span / slow)
                passed = np.exp(-(time + part * span) / slow)
                back = np.sum(gain * (1 - passed))
                assert np.sum(then - begun) >= -back * (highest - stress) - 1e-9
                if not rested:
                    continue
                assert np.sum(then - begun) <= back * (first - rest) + 1e-9
                growth = np.sum((gain * stress - then) / slow)
                assert growth <= np.sum(gain * passed / slow) * (first - rest) + 1e-9
            now = gain * stress + (now - gain * stress) * np.exp(-span / slow)
            time += span
            stress -= rng.choice([0, 0.05, 0.5]) * rng.random()


def halved(change, low, high):
    """The zero between two numbers of a function that rises, for many bars at once."""
    for _ in range(55):
        middle = (low + high) / 2
        above = change(middle) > 0
        low, high = np.where(above, low, middle), np.where(above, middle, high)
    return (low + high) / 2


def bars_that_get_strain_back(rng, count, steps=25):
    """Bars that creep in backward Euler steps, for which both limits hold as they do in time. The
    rate is at a drawn place between the least and the most of two metals. The delayed strain is
    below its limit by an amount that never falls. It goes down to -j (highest - stress), or a drawn
    part of the way, or not. Its limit and j mostly rise and sometimes fall. The answers are the
    first stress, the highest one, the modulus, and at each step j, the stress, the delayed strain
    and its limit, the creep strains of the slow and the fast run, and whether the amount could be
    drawn in all steps so far."""
    power, modulus = rng.choice([1, 2, 3.5, 6], count), np.exp(rng.uniform(-1, 1, count))
    factor, harden = np.exp(rng.uniform(-3, 2, (2, count))), rng.uniform(0, 4, (2, count))
    push = rng.choice([0, 0.3], (2, count)) * rng.uniform(-1, 1, (2, count))
    first = rng.uniform(-1, 2, count)
    highest = first + rng.choice([0, 0.1, 1], count) * rng.random(count)

    def metals(stress, strain):
        soft = np.exp(np.clip(harden * strain, -30, 30))
        pull, press = np.clip(stress, 0, 9) ** power, np.clip(-stress, 0, 9) ** power
        return np.sort(factor * (pull / soft - press * soft) + push, axis=0)

    def crept(rate, before):
        """The creep strain after a step in which the rate falls as that strain rises."""
        there = before + rate(before)
        ends = np.minimum(before, there), np.maximum(before, there)
        return halved(lambda strain: strain - before - rate(strain), *ends)

    edge, down = rng.choice([0, 0.5, 1], count), rng.choice([0, 0.5, 1], count)
    strain, short, stress, runs = np.zeros(count), np.zeros(count), first, np.zeros((2, count))
    size, most = rng.choice([0, 0.05, 0.3], count), np.zeros(count)
    gain, back = rng.choice([0, 0.2, 2], count), np.zeros(count)
    possible, found = np.ones(count, bool), []
    for _ in range(steps):
        span = np.exp(rng.uniform(-5, -1, count))
        most = most + size * rng.uniform(-0.01, 0.1, count)
        back = np.maximum(back + gain * rng.uniform(-0.01, 0.1, count), 0)
        place, way = (np.where(at == 0.5, rng.random(count), at) for at in (edge, down))

        def bar(now, span=span, most=most, back=back, place=place, way=way, was=(strain, short)):
            def rate(creep):
                low, high = metals(now, creep)
                return span * (low + place * (high - low))

            room = most + back * (highest - now) - was[1]
            return crept(rate, was[0]), most - was[1] - way * np.maximum(room, 0), room

        def left_over(now, bar=bar):
            creep, delayed, _ = bar(now)
            return now - first + modulus * (creep + delayed)

        there = stress - left_over(stress)
        stress = halved(left_over, np.minimum(stress, there), np.maximum(stress, there))
        strain, delayed, room = bar(stress)
        possible, short = possible & (room >= 0), most - delayed

        def both(creep, span=span, most=most):
            slow, fast = (metals(first - modulus * (c + most), c)[i] for i, c in enumerate(creep))
            return span * np.array([slow, fast])

        runs = crept(both, runs)
        found.append((back, stress, delayed, most, *runs, possible))
    return first, highest, modulus, [np.array(each) for each in zip(*found, strict=True)]


def test_held_with_strain_that_comes_back_in_any_way():
    """400 bars with a stress of either sign that may have had a higher one before."""
    first, highest, modulus, found = bars_that_get_strain_back(np.random.default_rng(79), 400)
    back, stress, delayed, most, slow, fast, possible = found
    assert np.all((delayed <= most + 1e-9)[possible])
    assert np.all((delayed >= -back * (highest - stress) - 1e-9)[possible])
    assert np.mean(possible) > 0.5
    lowest = first - modulus * (fast + most)
    limit = first - modulus * (slow - back * (highest - first)) / (1 + modulus * back)
    assert np.all((stress >= lowest - 1e-8)[possible])
    assert np.all((stress <= limit + 1e-8)[possible])
    # the bars come close to both, and far above what creep alone would leave
    bare = first - modulus * slow
    told = possible & (limit - bare > 0.05)
    assert np.max((stress - bare)[told] / (limit - bare)[told]) > 0.95
    assert np.min((stress - lowest)[possible & (bare - lowest > 0.05)]) < 1e-8


def test_held_counts_the_delayed_strain_that_comes_back():
    """A bar with E = 1 rests at the stress 1 until its delayed strain, one part with J = 1/2 and a
    short time constant, has come to its end. Then it is held at a fixed length and creeps at the
    rate of its stress, which is the slow curve. As the stress falls, some delayed strain comes
    back, a < 0, and the stress stays above e^-t, the limit for a = 0. It stays below the limit with
    j = 1/2, 1 - (1 - e^-t) / (1 + 1/2)."""

    def slope(_, state):
        stress = 1 - state[0] - state[1]
        return [stress, (0.5 * (stress - 1) - state[1]) / 0.01]

    crept, delayed = solve_ivp(slope, (0, 1), [0, 0], method="LSODA", rtol=1e-9, atol=1e-11).y[
        :, -1
    ]
    assert delayed < -0.2
    assert np.exp(-1) + 0.1 < 1 - crept - delayed <= 1 - (1 - np.exp(-1)) / 1.5


def wall_rate(share, power, stronger, bends):
    """The steady creep rates of the two faces, over that of the metal alone, of a wall under the
    mean stress 1. The layer carries `stronger` times the stress of the metal at one creep rate."""
    nodes, weight = np.polynomial.legendre.leggauss(40)
    depth = np.concatenate([(nodes + 1) / 2 * share, share + (nodes + 1) / 2 * (1 - share)])
    weight = np.concatenate([weight / 2 * share, weight / 2 * (1 - share)])
    factor = np.where(depth < share, stronger, 1.0)

    def carried(rates):
        rate = rates[0] + (rates[1] - rates[0]) * depth
        stress = factor * np.sign(rate) * np.abs(rate) ** (1 / power)
        return weight @ stress, weight @ (stress * depth)

    if not bends:
        rate = brentq(lambda rate: carried([rate, rate])[0] - 1, 0, max(1, 1 / stronger) ** power)
        return np.array([rate, rate])
    rates = np.ones(2)
    for _ in range(50):
        off = np.array(carried(rates)) - [1, 0.5]
        if np.abs(off).max() < 1e-14:
            break
        slope = np.array(
            [(np.array(carried(rates + s)) - carried(rates - s)) / 2e-6 for s in 1e-6 * np.eye(2)]
        ).T
        rates = rates - np.linalg.solve(slope, off)
    return rates


def test_layer_by_the_least_stress():
    """(a) 300 straight walls with a layer of 0 to 99 % and exponents from 0.3 to 20, by the balance
    of forces. (b) 60 walls: the least that the largest stress of the metal can be, over all
    stresses in 100 slices with the layer not in compression, by linear programming, and 2000 random
    stresses. (c) 100 walls that bend, with the share of the layer halved: the change of each face
    over the share tends to the printed number."""
    rng = np.random.default_rng(77)
    for _ in range(300):
        share, power = rng.random() * 0.99, np.exp(rng.uniform(-1.2, 3))
        stronger = np.exp(rng.uniform(-2, 2))
        printed = (1 + share * (stronger - 1)) ** -power
        assert wall_rate(share, power, stronger, bends=False)[0] == pytest.approx(printed, rel=1e-6)
    for _ in range(60):
        cut = int(rng.integers(0, 100))
        share, depth = cut / 100, (np.arange(100) + 0.5) / 100
        printed = 1 - (share / (1 - share)) ** 2
        # the unknowns are the 100 stresses and the largest stress of the metal
        limits = np.hstack([np.eye(100)[cut:], -np.ones((100 - cut, 1))])
        balance = np.vstack([np.append(np.full(100, 0.01), 0), np.append(depth * 0.01, 0)])
        bounds = [(0, 1e4)] * cut + [(-1e4, 1e4)] * (100 - cut) + [(None, None)]
        least = linprog(
            np.append(np.zeros(100), 1.0),
            A_ub=limits,
            b_ub=np.zeros(100 - cut),
            A_eq=balance,
            b_eq=[1, 0.5],
            bounds=bounds,
        )
        assert least.success
        assert least.fun >= printed - 1e-7
        assert least.fun <= printed + 0.1 or share > 0.4  # nearly reached: it cannot be better
    for _ in range(2000):
        cut = int(rng.integers(0, 99))
        depth = (np.arange(100) + 0.5) / 100
        stress = rng.normal(size=100) * rng.choice([0.1, 1, 5])
        stress[:cut] = np.abs(stress[:cut]) * rng.choice([0, 1, 10])
        metal = np.vstack([np.ones(100 - cut), depth[cut:]]) * 0.01
        missing = [1 - stress.sum() * 0.01, 0.5 - stress @ depth * 0.01]
        stress[cut:] += np.linalg.lstsq(metal, missing, rcond=None)[0]
        share = cut / 100
        if cut < 99:
            assert stress[cut:].max() >= 1 - (share / (1 - share)) ** 2 - 1e-9
    for _ in range(100):
        power, stronger = np.exp(rng.uniform(-1.2, 2.5)), np.exp(rng.uniform(-2, 2))
        slope = power * (stronger - 1)
        thin = 2e-3 / (1 + abs(slope)) / (1 + stronger)
        gone = [
            (wall_rate(share, power, stronger, bends=True) - 1) / share
            for share in (thin, thin / 2)
        ]
        layer, far = 2 * gone[1] - gone[0]  # the limit for a share that goes to zero
        assert layer == pytest.approx(-4 * slope, rel=2e-3, abs=1e-6)
        assert far == pytest.approx(2 * slope, rel=2e-3, abs=1e-6)
        # half way through the wall it creeps as a straight wall does, more slowly
        assert (layer + far) / 2 == pytest.approx(-slope, rel=2e-3, abs=1e-6)
