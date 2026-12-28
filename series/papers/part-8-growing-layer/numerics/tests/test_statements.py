"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion."""

import math
from dataclasses import dataclass
from itertools import pairwise

import numpy as np
import pytest
from scipy.integrate import solve_ivp
from scipy.linalg import null_space

# ------------------------------------------------ small bodies whose metal changes under load
#
# A body is a few points with a volume and a full stress tensor. A tensor is a vector of six
# numbers, its shears times the root of 2, so that a double contraction is a dot product. The
# movements that the supports allow are the columns of a strain matrix.
#
# A run is made backwards, so that no equation has to be solved: take stresses and back stresses
# that are straight lines within a few time intervals, let the metal flow where the stress moves
# along a yield surface, take any rate of the displacements and of the thermal strain, and read the
# creep rate from the rate form. The strain matrix is any one for which the loads are as printed.
# Between two intervals the load and the thermal strain may jump, and the stress with them, by the
# same step in two runs whose loads differ by a fixed load. The strains that are not elastic and
# the back stress do not jump. A stress or a back stress is an array of intervals x 2 (its start
# and its end) x places x 6.

ONE = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0])
# The instants of an interval at which rates are taken, from 0 to 1, and their weights (Gauss).
AT, SHARE = np.polynomial.legendre.leggauss(40)
AT, SHARE = (1 + AT) / 2, SHARE / 2


def over_decades(rng: np.random.Generator, low: float, high: float, size=None):
    """Numbers spread evenly over the decades from `low` to `high`."""
    return np.exp(rng.uniform(math.log(low), math.log(high), size))


def deviator(tensor: np.ndarray) -> np.ndarray:
    return tensor - tensor[..., :3].mean(axis=-1, keepdims=True) * ONE


def mises(stress: np.ndarray) -> np.ndarray:
    """The equivalent stress of von Mises."""
    return np.sqrt(1.5 * np.sum(deviator(stress) ** 2, axis=-1))


def equivalent(rate: np.ndarray) -> np.ndarray:
    """The equivalent strain rate, (2/3 r : r)^(1/2)."""
    return np.sqrt(2 / 3 * np.sum(rate**2, axis=-1))


def dot(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.sum(a * b, axis=-1)


@dataclass
class Course:
    """A modulus at each place that grows smoothly in each time interval and jumps between them."""

    start: np.ndarray  # intervals x places
    gain: np.ndarray
    power: np.ndarray

    @classmethod
    def drawn(cls, rng: np.random.Generator, intervals: int, places: int, grows: bool) -> "Course":
        shape = (intervals, places)
        gain = rng.uniform(0, 4, shape) * (rng.random(shape) < 0.5) * grows
        jump = np.where(rng.random(shape) < 0.4 * grows, over_decades(rng, 1, 50, shape), 1.0)
        power = rng.integers(1, 4, shape)
        if rng.random() < 0.3:  # the same growth at all places
            gain[:], jump[:], power[:] = gain[:, :1], jump[:, :1], power[:, :1]
        start = over_decades(rng, 0.1, 10, places) * np.cumprod(jump, axis=0)
        start[1:] *= np.cumprod(1 + gain, axis=0)[:-1]
        return cls(start / jump[0], gain, power)

    def __call__(self) -> np.ndarray:
        """The values at the instants `AT` of each interval: intervals x instants x places."""
        rise = AT[None, :, None] ** self.power[:, None, :]
        return self.start[:, None, :] * (1 + self.gain[:, None, :] * rise)

    @property
    def end(self) -> np.ndarray:
        return self.start[-1] * (1 + self.gain[-1])


def elastic(stress: np.ndarray, modulus: np.ndarray, poisson: np.ndarray) -> np.ndarray:
    """The elastic strain S : stress of an isotropic metal."""
    trace = stress[..., :3].sum(axis=-1, keepdims=True)
    nu = poisson[..., None]
    return ((1 + nu) * stress - nu * trace * ONE) / modulus[..., None]


@dataclass
class Body:
    """Some places with their volumes, Poisson's ratios, moduli and time intervals."""

    volumes: np.ndarray
    poisson: np.ndarray
    modulus: Course
    hardening: Course
    hardens: np.ndarray
    lengths: np.ndarray

    @classmethod
    def drawn(cls, rng: np.random.Generator) -> "Body":
        intervals = int(rng.integers(1, 6))
        places = int(rng.integers(2, 6))
        hardens = rng.random(places) < rng.choice([0.0, 0.5, 1.0])
        poisson = np.where(rng.random(places) < 0.1, 0.5, rng.uniform(-0.99, 0.5, places))
        return cls(
            over_decades(rng, 0.01, 10, places),
            poisson,
            Course.drawn(rng, intervals, places, rng.random() < 0.7),
            Course.drawn(rng, intervals, places, rng.random() < 0.7),
            hardens,
            over_decades(rng, 0.1, 10, intervals),
        )

    @property
    def shape(self) -> tuple[int, int]:
        return len(self.lengths), len(self.volumes)

    def energy(self, stress: np.ndarray, modulus: np.ndarray) -> float:
        return 0.5 * float(self.volumes @ dot(stress, elastic(stress, modulus, self.poisson)))

    def stored(self, back: np.ndarray) -> float:
        """The energy X : X / (2 H) of a back stress at the start."""
        start = np.where(self.hardens, dot(back, back) / (2 * self.hardening.start[0]), 0)
        return float(self.volumes @ start)

    def integral(self, values: np.ndarray) -> float:
        """The integral over time and volume of intervals x instants x places."""
        return float(np.einsum("k,q,i,kqi", self.lengths, SHARE, self.volumes, values))

    def movements(self, rng: np.random.Generator, free: np.ndarray, first=None) -> np.ndarray:
        """A strain matrix, places x 6 x movements, on which the stresses `free` do no work. With
        `first` this strain is the first of its columns."""
        places = len(self.volumes)
        weighted = (free * self.volumes[:, None]).reshape(-1, 6 * places)
        size = np.linalg.norm(weighted, axis=1, keepdims=True)
        basis = null_space(weighted / np.where(size > 0, size, 1), rcond=1e-10)
        count = int(rng.integers(1, basis.shape[1] + 1))
        chosen = basis @ rng.normal(size=(basis.shape[1], count))
        if first is not None:
            chosen[:, 0] = first.ravel()
        return chosen.reshape(places, 6, count)

    def speed(self, ends: np.ndarray) -> np.ndarray:
        """The rate of a stress in each interval, for all of its instants."""
        return ((ends[:, 1] - ends[:, 0]) / self.lengths[:, None, None])[:, None]

    def rates(self, strains: np.ndarray, moves: np.ndarray, stress: np.ndarray, others: np.ndarray):
        """The creep rate from the rate form, at the instants of each interval."""
        springs = elastic(self.speed(stress), self.modulus(), self.poisson)
        return np.einsum("ipj,kqj->kqip", strains, moves) - springs - others


def lines(ends: np.ndarray) -> np.ndarray:
    """Straight lines from the start to the end of each interval, at the instants `AT`."""
    u = AT[None, :, None, None]
    return (1 - u) * ends[:, :1] + u * ends[:, 1:]


def joined(nodes: np.ndarray) -> np.ndarray:
    """The starts and ends of intervals between which nothing jumps."""
    return np.stack([nodes[:-1], nodes[1:]], axis=1)


def any_moves(rng: np.random.Generator, intervals: int, count: int) -> np.ndarray:
    """Rates of displacement that change with time: intervals x instants x movements."""
    a, b, c = rng.normal(size=(3, intervals, count)) * over_decades(rng, 0.01, 10)
    u = AT[None, :, None]
    return a[:, None] + b[:, None] * u + c[:, None] * np.sin(7 * u)


def thermal(rng: np.random.Generator, shape: tuple[int, int]) -> np.ndarray:
    """The rate of a strain that comes without stress and may cycle."""
    a, b = rng.normal(size=(2, *shape, 6)) * over_decades(rng, 0.01, 3)
    return a[:, None] * np.cos(5 * AT)[None, :, None, None] + b[:, None]


@dataclass
class Metal:
    """A run of a metal that yields by von Mises."""

    stress: np.ndarray
    back: np.ndarray
    plastic: np.ndarray  # its rate at the instants
    jumps: np.ndarray  # of the stress, between the intervals
    least: np.ndarray  # R_min and R_max of each place
    most: np.ndarray


def flow(body: Body, back: np.ndarray) -> np.ndarray:
    """The plastic rate that moves the back stress, whose rate is H times the plastic rate, with the
    modulus H of the instant."""
    return body.speed(back) / body.hardening()[..., None] * body.hardens[:, None]


def truth(rng: np.random.Generator, body: Body, jumps: bool = False) -> Metal:
    """Any stress. In an interval in which a place flows, the stress less the back stress keeps its
    direction, and its equivalent stress is the yield stress, which may change. At some places the
    back stress of the start is large and goes back while the metal flows."""
    intervals, places = body.shape

    def tensors() -> np.ndarray:
        return rng.normal(size=(places, 6))

    first = deviator(tensors()) * body.hardens[:, None] * rng.uniform(0, 1)
    returns = body.hardens & (rng.random(places) < rng.choice([0.0, 0.5, 1.0]))
    least = np.where(
        returns,
        over_decades(rng, 1e-3, 0.5, places) * mises(first),
        over_decades(rng, 0.1, 3, places),
    )
    parts = rng.dirichlet(np.ones(intervals + 1), places).T[:-1]
    if rng.random() < 0.5:  # gives back its energy at a steady rate
        left = np.sqrt(np.linspace(1, rng.uniform(0, 1), intervals + 1))
        parts = np.repeat(left[:-1] - left[1:], places).reshape(intervals, places)
    leaps = np.zeros((intervals, places, 6))
    if jumps:
        leaps[1:] = deviator(rng.normal(size=(intervals - 1, places, 6)))
        largest = 2 * least * rng.random((intervals, places)) * (rng.random(places) < 0.5)
        leaps *= (largest * ~returns / np.maximum(mises(leaps), 1e-12))[..., None]
        leaps += rng.normal(size=(intervals, places, 1)) * ONE
        leaps[0] = 0

    def elsewhere() -> np.ndarray:
        """A deviator that need not be within the surface R_min, or lies on it."""
        way = deviator(tensors())
        on_it = way * (least / mises(way))[:, None]
        return np.where(rng.random((places, 1)) < 0.4, on_it, way)

    stress, back = np.zeros((2, intervals, 2, places, 6))
    plastic = np.zeros((intervals, len(AT), places, 6))
    beyond = np.where(
        returns[:, None], -first * (least / np.maximum(mises(first), 1e-12))[:, None], elsewhere()
    )
    pressure, wanted, steady = tensors()[:, :1], rng.choice([0.0, 0.3, 0.7]), rng.random() < 0.5
    for k in range(intervals):
        back[k, 0] = back[k - 1, 1] if k else first
        beyond = beyond + deviator(leaps[k])
        pressure = pressure + leaps[k, :, :3].mean(axis=-1, keepdims=True)
        stress[k, 0] = back[k, 0] + beyond + pressure * ONE
        size = mises(beyond)
        flows = (returns | (rng.random(places) < wanted)) & (size >= least * (1 - 1e-12))
        step = rng.exponential(size=places)
        step = np.where(returns, parts[k] * mises(first) / least, step) * flows * body.hardens
        back[k, 1] = back[k, 0] + step[:, None] * beyond
        speed = rng.exponential(size=places) * flows * ~body.hardens / np.maximum(size, 1e-12)
        plastic[k] = 1.5 * (speed * AT[:, None] ** 2)[..., None] * beyond
        theta = np.where(steady | returns, 1, rng.uniform(0.3, 2, places))
        theta = np.maximum(theta, least / np.maximum(size, 1e-12))
        beyond = np.where(flows[:, None], theta[:, None] * beyond, elsewhere())
        pressure = tensors()[:, :1]
        stress[k, 1] = back[k, 1] + beyond + pressure * ONE
    most = np.maximum(mises(stress - back).max(axis=(0, 1)), least)
    return Metal(stress, back, plastic + flow(body, back), leaps, least, most)


def trial(rng: np.random.Generator, body: Body, true: Metal) -> Metal:
    """Any stress that stays within R_min, less its back stress, with any plastic flow that keeps
    its volume. Some trials come close to the truth, where the bounds are sharp."""
    intervals, places = body.shape
    # Its stress jumps with that of the truth, so half of a jump is kept free on either side.
    half = np.concatenate([deviator(true.jumps), np.zeros((1, places, 6))]) / 2
    room = np.maximum(true.least - mises(half), 0)[..., None]
    back = deviator(rng.normal(size=(intervals + 1, places, 6))) * body.hardens[:, None]
    back *= rng.choice([0.0, 0.3, 1.0])
    if rng.random() < 0.3:
        back[:] = back[0]
    middle = deviator(rng.normal(size=back.shape))
    middle *= room / mises(middle)[..., None] * rng.random((intervals + 1, places, 1))
    if rng.random() < 0.6:
        close = deviator(true.stress - true.back)
        close = np.concatenate([close[:, 0], close[-1:, 1]])
        close[1:-1] -= half[1:-1]
        size = np.maximum(mises(close), 1e-12)[..., None]
        middle = close * np.minimum(rng.choice([1, np.inf]), room / size)
    pressure = rng.normal(size=(intervals + 1, places, 1))
    if rng.random() < 0.5:
        back[-1] = true.back[-1, 1]
        pressure[-1] = true.stress[-1, 1, :, :3].mean(axis=-1, keepdims=True)
    stress = np.stack([(middle + half)[:-1], (middle - half)[1:]], axis=1) + joined(back)
    leap = true.jumps[1:, :, :3].mean(axis=-1, keepdims=True)
    stress += joined(pressure) * ONE
    stress[1:, 0] += leap * ONE
    ideal = deviator(rng.normal(size=(intervals, 1, places, 6))) * rng.choice([0.0, 0.3, 3.0])
    if rng.random() < 0.3:  # along the stress of the truth, where z is sharp
        along = rng.exponential(3, size=(intervals, 1, places, 1))
        ideal = along * deviator(lines(true.stress))
    ideal = ideal * (1 + np.sin(9 * AT))[None, :, None, None] * ~body.hardens[:, None]
    back = joined(back)
    return Metal(stress, back, flow(body, back) + ideal, true.jumps, true.least, true.most)


def cost(true: Metal, guess: Metal) -> np.ndarray:
    """The cost z of the plastic flow of the trial."""
    within = lines(guess.stress) - lines(guess.back)
    return true.most * equivalent(guess.plastic) - dot(within, guess.plastic)


def follow(true: Metal, guess: Metal) -> None:
    """Lets both limits of the yield stress follow the least yield stress that the metal may have at
    each instant: its own state and that of the trial lie within it."""
    true.most = np.maximum(*(mises(lines(run.stress - run.back)) for run in (true, guess)))


@dataclass
class Region:
    """The weight of each place in the mean, and its ductility at the instants."""

    weights: np.ndarray
    least: np.ndarray
    ductility: np.ndarray

    @classmethod
    def drawn(cls, rng: np.random.Generator, body: Body) -> "Region":
        intervals, places = body.shape
        weights = rng.random(places) * (rng.random(places) < 0.6)
        weights[rng.integers(places)] += 0.1
        least = over_decades(rng, 0.01, 1, places)
        above = rng.exponential(size=(intervals, 1, places)) * rng.choice([0, 1])
        ductility = least * (1 + above * AT[None, :, None])
        return cls(weights / (body.volumes @ weights), least, ductility)


def gap(rng, more: int, true: Metal, guess, rate, creep, price, limit) -> np.ndarray:
    """The largest value over a band: the state of the metal itself and some `more`."""
    stress = lines(true.stress)
    states = [(stress, creep)]
    for _ in range(more):
        others = rng.normal(size=stress.shape) * np.abs(stress).mean() * rng.choice([0.3, 1, 3])
        states.append((others, rng.normal(size=creep.shape) * np.abs(creep).mean()))
    best = np.full(creep.shape[:-1], -np.inf)
    for s, y in states:
        value = dot(guess - s, y - rate) + price * equivalent(y)
        allowed = mises(s) <= limit * (1 + 1e-12)
        best = np.where(allowed, np.maximum(best, value), best)
    return best


def holds(small: float, large: float, size: float) -> None:
    """`small <= large`, but for rounding, which is small against `size`."""
    assert small <= large + 1e-9 * size


def test_loop() -> None:
    """Draws the sign and size of the strain and two positive moduli, and follows the stress of the
    total form through loading, growth in small steps, and unloading."""
    rng = np.random.default_rng(8101)
    for _ in range(300):
        modulus = over_decades(rng, 1e-3, 1e3)
        grown = modulus * (1 + over_decades(rng, 1e-4, 1e3))
        strain = over_decades(rng, 1e-4, 1e2) * rng.choice([-1, 1])
        path = np.concatenate(
            [np.linspace(0, strain, 30), np.full(30, strain), np.linspace(strain, 0, 30)]
        )
        course = np.concatenate(
            [np.full(30, modulus), np.linspace(modulus, grown, 30), np.full(30, grown)]
        )
        stress = course * path
        work = float(np.sum(0.5 * (stress[1:] + stress[:-1]) * np.diff(path)))
        assert work == pytest.approx(-0.5 * (grown - modulus) * strain**2, rel=1e-6)
        assert work < 0
        assert stress[0] == stress[-1] == 0


def test_growth() -> None:
    """Draws bodies, courses of the moduli with slopes and jumps, two runs with any stresses,
    movements and thermal strains whose loads jump and differ by k P, and k of any sign or zero."""
    rng = np.random.default_rng(8102)
    for case in range(300):
        body = Body.drawn(rng)
        intervals, places = body.shape
        number = 0.0 if case % 5 == 0 else over_decades(rng, 0.01, 10) * rng.choice([-1, 1])
        first = rng.normal(size=(intervals, 2, places, 6))
        nodes = rng.normal(size=(intervals + 1, places, 6))
        if case % 3 == 0:
            nodes[-1] = nodes[0]
        x = joined(nodes)
        second = first + x
        strains = body.movements(rng, x - x[0, 0] if number else x)
        # k P(v) is the work of the difference of the stresses at any instant.
        load = np.einsum("i,ip,ipj->j", body.volumes, x[0, 0], strains) if number else 0.0
        warm = thermal(rng, body.shape)
        moves = [any_moves(rng, intervals, strains.shape[2]) for _ in range(2)]
        rates = [
            body.rates(strains, move, stress, warm)
            for move, stress in zip(moves, (first, second), strict=True)
        ]
        gone = np.einsum("k,q,kqj->j", body.lengths, SHARE, moves[1] - moves[0])
        spent = body.integral(dot(lines(x), rates[1] - rates[0]))
        ends = body.energy(x[-1, 1], body.modulus.end), body.energy(x[0, 0], body.modulus.start[0])
        work = float(np.sum(load * gone))
        size = sum(ends) + abs(spent) + abs(work)
        holds(ends[0] - ends[1] - work, -spent, size)

        poisson = np.append(rng.uniform(-1, 0.5, 9), 0.5)
        stress, soft = rng.normal(size=(10, 6)), over_decades(rng, 0.01, 100, 10)
        stiff = soft * over_decades(rng, 1, 100, 10)
        before = dot(stress, elastic(stress, soft, poisson))
        assert (dot(stress, elastic(stress, stiff, poisson)) <= before * (1 + 1e-12)).all()


def energies(rng: np.random.Generator) -> list[float]:
    """Solves two runs of one body in time, and gives the energy of their difference."""
    body = Body.drawn(rng)
    poisson = body.poisson = np.minimum(body.poisson, 0.45)
    intervals, places = body.shape
    flat = rng.normal(size=(6 * places, rng.integers(1, 6 * places - 2)))
    pull = flat.T * np.repeat(body.volumes, 6)
    own = null_space(pull)
    state = rng.normal(size=6 * places)
    both = np.concatenate([state, state + own @ rng.normal(size=own.shape[1])])
    # The law is a power of a quadratic form of the stress, or of what of it lies beyond a limit, as
    # for metal that also flows, plus a rate that does no work.
    root = rng.normal(size=(places, 6, 6))
    form = root.transpose(0, 2, 1) @ root / 6
    if rng.random() < 0.5:
        form[:] = 1.5 * (np.eye(6) - np.outer(ONE, ONE) / 3)  # von Mises
    turn = (root - root.transpose(0, 2, 1)) * rng.choice([0.0, 0.1])
    power, speed = rng.uniform(1, 9, places), over_decades(rng, 0.01, 1, places)
    limit = rng.uniform(0, 1, places) * rng.choice([0.0, 1.0])
    load, warm = rng.normal(size=(2, 6 * places)) * 0.3
    bulk = (poisson / (1 - 2 * poisson))[:, None, None] * np.outer(ONE, ONE)
    blocks = (np.eye(6) + bulk) / (1 + poisson)[:, None, None]
    stiffness = np.zeros((6 * places, 6 * places))

    def creep(stress: np.ndarray, time: float) -> np.ndarray:
        stress = stress.reshape(places, 6)
        along = np.einsum("iab,ib->ia", form, stress)
        size = np.sqrt(dot(stress, along))
        level = np.maximum(size - limit, 0) ** power / np.maximum(size, 1e-12)
        law = (speed * (1.5 + math.sin(3 * time)) * level)[:, None] * along
        return (law + np.einsum("iab,ib->ia", turn, stress)).ravel()

    def moduli(time: float, k: int, begun: float) -> np.ndarray:
        rise = ((time - begun) / body.lengths[k]) ** body.modulus.power[k]
        return body.modulus.start[k] * (1 + body.modulus.gain[k] * rise)

    def change(time: float, both: np.ndarray, k: int, begun: float) -> np.ndarray:
        """S : s = B u - c - m, and the stress balances the load."""
        for i, modulus in enumerate(moduli(time, k, begun)):
            stiffness[6 * i : 6 * i + 6, 6 * i : 6 * i + 6] = modulus * blocks[i]
        lost = [creep(stress, time) + warm * math.sin(4 * time) for stress in np.split(both, 2)]
        lost = np.array(lost).T
        force = (pull @ load * math.cos(2 * time))[:, None]
        moved = np.linalg.solve(pull @ stiffness @ flat, force + pull @ stiffness @ lost)
        return (stiffness @ (flat @ moved - lost)).T.ravel()

    result, begun = [], 0.0
    for k in range(intervals):
        seen = np.linspace(begun, begun + body.lengths[k], 12)
        span = (seen[0], seen[-1])
        run = solve_ivp(change, span, both, "LSODA", seen, args=(k, begun), rtol=1e-8, atol=1e-9)
        assert run.success
        for time, stresses in zip(run.t, run.y.T, strict=True):
            first, second = stresses.reshape(2, places, 6)
            result.append(body.energy(second - first, moduli(time, k, begun)))
        # The load and m jump. Any step of the stress goes with some jump of them.
        step = rng.normal(size=6 * places) * rng.choice([0.0, 0.5])
        both, begun = run.y[:, -1] + np.tile(step, 2), span[1]
    return result


def test_forget() -> None:
    """Draws bodies, courses of the moduli, loads and thermal strains that cycle and jump, two
    states with the same load, and laws of any power up to 9, some with a limit below which nothing
    flows, whose rate need not be along the stress and changes with time. The runs are solved in
    time."""
    rng = np.random.default_rng(8103)
    for _ in range(16):
        seen = energies(rng)
        for before, after in pairwise(seen):
            holds(after, before, seen[0])


def test_damage() -> None:
    """Draws bodies that harden, do not harden or mix both, courses of all moduli with slopes and
    jumps, a yield stress, creep rate and ductility that change with their limits, loads and thermal
    strains that also jump, any trial within R_min, k and a band with up to four states."""
    rng = np.random.default_rng(8104)
    for _ in range(2000):
        body = Body.drawn(rng)
        true = truth(rng, body, jumps=True)
        guess = trial(rng, body, true)
        strains = body.movements(rng, guess.stress - true.stress)
        warm = thermal(rng, body.shape)
        creep, rate = (
            body.rates(
                strains,
                any_moves(rng, body.shape[0], strains.shape[2]),
                run.stress,
                warm + run.plastic,
            )
            for run in (true, guess)
        )
        region, k = Region.drawn(rng, body), over_decades(rng, 1e-3, 10)
        least = region.least
        if rng.random() < 0.5:  # the limits change with time too
            follow(true, guess)
            least = region.ductility
        price = k * region.weights / least
        limit = np.inf if body.hardens.any() else true.most
        largest = gap(rng, rng.integers(4), true, lines(guess.stress), rate, creep, price, limit)
        damage = body.integral(region.weights * equivalent(creep) / region.ductility)
        parts = [
            body.integral(largest),
            body.integral(cost(true, guess)),
            body.energy(guess.stress[0, 0] - true.stress[0, 0], body.modulus.start[0]),
            body.stored(guess.back[0, 0] - true.back[0, 0]),
        ]
        holds(k * damage, sum(parts), k * damage + sum(np.abs(parts)))


def test_displacement() -> None:
    """Draws bodies, metals and trials as for the damage. The trial starts with the back stress of
    the truth and an elastic difference, which makes P and k."""
    rng = np.random.default_rng(8105)
    done = 0
    while done < 1500:
        body = Body.drawn(rng)
        true = truth(rng, body, jumps=True)
        guess = trial(rng, body, true)
        shift = true.back[0, 0] - guess.back[0, 0]
        guess.stress += shift
        guess.back += shift
        start = guess.stress[0, 0] - true.stress[0, 0]
        if rng.random() < 0.5:
            last = true.stress[-1, 1] + start
            if (mises(last - guess.back[-1, 1]) <= guess.least).all():
                guess.stress[-1, 1] = last
        spring = elastic(start, body.modulus.start[0], body.poisson)
        # Pressure at one place makes the later differences balance the load of the first.
        trace = body.volumes * spring[:, :3].sum(axis=-1)
        place = int(np.argmax(np.abs(trace)))
        x = guess.stress - true.stress
        if abs(trace[place]) < 1e-3 * body.volumes @ np.abs(spring).sum(axis=-1):
            continue
        off = np.einsum("i,keip,ip->ke", body.volumes, x - start, spring)
        guess.stress[:, :, place] -= (off / trace[place])[..., None] * ONE
        x = guess.stress - true.stress
        strains = body.movements(rng, x - start, first=spring)
        count = strains.shape[2]
        k = over_decades(rng, 1e-2, 1e2)
        load = np.einsum("i,ip,ipj->j", body.volumes, start, strains) / k
        # The elastic answers: S : y = B u, and y balances P.
        answers = []
        for modulus in (body.modulus.start[0], body.modulus.end):
            units = np.broadcast_to(np.eye(6)[:, None], (6, len(modulus), 6))
            blocks = elastic(units, modulus, body.poisson)
            size = 6 * len(modulus)
            system = np.zeros((size + count, size + count))
            for i in range(len(modulus)):
                system[6 * i : 6 * i + 6, 6 * i : 6 * i + 6] = body.volumes[i] * blocks[:, i]
            pull = (strains * body.volumes[:, None, None]).reshape(size, count)
            system[:size, size:], system[size:, :size] = -pull, pull.T
            solved = np.linalg.lstsq(system, np.append(np.zeros(size), load), rcond=1e-13)[0]
            assert np.allclose(
                system @ solved, np.append(np.zeros(size), load), atol=1e-7 * np.abs(load).max()
            )
            answers.append(solved[size:])
        warm = thermal(rng, body.shape)
        moves = [any_moves(rng, body.shape[0], count) for _ in range(2)]
        creep, rate = (
            body.rates(strains, move, run.stress, warm + run.plastic)
            for move, run in zip(moves, (true, guess), strict=True)
        )
        begun = np.zeros(count)
        begun[0] = 1.0  # B v = S : x at the start
        ahead = begun + np.einsum("k,q,kqj->j", body.lengths, SHARE, moves[1] - moves[0])
        if rng.random() < 0.5:  # the limits of the yield stress change with time too
            follow(true, guess)
        limit = np.inf if body.hardens.any() else true.most
        largest = gap(rng, rng.integers(4), true, lines(guess.stress), rate, creep, 0.0, limit)
        spent = [body.integral(largest) / k, body.integral(cost(true, guess)) / k]
        mean = k * float(load @ (answers[0] + answers[1])) / 2
        size = abs(float(load @ ahead)) + mean + sum(np.abs(spent))
        holds(-float(load @ ahead), -mean + sum(spent), size)
        done += 1


def test_locked_in() -> None:
    """Draws bodies without load, whose stress balances itself, that creep at any rate, yield and
    harden while all moduli grow."""
    rng = np.random.default_rng(8106)
    for case in range(500):
        body = Body.drawn(rng)
        true = truth(rng, body)
        if case % 2 and (true.plastic[-1] == 0).all():
            true.stress[-1, 1] = 0
        strains = body.movements(rng, true.stress)
        moves = any_moves(rng, body.shape[0], strains.shape[2])
        creep = body.rates(strains, moves, true.stress, true.plastic)
        work = body.integral(dot(lines(true.stress), creep))
        stored = [
            body.energy(true.stress[0, 0], body.modulus.start[0]),
            body.stored(true.back[0, 0]),
        ]
        holds(work, sum(stored), abs(work) + sum(stored))


def test_every_course() -> None:
    """Draws bodies under a steady load, metals as for the damage, any steady stress within the
    yield stress of every instant with any steady movement, and k. Then bars of unit volume with any
    P > 0, A, n >= 1, ductility and time, for the exact bound."""
    rng = np.random.default_rng(8107)
    for case in range(2000):
        body = Body.drawn(rng)
        true = truth(rng, body)
        # Where the metal flows its yield stress is known, and elsewhere it is as large as needed.
        flows = (equivalent(true.plastic) > 0).any(axis=1)
        reach = mises(true.stress - true.back).min(axis=1)
        reach = np.where(flows, reach, np.inf).min(axis=0)
        size = np.minimum(reach, over_decades(rng, 0.1, 100, body.shape[1]) * true.most)
        steady = deviator(rng.normal(size=(body.shape[1], 6)))
        steady *= (size / mises(steady) * rng.choice([rng.random(), 1.0]))[:, None]
        steady += rng.normal(size=(body.shape[1], 1)) * ONE
        if rng.random() < 0.6:
            part = deviator(true.stress[-1, 1])
            far = reach / np.maximum(mises(part), 1e-12)
            steady = part * np.minimum(rng.choice([1.0, 3.0]), far)[:, None]
            steady += true.stress[-1, 1] - part
        true.most = np.maximum(true.most, mises(steady))
        strains = body.movements(rng, steady - true.stress)
        count = strains.shape[2]
        still = case % 3 == 0
        more = 0 if still else rng.integers(4)
        moves = any_moves(rng, body.shape[0], count) * (not still)
        creep = body.rates(strains, moves, true.stress, true.plastic)
        rate = strains @ (rng.normal(size=count) * rng.choice([0.1, 1.0]) * (not still))
        region, k = Region.drawn(rng, body), over_decades(rng, 1e-5, 10)
        price = k * region.weights / region.least
        limit = np.inf if body.hardens.any() else true.most
        largest = gap(rng, more, true, steady, rate, creep, price, limit).max(axis=(0, 1))
        damage = body.integral(region.weights * equivalent(creep) / region.ductility)
        parts = [
            body.lengths.sum() * float(body.volumes @ largest),
            body.energy(steady - true.stress[0, 0], body.modulus.start[0]),
            body.stored(true.back[0, 0]),
        ]
        holds(k * damage, sum(parts), k * damage + sum(np.abs(parts)))
    for _ in range(200):
        pull, speed, time = over_decades(rng, 0.01, 100, 3)
        power = rng.choice([1.0, rng.uniform(1, 15)])
        ductility = over_decades(rng, 1e-3, 1)
        k = pull * ductility / power
        stress = pull * np.concatenate([np.linspace(-4, 4, 8001), over_decades(rng, 4, 1e6, 99)])
        fastest = speed * np.abs(stress) ** power * np.sign(stress)
        largest = max(
            float(np.max((pull - stress) * y + k * np.abs(y) / ductility))
            for y in (0 * fastest, fastest / 2, fastest)
        )
        exact = time * speed * pull**power / ductility
        assert time * largest / k == pytest.approx(exact, rel=1e-9)


# ------------------------------------------------ a strip of a layer and a metal, and its fibres
#
# The strip is solved forwards in time, from laws that are drawn. A law may jump with stress as the
# text allows it, so it is made continuous over a short stretch on the side that has no condition.


def any_wave(rng: np.random.Generator, size: float):
    """Any smooth function of the time and the stress, of both signs."""
    parts = [
        (rng.normal() * size, rng.uniform(0, 12), rng.uniform(0, 12), rng.uniform(0, 7))
        for _ in range(3)
    ]
    return lambda t, x: sum(a * math.sin(w * t + q * x + b) for a, w, q, b in parts)


def any_rising(rng: np.random.Generator, near: float):
    """A law of the stress that does not fall with it: a power, a hyperbolic sine, or one with flat
    parts, whose size is about 1 at the stress `near`."""
    size, power = over_decades(rng, 0.2, 3), rng.uniform(1, 9)
    kind = rng.integers(4)
    near = abs(near) + 1e-9
    if kind == 0:
        return lambda x: size * math.copysign(abs(x / near) ** power, x)
    if kind == 1:
        return lambda x: size * math.sinh(max(-9.0, min(9.0, 2 * x / near)))
    if kind == 2:
        edge = rng.uniform(0, 1.5)
        return lambda x: size * math.copysign(max(abs(x / near) - edge, 0) ** 2, x)
    return lambda x: size * math.tanh(power * x / near)


def any_course(rng: np.random.Generator, intervals: int, grows: bool = True):
    """A modulus that changes smoothly in each interval and jumps between them. With `grows` it
    never falls. A function of the interval and of the part of it that is over."""
    if rng.random() < 0.2:
        level = over_decades(rng, 0.2, 5)
        return lambda _k, _u: level
    logs = rng.normal(size=2 * intervals) * rng.choice([0.2, 1.0])
    logs[rng.random(2 * intervals) < 0.3] = 0
    if grows:
        logs = np.cumsum(np.abs(logs)) - 1.5
    ends = np.exp(logs)
    power = rng.uniform(1, 4, intervals)
    return lambda k, u: ends[2 * k] + (ends[2 * k + 1] - ends[2 * k]) * u ** power[k]


@dataclass
class Strip:
    """A layer with the share `share` beside a metal under the mean stress `pull`."""

    share: float
    pull: float
    lengths: np.ndarray

    @classmethod
    def drawn(cls, rng: np.random.Generator) -> "Strip":
        share = float(rng.choice([over_decades(rng, 1e-3, 0.5), rng.uniform(0.05, 0.95)]))
        intervals = int(rng.integers(1, 4))
        return cls(share, rng.uniform(0.5, 2), over_decades(rng, 0.03, 4, intervals))

    def beside(self, layer: float) -> float:
        """The stress of the metal beside a layer with the stress `layer`."""
        return (self.pull - self.share * layer) / (1 - self.share)

    def solve(self, first, rates, layer, metal, more=0):
        """Solves the two equations of the section. `rates(t, stress of the layer)` gives the rate
        of the layer, that of the metal and `more` other rates. Columns: time, stress of the
        layer, its inelastic strain, the strain of the section, the others, the two moduli."""
        state, rows, begun = np.zeros(3 + more), [], 0.0
        state[0] = first
        for k, length in enumerate(self.lengths):

            def change(t, y, k=k, begun=begun, length=length):
                u = min(max((t - begun) / length, 0.0), 1.0)
                stiff, soft = layer(k, u), metal(k, u)
                own, other, *rest = rates(t, y[0])
                # -share * x / (1 - share) / soft + other = x / stiff + own
                x = (other - own) / (1 / stiff + self.share / (1 - self.share) / soft)
                return [x, own, x / stiff + own, *rest]

            seen = np.linspace(begun, begun + length, 25)
            run = solve_ivp(
                change,
                (begun, seen[-1]),
                state,
                "LSODA",
                seen,
                rtol=1e-9,
                atol=1e-11,
                max_step=length / 20,
            )
            assert run.success
            moduli = [(layer(k, u), metal(k, u)) for u in np.linspace(0, 1, 25)]
            rows.append(np.column_stack([run.t, run.y.T, moduli]))
            state, begun = run.y[:, -1], seen[-1]
        return np.concatenate(rows)


def between(x: float, low: float, high: float) -> float:
    """Goes from 0 at `low` to 1 at `high`."""
    return min(max((x - low) / (high - low), 0.0), 1.0)


def forming(rng: np.random.Generator, strip: Strip, metal_law, top: float, least=None):
    """A rate of the layer with the two printed conditions and no others: below the stress P at most
    f_B(P), above `top` at least the rate of the metal beside a layer at `top`, and anything
    between. With `least` it is also never below that function of the time and the stress."""
    wild, pull = any_wave(rng, rng.choice([0.0, 0.3, 3.0])), strip.pull
    level, high, low = rng.uniform(-1, 2), metal_law(pull), metal_law(strip.beside(top))
    width = 1e-2 * (top - pull)

    def rate(t: float, x: float) -> float:
        value = level + wild(t, x)
        if least is not None:
            value = max(value, least(t, x))
        if x <= pull:
            return min(value, high)
        if x >= top:
            return max(value, low)
        up, down = between(x, pull, pull + width), between(x, top - width, top)
        value = up * value + (1 - up) * min(value, high)
        return (1 - down) * value + down * max(value, low)

    return rate


def test_course() -> None:
    """Draws bodies of some places, courses of two compliances of any symmetric form that fall
    smoothly and in steps, stresses without jumps, and movements and thermal strains that jump.
    The creep strain of the second body is read from the formula with the formation strain."""
    rng = np.random.default_rng(8108)
    u = np.linspace(0, 1, 401)[:, None, None, None]

    def falling(intervals: int, places: int) -> tuple[np.ndarray, np.ndarray]:
        """The compliances at the start and at the end of each interval."""
        root = rng.normal(size=(2 * intervals, places, 6, 6)) * rng.choice([0.1, 0.5])
        root[rng.random(2 * intervals) < 0.3] = 0
        parts = root @ root.swapaxes(-1, -2)
        after = np.cumsum(parts[::-1], axis=0)[::-1] + 0.1 * np.eye(6)
        return after[::2], after[1::2]

    for _ in range(200):
        intervals, places = int(rng.integers(1, 5)), int(rng.integers(1, 5))
        lengths = over_decades(rng, 0.1, 10, intervals)
        trial_ends, body_ends = falling(intervals, places), falling(intervals, places)
        nodes = rng.normal(size=(intervals + 1, places, 6))
        strains = rng.normal(size=(places, 6, rng.integers(1, 4)))
        creep = np.zeros((places, 6))  # of the second body, from its new rate
        gone = np.zeros((places, 6))  # its strain without m
        formation = np.zeros((places, 6))
        rest = -np.einsum("pab,pb->pa", body_ends[0][0], nodes[0])
        for k in range(intervals):
            speed = (nodes[k + 1] - nodes[k]) / lengths[k]
            moving, warming = rng.normal(size=strains.shape[2]), rng.normal(size=(places, 6))
            straining = strains @ moving
            soft = [a[k] + (b[k] - a[k]) * u for a, b in (trial_ends, body_ends)]
            given = [np.einsum("tpab,pb->tpa", s, speed) for s in soft]
            rate = straining - given[0] - warming
            new = rate + given[0] - given[1]
            # The rate form of the second body.
            assert np.allclose(given[1] + new + warming, straining, atol=1e-10)
            if k:
                formation -= np.einsum(
                    "pab,pb->pa", body_ends[0][k] - body_ends[1][k - 1], nodes[k]
                )
            slope = (body_ends[1][k] - body_ends[0][k]) / lengths[k]
            mean = (nodes[k] + nodes[k + 1]) / 2
            formation -= np.einsum("pab,pb->pa", slope, mean) * lengths[k]
            creep += np.trapezoid(new, dx=lengths[k] / 400, axis=0)
            # A jump of m carries the strain with it, as the stress does not jump.
            gone += (straining - warming) * lengths[k]
            elastic_now = np.einsum("pab,pb->pa", body_ends[1][k], nodes[k + 1])
            assert np.allclose(elastic_now + rest + creep + formation, gone, atol=1e-8)


def pulled(rng: np.random.Generator, grows: bool):
    """A strip under a load of any sign whose layer forms under it: any s >= P, any courses of the
    moduli and any rate of the layer within the two conditions. Gives s, the law of the metal and
    the run."""
    strip = Strip.drawn(rng)
    strip.pull *= rng.choice([1, 1, -1])
    law, top = any_rising(rng, strip.pull), strip.pull + over_decades(rng, 1e-3, 3)
    rate = forming(rng, strip, law, top)
    moduli = [any_course(rng, len(strip.lengths), grows) for _ in range(2)]
    run = strip.solve(strip.pull, lambda t, x: (rate(t, x), law(strip.beside(x))), *moduli)
    return strip.pull, top, law, run


def test_stress() -> None:
    """Draws the share, the load of any sign, laws of the metal that do not fall, any s >= P, any
    courses of both moduli, also falling ones, and any rate of the layer of both signs within the
    two conditions."""
    rng = np.random.default_rng(8109)
    for _ in range(150):
        pull, top, _, run = pulled(rng, grows=False)
        room = 1e-5 * (1 + top - pull)
        assert run[:, 1].min() >= pull - room
        assert run[:, 1].max() <= top + room


def test_lag() -> None:
    """Draws the cases of `test_stress` with moduli that never fall."""
    rng = np.random.default_rng(8110)
    for _ in range(150):
        pull, top, law, run = pulled(rng, grows=True)
        time, stress, inelastic, strain, stiff, _ = run.T
        room = 1e-5 * (1 + np.abs(run[:, 1:4]).max())
        ahead = strain - inelastic
        assert ((stress - pull) / stiff <= ahead + room).all()
        assert (ahead <= (top - pull) / stiff[0] - (top - stress) / stiff + room).all()
        assert (ahead <= (top - pull) / stiff[0] + room).all()
        assert (inelastic <= strain + room).all()
        assert (strain <= time * law(pull) + room).all()


def damaged(rng: np.random.Generator) -> None:
    """The damage of a layer that forms under load."""
    strip = Strip.drawn(rng)
    law, top = any_rising(rng, strip.pull), strip.pull + over_decades(rng, 1e-3, 3)
    inner = forming(rng, strip, law, top, least=lambda _t, _x: 0.0)
    part, wave = any_wave(rng, 2.0), any_wave(rng, rng.choice([0.0, 2.0]))
    all_creep, least = rng.random() < 0.4, over_decades(rng, 1e-2, 1)

    def rates(t, x):
        own = inner(t, x)
        creep = own if all_creep else own * math.sin(part(t, x)) ** 2
        return own, law(strip.beside(x)), creep / (least * (1 + abs(wave(t, 0))))

    moduli = [any_course(rng, len(strip.lengths)) for _ in range(2)]
    run = strip.solve(strip.pull, rates, *moduli, more=1)
    time, strain, damage = run[:, 0], run[:, 3], run[:, 4]
    room = 1e-5 * (1 + np.abs(run[:, 1:5]).max())
    assert (damage <= strain / least + room).all()
    assert (strain <= time * law(strip.pull) + room).all()


def below_one_law(rng: np.random.Generator) -> None:
    """Case (a)."""
    strip, law = Strip.drawn(rng), any_rising(rng, 1.0)
    waves = [any_wave(rng, rng.choice([0.0, 0.3, 2.0])) for _ in range(2)]

    def rates(t, x):
        other = strip.beside(x)
        return law(x) - abs(waves[0](t, x)), law(other) - abs(waves[1](t, other))

    moduli = [any_course(rng, len(strip.lengths)) for _ in range(2)]
    run = strip.solve(strip.pull, rates, *moduli)
    room = 1e-5 * (1 + np.abs(run[:, 1:4]).max())
    assert (run[:, 2] <= run[:, 0] * law(strip.pull) + room).all()


def there_before(rng: np.random.Generator) -> None:
    """Case (b)."""
    strip = Strip.drawn(rng)
    law, top = any_rising(rng, strip.pull), strip.pull + over_decades(rng, 1e-3, 3)
    slower, wild = any_wave(rng, rng.choice([0.0, 0.3, 2.0])), any_wave(rng, 10.0)
    first = strip.pull + (top - strip.pull) * rng.choice([0, rng.random(), 1])

    def rates(t, x):
        other = law(strip.beside(x))
        return other - abs(slower(t, x)) + between(x, top, top + 1e-2) * wild(t, x), other

    stiff, soft = over_decades(rng, 0.2, 5, 2)
    run = strip.solve(first, rates, lambda *_: stiff, lambda *_: soft)
    time, stress, inelastic, strain = run[:, :4].T
    room = 1e-5 * (1 + np.abs(run[:, 1:4]).max())
    assert (stress >= first - room).all()
    assert (inelastic <= strain + room).all()
    assert (strain <= time * law(strip.pull) + room).all()


def test_usual() -> None:
    """Draws cases as `test_lag` does, with a creep rate that is not negative and any part of the
    inelastic rate, and any ductility from `delta` up. (a) Two rates below one law, each any
    distance below it and of any sign, while both moduli grow. (b) A start between P and s,
    steady moduli in any ratio, and a layer no faster than the metal beside it up to s and with any
    rate above it."""
    rng = np.random.default_rng(8111)
    for _ in range(80):
        damaged(rng)
        below_one_law(rng)
        there_before(rng)


def test_usual_needs_one_stress_in_the_layer() -> None:
    """A layer of two fibres, the face and one below it, on a metal, with every other condition of
    the lag and of the usual assessment. The fibre below creeps later than the face, and then the
    modulus of the face grows. The face falls below P, leads the section, and creeps more than the
    plain metal."""
    shares = np.array([0.1, 0.3, 0.6])  # the face, the fibre below it and the metal

    def law(x):
        """It does not fall with stress and is flat below P = 1, down to half of it."""
        return np.where(x <= 1, np.minimum(2 * x, 1), 1 + 20 * (x - 1))

    state, least = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0]), 1.0
    phases = [
        (0.6, np.array([1.0, 1.0, 1.0]), np.array([1.0, 0.0, 1.0])),
        (0.4, np.array([1.3, 1.0, 1.0]), np.array([1.0, 1.0, 1.0])),
    ]
    for length, moduli, part in phases:

        def change(_t, y, moduli=moduli, part=part):
            rate = part * law(y[:3])
            strain = (shares * moduli) @ rate / (shares @ moduli)
            return np.concatenate([moduli * (strain - rate), rate])

        run = solve_ivp(change, (0, length), state, rtol=1e-9, atol=1e-11, max_step=length / 50)
        state, least = run.y[:, -1], min(least, run.y[0].min())
    time, creep = 1.0, state[3:]
    gained = creep[2] + state[2] - 1  # the metal has the modulus 1 and started at the stress 1
    assert least < 0.85
    assert creep[0] > gained + 0.03
    assert creep[0] > 1.03 * time * law(1.0)


def two_histories(rng: np.random.Generator, flows: bool) -> tuple[bool, bool]:
    """Two sections, whose layer forms under load or was there before, and the bounds between them.
    Gives if the first is finished at some time, and if the metal of the second flows again."""
    strip = Strip.drawn(rng)
    pull, count = strip.pull, len(strip.lengths)
    if rng.random() < 0.3:
        strip.lengths = 10 * strip.lengths
    law, raw = any_rising(rng, pull), any_rising(rng, pull)
    top = pull + over_decades(rng, 1e-3, 3)
    slowest = law(strip.beside(top))
    done = int(rng.integers(0, count + 1))  # the interval from which the first is finished
    # A layer that is finished at some time keeps the conditions of the lag then as well.
    below = 0.0 if done < count else rng.choice([0.0, rng.exponential()])
    if slowest > 0 and raw(top) > 0 and rng.random() < 0.7:
        scale, shift = slowest / raw(top) * math.exp(-below), 0.0
    else:
        scale, shift = 1.0, slowest - raw(top) - below

    # With flow the stress of the metal has to rise all the time, as `second` keeps no yield stress.
    at_top, pace = scale * raw(top) + shift, any_wave(rng, 0.0 if flows else rng.choice([0.0, 0.5]))

    def finished(t: float, x: float) -> float:
        """It changes with time, but not at the stress `top`, where the metal limits it."""
        return at_top + math.exp(pace(t, 0.0)) * (scale * raw(x) + shift - at_top)

    soft = over_decades(rng, 0.2, 5)
    stiff = soft * rng.choice([1.0, over_decades(rng, 1, 20)])
    rise = any_course(rng, count)
    low, high = rise(0, 0), rise(count - 1, 1)
    begun, reach = rng.choice([0.0, rng.random()]), rng.random()

    def modulus(k: int, u: float) -> float:
        if k >= done:
            return stiff
        part = (rise(k, u) - low) / (high - low) if high > low else 0.0
        return soft + (stiff - soft) * (begun + (1 - begun) * reach * part)

    unfinished = forming(rng, strip, law, top, least=finished)
    end = float(np.sum(strip.lengths[:done]))
    if below == 0 and rng.random() < 0.4:  # it creeps as slowly as the finished layer at once
        end = 0.0

    def first(t, x):
        return unfinished(t, x) if t < end else finished(t, x), law(strip.beside(x))

    start = pull + over_decades(rng, 1e-3, 5) * rng.choice([0, 1, 1, 1])
    yields, bend = rng.uniform(0.05, 1.2) * pull, rng.uniform(1, 4)
    hard = over_decades(rng, 0.05, 20)
    lean = strip.share / (1 - strip.share)
    spring = 1 / stiff + lean / soft

    def left(x: float) -> float:
        """The plastic strain that a first load up to the stress x leaves in the metal."""
        return (max(x - yields, 0) / hard) ** bend

    def second(t, x):
        own, metal = finished(t, x), law(strip.beside(x))
        over = strip.beside(x) - yields
        if flows and over > 0 and metal < own:  # the stress of the metal rises, so it flows
            slope = lean * bend / hard * (over / hard) ** (bend - 1)
            metal += slope * (own - metal) / (spring + slope)
        return own, metal

    one = strip.solve(pull, first, modulus, lambda *_: soft)
    two = strip.solve(start, second, lambda *_: stiff, lambda *_: soft)
    room = 1e-5 * (1 + max(np.abs(run[:, 1:4]).max() for run in (one, two)))
    assert (one[:, 1] <= two[:, 1] + room).all()
    most = spring * (start - pull) + (1 / soft - 1 / stiff) * (top - pull)
    at_first = left(strip.beside(start))
    if flows:
        most += left(pull) - at_first
    more = two[:, 2] - one[:, 2]
    assert (more <= most + room).all()
    later = done < count and not flows
    if later:
        since = more[25 * done :] - more[25 * done]
        assert (since >= -room).all()
        assert (since <= spring * (two[25 * done, 1] - one[25 * done, 1]) + room).all()
    return later, flows and left(strip.beside(two[-1, 1])) > at_first + 1e-3


def test_before() -> None:
    """Draws a law of the metal, a law of the finished layer that may change with time, does not
    fall with stress and up to any s >= P is no faster than the metal beside it, a first layer that
    is never slower and keeps the conditions of the lag, its modulus on any course from that of the
    metal up, and a second layer that starts at any stress from P up. In some cases the first layer
    is finished at some time. In some the law of the finished layer is steady, and the metal of the
    second section hardens on a curved line and flows on in tension."""
    rng = np.random.default_rng(8112)
    seen = np.array([two_histories(rng, flows=bool(case % 2)) for case in range(400)])
    assert seen.sum(axis=0).min() > 20


def fibres(rng: np.random.Generator, pull: float) -> None:
    """A section of some fibres with one modulus. The first is the face and the last the core."""
    count, intervals = int(rng.integers(1, 7)), int(rng.integers(1, 4))
    shares = rng.dirichlet(np.full(count, rng.choice([0.3, 3.0])))
    modulus = over_decades(rng, 0.2, 20)
    fast, other = any_rising(rng, pull or 1.0), any_rising(rng, pull or 1.0)
    squeezed = over_decades(rng, 0.01, 10, count)

    def stresses(creep: np.ndarray) -> np.ndarray:
        """All fibres have one strain, and their mean stress is P."""
        return pull + modulus * ((creep @ shares)[..., None] - creep)

    def solve(creep: np.ndarray, seen: np.ndarray) -> np.ndarray:
        """The creep strains of all fibres in a time in which their laws change smoothly."""
        slower = any_wave(rng, rng.choice([0.0, 1.0]))
        shape = [any_wave(rng, 1.0) for _ in range(count)]
        bent, lowest = rng.random() < 0.5, rng.choice([0.0, rng.random()])

        def law(j: int, t: float, x: float) -> float:
            if j == count - 1:
                return fast(x)
            if x <= 0:
                return squeezed[j] * x
            part = lowest + (1 - lowest) * math.sin(slower(t, 0)) ** 2
            most = fast(x)
            least = part * min(most, other(x)) if bent else part * most
            return least + (math.sin(shape[j](t, x)) ** 2 * (most - least) if j else 0.0)

        run = solve_ivp(
            lambda t, y: [law(j, t, x) for j, x in enumerate(stresses(y))],
            (seen[0], seen[-1]),
            creep,
            "LSODA",
            seen,
            rtol=1e-9,
            atol=1e-11,
            max_step=(seen[-1] - seen[0]) / 20,
        )
        assert run.success
        return run.y.T

    creep, begun = np.zeros(count), 0.0
    for length in over_decades(rng, 0.03, 4, intervals):
        seen = np.linspace(begun, begun + length, 25)
        rows = solve(creep, seen)
        stress, strain = stresses(rows), rows @ shares
        room = 1e-5 * (1 + np.abs(stress).max() + strain.max())
        assert stress.min() >= -room
        assert stress[:, 0].min() >= pull - room
        assert (stress[:, :1] >= stress - room).all()
        assert stress[:, -1].max() <= pull + room
        assert (rows[:, 0] <= strain + room).all()
        assert (strain <= seen * fast(pull) + room).all()
        creep, begun = rows[-1], seen[-1]


def test_inwards() -> None:
    """Draws one to six fibres with any shares, laws that change smoothly and in steps with time,
    the face the slowest and the core the fastest in tension, any other law between them, which may
    fall with stress, and laws in compression in any order."""
    rng = np.random.default_rng(8113)
    for case in range(150):
        fibres(rng, pull=0.0 if case % 20 == 0 else rng.uniform(0.5, 2))
