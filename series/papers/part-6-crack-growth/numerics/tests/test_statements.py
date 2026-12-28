"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion."""

import math
from bisect import bisect_right
from collections.abc import Callable
from itertools import pairwise

import numpy as np
import pytest
from scipy.integrate import quad, solve_ivp
from scipy.optimize import least_squares, minimize_scalar

from part6 import comparison


def _decaying_shell(radius, wall, young, nu, moment):
    """Slope and curvature at the crack of a tube wall that is loaded by a moment and no shear.
    Only the stiffness of the wall and the pressure that pushes it back are put in."""
    stiffness = young * wall**3 / (12 * (1 - nu**2))
    pressure = young * wall / radius**2
    scale = math.sqrt(radius * wall)  # lengths over this, so that the matrix is well scaled
    companion = np.zeros((4, 4))
    companion[0, 1] = companion[1, 2] = companion[2, 3] = 1.0
    companion[3, 0] = -pressure / stiffness * scale**4
    rates, shapes = np.linalg.eig(companion)
    dying = shapes[:, rates.real < 0]
    assert dying.shape == (4, 2)
    wanted = np.array([moment / stiffness * scale**2, 0.0])
    share = np.linalg.solve(dying[2:4], wanted)
    state = (dying @ share).real
    return state[1] / scale, state[2] / scale**2


def _ring_turn(radius, stiffness, moment, pieces=4000):
    """Turn at the crack of a ring that is cut there and bent by a moment, over the half ring. The
    hoop force is the one that leaves the two faces, at mid-wall, on the line of the crack."""
    angle = (np.arange(pieces) + 0.5) * math.pi / pieces  # from the crack
    step = math.pi / pieces * radius
    lever = radius * (1 - np.cos(angle))  # of a hoop force at the crack

    def shift_and_turn(bending):
        turned = bending / stiffness * step
        # turn of each piece, summed from the far side of the ring, which stays on its line
        turn = np.cumsum(turned[::-1])[::-1] - turned / 2
        return np.sum(turn * np.sin(angle)) * step, np.sum(turned)

    shift_moment, turn_moment = shift_and_turn(np.ones(pieces))
    shift_force, turn_force = shift_and_turn(lever)
    force = -moment * shift_moment / shift_force
    return moment * turn_moment + force * turn_force


def test_held() -> None:
    """Draws 400 tubes (r over the wall 5 to 10000, Poisson's ratio -0.95 to 0.5, any stiffness,
    moments of both signs). The wall round the tube is solved from its equation, the ring by the
    turning of its pieces."""
    rng = np.random.default_rng(61)
    for case in range(400):
        wall = 10 ** rng.uniform(-1, 2)
        radius = wall * 10 ** rng.uniform(math.log10(5), 4)
        nu = (0.0, 0.5, 0.3, rng.uniform(-0.95, 0.5))[case % 4]
        young = 10 ** rng.uniform(2, 6)
        moment = rng.choice([-1, 1]) * 10 ** rng.uniform(-3, 4)
        slope, curvature = _decaying_shell(radius, wall, young, nu, moment)
        round_length = math.sqrt(radius * wall) / (3 * (1 - nu**2)) ** 0.25
        # the wall is straight again far from the crack: it turns by its slope, the other way
        assert -slope == pytest.approx(curvature * round_length, rel=1e-8)
        stiffness = young * wall**3 / (12 * (1 - nu**2))
        turn = _ring_turn(radius, stiffness, moment)
        assert turn == pytest.approx(moment / stiffness * math.pi * radius / 3, rel=1e-5)


def test_powers() -> None:
    """Draws 2000 pairs of power laws: n from 0.05 to 50, k from 1/1000 to 10000 (also k = 1 and a
    layer that creeps faster), any coefficient and any common creep rate above zero."""
    rng = np.random.default_rng(62)
    for case in range(2000):
        n = 10 ** rng.uniform(math.log10(0.05), math.log10(50))
        k = 1.0 if case % 10 == 0 else 10 ** rng.uniform(-3, 4)
        # logarithms, since a small n gives stresses beyond the range of a float
        log_bulk = rng.uniform(-60, 5)
        log_layer = log_bulk - math.log(k)
        log_rate = rng.uniform(-30, 3)
        stress_bulk = (log_rate - log_bulk) / n
        stress_layer = (log_rate - log_layer) / n
        power_bulk = stress_bulk + log_rate
        power_layer = stress_layer + log_rate
        mixed = stress_bulk + log_layer + n * stress_bulk
        tolerance = 1e-9 * (1 + abs(stress_bulk) + abs(stress_layer))
        assert abs(power_layer - power_bulk - math.log(k) / n) < tolerance
        assert abs(power_layer - mixed - (1 + 1 / n) * math.log(k)) < tolerance


def _time_to_reach(end, start, speed, slowest):
    """Time at which a depth that grows at `speed` (never below `slowest`) arrives at `end`."""

    def arrived(_, depth):
        return depth[0] - end

    arrived.terminal = True
    longest = (end - start) / slowest
    run = solve_ivp(
        lambda _, depth: [speed(depth[0])],
        (0, 1.1 * longest),
        [start],
        events=arrived,
        rtol=1e-9,
        atol=1e-12 * start,
        max_step=longest / 50,
    )
    return run.t_events[0][0]


def test_used() -> None:
    """Draws 60 cracks: a driving length through random points (it may fall with depth), q from just
    above 0 to 3, a steady stress and creep rate, and two ductilities for each. The growth law is
    integrated in time until the crack arrives."""
    rng = np.random.default_rng(63)
    for case in range(60):
        start = 10 ** rng.uniform(-3, 0)
        end = start * (1 + 10 ** rng.uniform(-1, 1.5))
        places = np.linspace(start, end, 6)
        lengths = 10 ** rng.uniform(-1, 1, 6)
        q = (0.01, 1.0, 0.81, rng.uniform(0, 3))[case % 4]
        coefficient, stress = 10 ** rng.uniform(-3, 1), 10 ** rng.uniform(0, 3)
        rate = 10 ** rng.uniform(-8, -2)
        needed = sum(
            quad(
                lambda x, q=q, at=(low, high), r=r: np.interp(x, at, r) ** (-q),
                low,
                high,
            )[0]
            for (low, high), r in zip(pairwise(places), pairwise(lengths), strict=True)
        )
        printed = rate ** (1 - q) / (coefficient * stress**q) * needed
        for ductility in 10 ** rng.uniform(-3, 0.5, 2):
            factor = coefficient * (stress * rate) ** q / ductility
            time = _time_to_reach(
                end,
                start,
                lambda x, c=factor, at=places, r=lengths, q=q: c * np.interp(x, at, r) ** q,
                factor * min(lengths**q),
            )
            assert rate * time / ductility == pytest.approx(printed, rel=1e-5)


def _uneven_weight(rng, cells):
    """A weight on equal cells that is at most its mean up to some depth and at least its mean
    beyond it. It need not rise, and it may be below zero."""
    turning = rng.integers(1, cells)
    below, above = rng.exponential(size=turning), rng.exponential(size=cells - turning)
    below[rng.random(turning) < 0.3] = 0.0
    above *= np.sum(below) / np.sum(above)
    mean = rng.choice([0.1, 1.0, 10.0, 0.0, -1.0], p=[0.3, 0.3, 0.3, 0.05, 0.05])
    return mean + np.concatenate([-below, above])


def _falling_stress(rng, cells):
    """An extra stress on equal cells that is not below zero and does not rise with depth."""
    if rng.random() < 0.1:
        return np.full(cells, rng.exponential())  # even over the whole crack
    drops = rng.exponential(size=cells) * (rng.random(cells) < rng.random())
    return np.cumsum(drops[::-1])[::-1] * 10 ** rng.uniform(-2, 1)


def test_extra() -> None:
    """Draws 4000 cracks with a weight and an extra stress on 2 to 40 cells of any depth that meet
    the two conditions, V from 0 to 3, and 1000 sharp layers with M from 1 to 10 and the tip at
    the edge or beyond. Y comes from K under the bulk stress alone."""
    rng = np.random.default_rng(64)
    for case in range(5000):
        cells = int(rng.integers(2, 41))
        depth, stress = 10 ** rng.uniform(-3, 2), 10 ** rng.uniform(-1, 3)
        width = depth / cells
        weight = _uneven_weight(rng, cells)
        plastic = rng.choice([0.0, 1.0, rng.uniform(0, 3)])
        sharp = case >= 4000
        if sharp:
            crossed = int(rng.integers(1, cells + 1))
            strength = rng.uniform(1, 10)
            extra = np.where(np.arange(cells) < crossed, (strength - 1) * stress, 0.0)
        else:
            extra = _falling_stress(rng, cells) * stress
        alone = np.sum(weight * stress) * width
        true = alone + plastic * np.sum(weight * extra) * width
        geometry = alone / (stress * math.sqrt(math.pi * depth))
        delta = plastic / stress * np.sum(extra) * width
        effective = (depth + delta) ** 2 / depth
        bound = geometry * stress * math.sqrt(math.pi * effective)
        size = np.sum(np.abs(weight) * (stress + plastic * extra)) * width
        assert true <= bound + 1e-10 * size
        if sharp:
            printed = plastic * (strength - 1) * crossed * width
            assert delta == pytest.approx(printed, abs=1e-12 * depth)


def test_bulk() -> None:
    """Draws 6000 walls on cells: a crack through the layer, a proof stress in the ligament that is
    nowhere below that of the bulk, a weight and an extra stress as in `test_extra`, a load of
    zero or more, and a curve of random steps that does not rise. Counts the cases that pass with
    bulk properties, and those of them that are close to the curve."""
    rng = np.random.default_rng(65)
    met = 0
    for _ in range(6000):
        cells, ligament = int(rng.integers(2, 20)), int(rng.integers(1, 20))
        width = 10 ** rng.uniform(-2, 1)
        depth = cells * width
        stress, plastic = (
            10 ** rng.uniform(0, 3),
            rng.choice([0.0, 1.0, rng.uniform(0, 3)]),
        )
        weight = _uneven_weight(rng, cells)
        extra = _falling_stress(rng, cells) * stress
        alone = np.sum(weight) * width * stress
        true = alone + plastic * np.sum(weight * extra) * width
        delta = plastic / stress * np.sum(extra) * width
        geometry = alone / (stress * math.sqrt(math.pi * depth))
        bound = geometry * stress * math.sqrt(math.pi * (depth + delta) ** 2 / depth)
        yield_bulk = 10 ** rng.uniform(1, 3)
        yields = yield_bulk * (1 + rng.exponential(size=ligament) * (rng.random(ligament) < 0.5))
        limit_bulk, limit = yield_bulk * ligament * width, np.sum(yields) * width
        load = rng.choice([0.0, rng.uniform(0, 2) * limit_bulk])
        steps = np.sort(rng.uniform(0, 2, 6))
        heights = np.sort(rng.uniform(0, 1.5, 7))[::-1]

        def curve(ratio, steps=steps, heights=heights):
            return heights[np.searchsorted(steps, ratio, side="right")]

        # a toughness that is just enough with bulk properties, or any other
        toughness = max(abs(bound), 1e-9) * 10 ** rng.uniform(-0.5, 1)
        allowed = curve(load / limit_bulk)
        if rng.random() < 0.5 and bound > 0 and allowed > 0:
            toughness = bound / allowed * (1 + 1e-12)
        if bound / toughness <= allowed:
            met += 1
            room = 1e-10 * np.sum(np.abs(weight) * (stress + plastic * extra)) * width
            assert (true - room) / toughness <= curve(load / limit)
    assert met > 2000


def test_run() -> None:
    """Draws 3000 runs over 200 depths with any K (0 or more), any toughness against arrest in
    the layer and a bulk that arrests a crack at the edge, and 3000 sharp layers with M from 2 to
    20 at depths from the edge to (M - 1)^2 layers, both ends included."""
    rng = np.random.default_rng(66)
    for _ in range(3000):
        count, edge = 200, int(rng.integers(1, 199))  # the edge is a depth of this list
        start = int(rng.integers(0, edge))
        dynamic = rng.uniform(1, 3)
        intensity = 10 ** rng.uniform(-1, 2, count) * (rng.random(count) > 0.02)
        arrest = 10 ** rng.uniform(-3, 3, count)
        arrest[edge:] = dynamic * intensity[edge] + 10 ** rng.uniform(-9, 2)
        stops = [i for i in range(start, count) if dynamic * intensity[i] < arrest[i]]
        assert stops[0] <= edge
    for case in range(3000):
        strength = 2.0 if case % 10 == 0 else 2 + 18 * rng.random() ** 2
        layer, stress = 10 ** rng.uniform(-3, 1), 10 ** rng.uniform(0, 3)
        geometry = rng.uniform(0, 4)
        far = (strength - 1) ** 2 * layer
        depth = (layer, far, rng.uniform(layer, far))[case % 3]
        delta = (strength - 1) * layer
        bound = geometry * stress * math.sqrt(math.pi * (depth + delta) ** 2 / depth)
        at_edge = geometry * strength * stress * math.sqrt(math.pi * layer)
        assert bound <= at_edge * (1 + 1e-12)


def decades(rng: np.random.Generator, low: float, high: float) -> float:
    """A number spread evenly over the decades from `low` to `high`."""
    return float(math.exp(rng.uniform(math.log(low), math.log(high))))


# ---------------------------------------------------------------- a dwell with a transient


def spent_share(rng: np.random.Generator) -> tuple[Callable, list[float]]:
    """How the drop of the squared stress is spread over a dwell of unit length: its rate, whose
    integral is one, and the times at which that rate jumps."""
    kind = rng.integers(3)
    if kind == 0:
        return lambda t: 1.0, []
    if kind == 1:
        m = decades(rng, 0.1, 10)
        return lambda t: m * t ** (m - 1), []
    times = np.sort(rng.random(5))
    drops = rng.dirichlet(np.full(6, 0.3)) * (rng.random(6) < 0.7)
    drops = drops / drops.sum() if drops.sum() > 0 else np.full(6, 1 / 6)
    rates = drops / np.diff(np.concatenate([[0], times, [1]]))
    return lambda t: float(rates[np.searchsorted(times, t, side="right")]), list(times)


def test_transient():
    """Draws a stress that falls from sigma_0 in any way, with rests, bursts and primary creep, down
    to zero or not, any q in (0, 1), and R, R_0 from zero over many decades. Then a steady stress
    and rate at any time, with n from nearly zero to 30."""
    rng = np.random.default_rng(6_01)
    closest, summed = 0.0, 0
    for _ in range(400):
        q, n = rng.uniform(0.02, 0.98), decades(rng, 0.05, 30)
        start, modulus, length = decades(rng, 1, 1e3), decades(rng, 1e3, 1e6), decades(rng, 1, 1e5)
        follow_up = decades(rng, 0.1, 100)
        steady, elastic = (0.0 if rng.random() < 0.1 else decades(rng, 1e-3, 1e3) for _ in "ab")
        kept = rng.choice([0.0, rng.random()])
        rate, jumps = spent_share(rng)
        # R p t = spent * rate(t / T) * t / T, and the other term times t
        spent = steady * follow_up * start**2 * (1 - kept**2) / (2 * modulus)
        excess = elastic * start**2 / ((n + 1) * modulus)

        def loaded(s, q=q, rate=rate, spent=spent, excess=excess):
            """(C t)^q at t = T s^(1/(1-q)), a change of variable that takes the 1/t away."""
            t = s ** (1 / (1 - q))
            return (excess + (spent * rate(t) * t if t > 0 else 0.0)) ** q

        edges = [0.0, *(t ** (1 - q) for t in jumps), 1.0]
        total = sum(quad(loaded, a, b, limit=200)[0] for a, b in pairwise(edges))
        total *= length ** (1 - q) / (1 - q)
        bound = (
            (start**2 / modulus) ** q
            * length ** (1 - q)
            * ((steady * follow_up / 2) ** q + elastic**q / ((1 - q) * (n + 1) ** q))
        )
        assert total <= bound * (1 + 1e-7)
        closest = max(closest, total / bound if bound > 0 else 0.0)
        # Without a transient: R^q times the growth load, a plain sum where the power has steps
        if elastic == 0 and rate(0.25) == rate(0.26):
            mean = follow_up * start**2 * (1 - kept**2) / (2 * modulus * length)
            pieces = pairwise([0.0, *jumps, 1.0])
            load = sum((mean * rate((a + b) / 2)) ** q * (b - a) * length for a, b in pieces)
            assert total == pytest.approx(steady**q * load, rel=1e-6)
            summed += 1
    assert closest > 0.99 and summed > 10

    for _ in range(20000):
        n, stress, creep = decades(rng, 1e-2, 30), decades(rng, 1e-2, 1e3), decades(rng, 1e-12, 1)
        modulus, time = decades(rng, 1e3, 1e6), decades(rng, 1e-8, 1e8)
        steady, elastic = decades(rng, 1e-3, 1e3), decades(rng, 1e-3, 1e3)
        z = steady / elastic * creep * time / (stress / modulus)
        power = steady * stress * creep
        over = (n + 1) * math.log1p(z)  # the logarithm of x^(n+1)
        joined = power / -math.expm1(-over)
        added = power + elastic * stress**2 / ((n + 1) * modulus * time)
        assert joined <= added * (1 + 1e-12)


# ---------------------------------------------------------------- the worst relaxation


def master_log(shrink, n: float, q: float):
    """The logarithm of the right side of eq:master at x = e^(-shrink), without overflow."""
    mu = (n + 1) * q - n + 1
    fall = (n - 1) * shrink
    first = (1 - q) * (math.log(n - 1) - fall - np.log(-np.expm1(-fall)))
    if mu == 0:
        return first + np.log(shrink)
    rise = abs(mu) * shrink
    last = np.log(-np.expm1(-rise) / abs(mu))
    return first + last + (rise if mu < 0 else 0.0)


def norton_load(start, modulus, follow_up, length, n, q, coefficient) -> tuple[float, float]:
    """Stress at the end and growth load of a dwell with Norton creep, summed over time in pieces
    whose length grows as the creep slows down. The stress solves eq:relax."""
    slowing = (n - 1) * modulus * coefficient * start ** (n - 1) / follow_up

    def fallen(t: float) -> float:
        """The logarithm of the stress over sigma_0 at the time t."""
        return -math.log1p(slowing * t) / (n - 1)

    def power(y: float) -> float:
        log_power = math.log(coefficient) + (n + 1) * (
            math.log(start) + fallen(math.expm1(y) / slowing)
        )
        return math.exp(q * log_power + y) / slowing

    edges = np.linspace(0, math.log1p(slowing * length), 9)
    total = sum(quad(power, a, b, epsabs=0, epsrel=1e-11)[0] for a, b in pairwise(edges))
    return start * math.exp(fallen(length)), total


def relaxed(start, modulus, follow_up, length, n, q, coefficient) -> tuple[float, float]:
    """The same two numbers by stepping eq:relax and the growth load forward in time."""
    load = (coefficient * start ** (n + 1)) ** q * length

    def rates(t, y):
        stress = start * y[0]
        creep = coefficient * stress**n
        fall = -modulus / follow_up * creep
        return [fall * length / start, (stress * creep) ** q * length / load]

    run = solve_ivp(rates, (0, 1), [1, 0], method="LSODA", rtol=1e-10, atol=1e-13)
    return start * run.y[0, -1], load * run.y[1, -1]


def test_worst():
    """Draws n from just above 1 to 40 and q over (0, 1), with mu = 0 among them, and dwells from
    any start stress with any creep coefficient, from no relaxation to nearly all."""
    rng = np.random.default_rng(6_02)
    for case in range(150):
        n = 1 + decades(rng, 1e-2, 39)
        q = rng.uniform(0.02, 0.98)
        if case % 5 == 0:
            q = (n - 1) / (n + 1)
        # One maximum over all ratios, inside (0, 1): the curve rises and then falls
        shrink = np.geomspace(1e-7, 1e3, 4001)
        curve = master_log(shrink, n, q)
        turn = int(np.argmax(curve))
        assert 0 < turn < len(shrink) - 1
        assert (np.diff(curve)[:turn] > 0).all() and (np.diff(curve)[turn:] < 0).all()
        best = minimize_scalar(
            lambda s, n=n, q=q: -float(master_log(s, n, q)),
            bounds=(shrink[turn - 1], shrink[turn + 1]),
            method="bounded",
            options={"xatol": 1e-12},
        ).x
        for _ in range(3):
            start, modulus = decades(rng, 1, 1e3), decades(rng, 1e3, 1e6)
            follow_up, length = decades(rng, 0.1, 100), decades(rng, 1e-2, 1e5)
            scale = follow_up / ((n - 1) * modulus * length * start ** (n - 1))
            dwell = (start, modulus, follow_up, length, n, q)
            size = (follow_up * start**2 / modulus) ** q * length ** (1 - q)
            # The coefficient that relaxes the stress to x* sigma_0, and its growth load
            chosen = scale * math.expm1((n - 1) * best)
            end, most = norton_load(*dwell, chosen)
            assert chosen > 0
            assert end == pytest.approx(start * math.exp(-best), rel=1e-9)
            assert relaxed(*dwell, chosen) == pytest.approx((end, most), rel=1e-6)
            for _ in range(3):
                end, load = norton_load(*dwell, chosen * decades(rng, 1e-6, 1e6))
                assert load <= most * (1 + 1e-8)
                if end == 0 or end > start * (1 - 1e-6):  # too small or too near to divide
                    continue
                printed = math.exp(master_log(math.log(start / end), n, q))
                assert load / size == pytest.approx(printed, rel=1e-5)


def test_worst_needs_a_dwell_without_a_primary_load():
    """A dwell of 10 000 h from 300 MPa with the secondary creep of the paper and Z = 1, and with a
    creep rate 10 and 100 times as high. The stress relaxes by the creep rate in excess of that at
    the primary stress. Without a primary stress a higher creep rate gives a smaller growth load
    here. With one of 200 MPa it gives a greater one each time, without a most severe creep rate."""
    modulus, start, n, q, length = 184615.4, 300.0, 8.2, 0.85, 1e4

    def load(primary, coefficient):
        def change(y, state):
            time, creep = math.exp(y), coefficient * state[0] ** n
            fall = modulus * (creep - coefficient * primary**n)
            return [-fall * time, (state[0] * creep) ** q * time]

        span = (math.log(1e-8), math.log(length))
        found = solve_ivp(change, span, [start, 0.0], method="LSODA", rtol=1e-9, atol=1e-13)
        return found.y[1, -1]

    rates = [factor * 5.28e-26 for factor in (1, 10, 100)]
    free = [load(0.0, rate) for rate in rates]
    exact = [norton_load(start, modulus, 1.0, length, n, q, rate)[1] for rate in rates]
    assert free == pytest.approx(exact, rel=1e-5)
    assert free[0] > free[1] > free[2]
    held = [load(200.0, rate) for rate in rates]
    assert held[1] > 5 * held[0]
    assert held[2] > 5 * held[1]


# ---------------------------------------------------------------- the driving length


def test_error():
    """Draws a true driving length and a ductility with a random value in each of many slices, an
    estimate anywhere within the factor c of 1 to 100, also at its two ends, and q from just above
    0 to 3."""
    rng = np.random.default_rng(6_03)
    furthest = 0.0
    for case in range(3000):
        q = decades(rng, 1e-6, 1) if case % 10 == 0 else rng.uniform(0, 3)
        factor = 1.0 if case % 11 == 0 else decades(rng, 1.001, 100)
        count = int(rng.integers(1, 40))
        steps = rng.dirichlet(np.full(count, 0.5)) * decades(rng, 1e-3, 1e3)
        ductility = np.exp(rng.uniform(-5, 1, count))
        true = np.exp(rng.uniform(-6, 6, count))
        way = rng.choice([-1.0, 1.0], count) if case % 2 else np.full(count, rng.choice([-1, 1]))
        off = factor ** (way * rng.choice([1.0, rng.random()]))
        load = steps @ (ductility * true**-q)
        estimate = steps @ (ductility * (true * off) ** -q)
        assert factor**-q * (1 - 1e-12) <= estimate / load <= factor**q * (1 + 1e-12)
        if factor**q > 1.1:
            furthest = max(furthest, abs(math.log(estimate / load)) / (q * math.log(factor)))
    assert furthest > 0.999


def test_closed():
    """Draws a crack of any depth in uniform material, q from 0 to 1, and a creep power that jumps
    and rests. R is in proportion to the depth, constant, or first the one and then the other as in
    eq:limits. In that case a_0 and the growth load count from where R has become constant."""
    rng = np.random.default_rng(6_04)
    turned = 0
    for case in range(300):
        q = rng.uniform(0.01, 0.97)
        start, per_depth = decades(rng, 1e-3, 1e2), decades(rng, 0.1, 20)
        rest = start * per_depth * decades(rng, 1.01, 5)
        kind = case % 3
        coefficient = decades(rng, 1e-3, 1e3)  # D over the ductility

        def grow(depth, kind=kind, q=q, per_depth=per_depth, rest=rest, coefficient=coefficient):
            length = (per_depth * depth, rest, min(per_depth * depth, rest))[kind]
            return coefficient * length**q

        # Powers p of a history in pieces, such that the depth rises by a few times itself
        spans = rng.dirichlet(np.ones(5))
        powers = rng.random(5) * (rng.random(5) < 0.8) * start / grow(start) * decades(rng, 0.3, 10)
        depth, load, began = start, 0.0, None

        def reached(_, y, rest=rest, per_depth=per_depth):
            return y[0] * per_depth - rest

        reached.terminal = True
        for span, power in zip(spans, powers, strict=True):  # power stands for p^q
            left = span
            while left > 0 and power > 0:
                stop = reached if kind == 2 and began is None else None
                run = solve_ivp(
                    lambda _, y, power=power: [grow(y[0]) * power],
                    (0, left),
                    [depth],
                    events=stop,
                    rtol=1e-11,
                    atol=1e-14 * start,
                    method="DOP853",
                )
                depth, load, left = run.y[0, -1], load + power * run.t[-1], left - run.t[-1]
                if run.status == 1:
                    began, turned = (depth, load), turned + 1
        if kind == 0 or (kind == 2 and began is None):
            c = coefficient * per_depth**q
            printed = (start ** (1 - q) + (1 - q) * c * load) ** (1 / (1 - q))
        else:
            first, before = began or (start, 0.0)
            printed = first + coefficient * rest**q * (load - before)
        assert depth == pytest.approx(printed, rel=1e-8)
    assert turned > 20

    for _ in range(500):
        n, rate = decades(rng, 0.02, 50), decades(rng, 1e-9, 1e3)
        reference, at = decades(rng, 1, 1e3), rate * decades(rng, 1e-3, 1e3)
        energy = quad(lambda u, n=n: u ** (1 / n), 0, 1, epsabs=0, epsrel=1e-11, limit=200)[0]
        energy *= reference * (rate / at) ** (1 / n) * rate
        stress = reference * (rate / at) ** (1 / n)
        assert energy == pytest.approx(n / (n + 1) * stress * rate, rel=1e-8)


# ---------------------------------------------------------------- the end of growth


def passage(edges, factors, powers, low: float, high: float) -> float:
    """The integral of 1/g from `low` to `high`, with g = factor x^power in each stretch."""
    total = 0.0
    for (a, b), factor, power in zip(pairwise(edges), factors, powers, strict=True):
        a, b = max(a, low), min(b, high)
        if a < b:
            size = (1 - power) * math.log(b / a)
            total += (
                a ** (1 - power)
                / factor
                * math.log(b / a)
                * (math.expm1(size) / size if size else 1.0)
            )
    return total


def test_share():
    """Draws a_0 < a_1 < a_2 from nearly equal to a million apart, and a growth function in up to
    six stretches with steps, also a step at a_1: one that does not fall, one that rises no faster
    than the depth, and one that does both. The last draws hold eq:limits with q from 0 to 1."""
    rng = np.random.default_rng(6_05)
    least, most = math.inf, 0.0
    for case in range(6000):
        a0 = decades(rng, 1e-3, 10)
        a1 = a0 * (1 + decades(rng, 1e-3, 1e3))
        a2 = a1 * (1 + decades(rng, 1e-3, 1e3))
        kind = case % 4
        count = int(rng.integers(0, 6))
        inner = np.exp(rng.uniform(math.log(a0), math.log(a2), count))
        if count and case % 3 == 0:
            inner[0] = a1
        edges = np.concatenate([[a0], np.sort(inner), [a2]])
        # The slope of ln g over ln a: from 0 up, up to 1, or between the two; then the steps
        slopes = {0: (0, 5), 1: (-5, 1), 2: (0, 1), 3: (0, 1)}[kind]
        powers = rng.choice([slopes[0], slopes[1], *rng.uniform(*slopes, 3)], count + 1)
        jumps = rng.exponential(1.0, count) * (rng.random(count) < 0.6)
        jumps *= {0: 1, 1: -1, 2: 0, 3: 0}[kind]
        if kind == 3:  # g = min(factor a, constant)^q
            q = rng.uniform(0, 1)
            edges, powers, jumps = np.array([a0, rng.uniform(a0, a2), a2]), np.array([q, 0]), [0.0]
        factors = [decades(rng, 1e-6, 1e6)]
        for edge, jump, before, after in zip(edges[1:-1], jumps, powers, powers[1:], strict=False):
            factors.append(factors[-1] * edge ** (before - after) * math.exp(jump))
        beyond = passage(edges, factors, powers, a1, a2)
        share = beyond / passage(edges, factors, powers, a0, a2)
        lengths, logarithms = (a2 - a1) / (a2 - a0), math.log(a2 / a1) / math.log(a2 / a0)
        if kind != 1:
            assert share <= lengths * (1 + 1e-9)
            most = max(most, share / lengths)
        if kind != 0:
            assert share >= logarithms * (1 - 1e-9)
            least = min(least, share / logarithms)
    assert most > 0.999 and least < 1.001


def test_wall():
    """Draws a set of depths in (0, 1), any factor Y >= 0 at each, an assessment curve that is
    anywhere above f(1) before yield, jumps and turns among it, and walls from far thinner to far
    thicker than T*, T* itself among them. Tries every depth at loads from zero to yield. In a
    thicker wall fracture is at yield at the latest for one of the depths, and not for all."""
    rng = np.random.default_rng(6_06)
    spared = 0
    for case in range(2000):
        count = int(rng.integers(1, 30))
        depths = rng.beta(0.5, 0.5, count) * (1 - 2e-9) + 1e-9
        geometry = rng.exponential(1.0, count) * (rng.random(count) < 0.8)
        geometry[0] += 1e-3
        proof, toughness = decades(rng, 10, 1e3), decades(rng, 0.1, 1e3)
        ends = rng.uniform(0.01, 1.5)  # f(1)
        loads = np.concatenate([[0.0], np.sort(rng.random(19)), [1.0]])
        curve = ends + rng.exponential(0.3, 21) * (rng.random(21) < 0.7)
        curve[-1] = ends
        greatest = max(geometry * (1 - depths) * np.sqrt(depths))
        limit = (ends * toughness / (greatest * proof)) ** 2 / math.pi
        wall = limit * (1.0 if case % 10 == 0 else decades(rng, 1e-3, 1e3))
        # K_r at every depth (rows) and load (columns)
        stress = np.outer(proof * (1 - depths), loads)
        ratio = geometry[:, None] * stress * np.sqrt(math.pi * depths * wall)[:, None] / toughness
        if wall <= limit:
            assert (ratio <= curve * (1 + 1e-12)).all()
        else:
            assert (ratio > curve).any()
            spared += (ratio <= curve).all(axis=1).any()
    assert spared > 100

    x = np.linspace(0, 1, 300_001)
    product = (1 - x) * np.sqrt(x)
    assert x[np.argmax(product)] == pytest.approx(1 / 3, abs=1e-5)
    assert product.max() == pytest.approx(2 / (3 * math.sqrt(3)), rel=1e-9)


# --- separation, materials, ductility, shape, arrest, any-law ------------------------------------
# A crack is marched through steps in depth and jumps in time by a Runge-Kutta program that knows
# only its growth rate, dot(a) = g(a) p(t)^q. The integrals of 1/g are by Gauss's rule, those of
# p^q in closed form. The exponent q is above zero, as printed: for q < 0 the rate would be infinite
# where p is zero.

GAUSS_X, GAUSS_W = np.polynomial.legendre.leggauss(60)


class DepthProfile:
    """A positive function of depth: a list of steps and one smooth function between two of them.
    At a step it has the value of the material ahead."""

    def __init__(self, start, steps, functions):
        self.start, self.steps, self.functions = start, list(steps), list(functions)

    def __call__(self, x):
        return self.functions[bisect_right(self.steps, x)](x)

    def pieces(self, end):
        """The stretches between the start and `end`, each with its function."""
        inner = [x for x in self.steps if self.start < x < end]
        for low, high in pairwise([self.start, *inner, end]):
            yield low, high, self.functions[bisect_right(self.steps, low)]

    def integral(self, end):
        """The integral of the function from the start to `end`."""
        return sum(
            (high - low) / 2 * np.sum(GAUSS_W * function(low + (high - low) * (GAUSS_X + 1) / 2))
            for low, high, function in self.pieces(end)
        )

    def resistance(self, depth):
        """The left side of the balance, for this profile as the growth function."""
        return combined(lambda g: 1 / g, self).integral(depth)


def combined(formula, *profiles):
    """The profile formula(f(x), g(x), ..), with the steps of all."""
    start, steps = profiles[0].start, sorted({x for f in profiles for x in f.steps})

    def piece(low):
        parts = [f.functions[bisect_right(f.steps, low)] for f in profiles]
        return lambda x: formula(*(part(x) for part in parts))

    return DepthProfile(start, steps, [piece(low) for low in [start, *steps]])


def draw_profile(rng, start, end, scale=1.0, monotone=0):
    """A profile with 0 to 4 steps between `start` and `end`, with values over four powers of ten.
    `monotone` = 1: it does not fall, -1: it does not rise."""
    steps = np.sort(rng.uniform(start, end, rng.integers(0, 5)))
    if steps.size and rng.random() < 0.1:
        steps[0] = start  # a step right at the start
    edges = [start, *steps, end]
    levels = 10.0 ** rng.uniform(-2, 2, len(edges) - 1) * scale
    if monotone:
        levels = np.sort(levels)[::monotone]

    def piece(index):
        low, width, level = edges[index], edges[index + 1] - edges[index], levels[index]
        room, wave = 1.0, rng.uniform(0, 0.8) * rng.choice([0, 1])
        if monotone:
            wave = 0.0
            if index + 1 < len(levels):
                room = abs(math.log(levels[index + 1] / level))
        size = rng.uniform(0, room) * rng.choice([0, 1]) * (monotone or rng.choice([-1, 1]))

        def function(x):
            y = np.clip((x - low) / (width or 1.0), 0.0, 1.0)
            return level * np.exp(size * y) * (1 + wave * np.sin(7 * y))

        return function

    return DepthProfile(start, steps, [piece(index) for index in range(len(levels))])


class PowerHistory:
    """Creep power p(t) >= 0 from time 0 to `end`, with the later value at a jump. A piece is
    c (t - left + shift)^m. The first is infinite at the start if shift = 0 and m < 0."""

    def __init__(self, edges, pieces, q):
        self.edges, self.pieces, self.q, self.end = list(edges), pieces, q, edges[-1]

    def load(self, t):
        """The growth load up to time t, the integral of p^q."""
        total = 0.0
        for low, high, (c, shift, m) in zip(self.edges, self.edges[1:], self.pieces, strict=False):
            if t > low:
                k, x, y = m * self.q + 1, shift, min(high, t) - low + shift
                total += c**self.q * (math.log(y / x) if k == 0 else (y**k - x**k) / k)
        return total

    def scaled(self, load):
        """The same history with every power times one number, so that its whole load is `load`."""
        factor = (load / self.load(self.end)) ** (1 / self.q)
        pieces = [(c * factor, shift, m) for c, shift, m in self.pieces]
        return PowerHistory(self.edges, pieces, self.q)


def draw_history(rng, q, end, load):
    """1 to 5 pieces: constant, rising, falling or zero, a quarter of them infinite at the start,
    with the growth load `load` in all."""
    edges = [0.0, *np.sort(rng.uniform(0, end, rng.integers(0, 5))), end]
    pieces = []
    for low, high in pairwise(edges):
        c = 10.0 ** rng.uniform(-2, 2) * (rng.random() > 0.2)
        m = rng.choice([0.0, rng.uniform(-3, 3)])
        pieces.append((c, (high - low) * 10.0 ** rng.uniform(-1, 1), m))
    if rng.random() < 0.25:
        pieces[0] = (1.0, 0.0, -rng.uniform(0, 0.9) / q)
    if not any(c for c, _, _ in pieces):
        pieces[-1] = (1.0, 1.0, 0.0)
    return PowerHistory(edges, pieces, q).scaled(load)


def advance(rate, edge, depth, left, piece, q, first, last):
    """Marches a crack through one smooth stretch, from the time `first` to `last` after `left`, or
    until it is at the step `edge`. Returns the time and the depth there."""
    c, shift, m = piece
    # the logarithm of time is the variable where the power starts from infinity
    logarithmic, begin, stop = shift == 0 and m < 0, first, last
    if logarithmic:
        begin, stop = math.log(first or math.exp(-36 / (1 + m * q)) * last), math.log(last)

    def slope(s, y):
        t = math.exp(s) if logarithmic else s
        return [rate(y[0], left + t, c**q * (t + shift) ** (m * q)) * (t if logarithmic else 1.0)]

    def reached(_, y):
        return y[0] - edge

    reached.terminal, reached.direction = True, 1
    found = solve_ivp(
        slope,
        (begin, stop),
        [depth],
        method="DOP853",
        rtol=1e-11,
        atol=1e-13 * abs(depth),
        events=reached if math.isfinite(edge) else None,
    )
    assert found.success
    if found.status == 1:
        return math.exp(found.t[-1]) if logarithmic else found.t[-1], edge
    return last, float(found.y[0, -1])


def march(rates, steps, start, history, times):
    """The depths at the sorted `times` of a crack that grows from `start`. rates[i](a, t, p^q) is
    the growth rate between two steps, and at a step the one ahead."""
    depth, side, depths = start, bisect_right(steps, start), {}
    ends = [*steps, math.inf]
    for low, high, piece in zip(history.edges, history.edges[1:], history.pieces, strict=False):
        now = 0.0
        for stop in [*(t for t in times if low < t < high), high]:
            while piece[0] > 0 and now < stop - low:
                now, depth = advance(
                    rates[side], ends[side], depth, low, piece, history.q, now, stop - low
                )
                side += depth == ends[side]
            depths[stop] = depth
    return [depths[t] for t in times]


def grow(g, history, times):
    """The depths at `times` of a crack with the growth function g."""
    rates = [lambda a, _, x, f=f: f(a) * x for f in g.functions]
    return march(rates, g.steps, g.start, history, times)


def draw_way(rng):
    """A start depth and the greatest depth considered."""
    start = 10.0 ** rng.uniform(-2, 1)
    return start, start * (1 + 10.0 ** rng.uniform(-1, 2))


def draw_exponent(rng, most=8.0):
    """The exponent q of the growth law, from 0.05 to `most`."""
    return 10.0 ** rng.uniform(math.log10(0.05), math.log10(most))


def draw_times(rng, history):
    """Three instants, the jumps and the end of a history."""
    return sorted([*rng.uniform(0, history.end, 3), *history.edges[1:]])


def test_separation():
    """Draws growth functions with 0 to 4 steps, q from 0.05 to 8, and pairs of histories with
    jumps, rests and infinite power at the start, a quarter of the pairs with equal loads."""
    rng = np.random.default_rng(601)
    for _ in range(120):
        start, end = draw_way(rng)
        g = draw_profile(rng, start, end, 10.0 ** rng.uniform(-3, 3))
        q, whole = draw_exponent(rng), g.resistance(end)
        shares = rng.uniform(0.01, 0.999, 2)
        if rng.random() < 0.25:
            shares[1] = shares[0]
        final = []
        for share in shares:
            history = draw_history(rng, q, 10.0 ** rng.uniform(-3, 5), share * whole)
            times = draw_times(rng, history)
            # every history has its crack, and the balance holds at every instant
            for t, depth in zip(times, grow(g, history, times), strict=True):
                assert start <= depth < end
                load = history.load(t)
                assert g.resistance(depth) == pytest.approx(load, rel=1e-7, abs=1e-9 * whole)
            final.append(depth)
        # one function of the growth load, and depths in the order of the loads
        if shares[0] == shares[1]:
            assert final[0] == pytest.approx(final[1], rel=1e-7)
        elif abs(shares[0] - shares[1]) > 1e-6:
            assert (final[0] <= final[1]) == (shares[0] <= shares[1])


def test_separation_needs_a_ductility_of_depth():
    """Two steady creep powers with one growth load. The ductility is that of a depth in one case,
    and in the other it is halved below a certain creep power, as for a ductility that depends on
    the creep rate. The depths are equal in the first case only, so the growth load is the single
    variable of the load history only if the ductility is a function of depth."""
    q, load, start = 0.85, 2.0, 1.0
    for slow in (0.2, 0.1):  # the ductility at the lower of the two creep powers
        depths = []
        for power, ductility in ((2.0, 0.2), (0.5, slow)):
            history = PowerHistory([0.0, load / power**q], [(power, 1.0, 0.0)], q)
            depths += march(
                [lambda _, __, x, e=ductility: x / e], [], start, history, [history.end]
            )
        growth = np.array(depths) - start
        assert growth == pytest.approx([load / 0.2, load / slow], rel=1e-6)


def test_materials():
    """Draws two growth functions with steps of their own, the first nowhere above the second and
    equal to it in a third of the cases, and two loads, half of them equal, else the first less."""
    rng = np.random.default_rng(602)
    below = 0
    for case in range(120):
        start, end = draw_way(rng)
        second, other = draw_profile(rng, start, end), draw_profile(rng, start, end)
        first = second if case % 3 == 0 else combined(lambda g, x: g / (1 + x), second, other)
        load = rng.uniform(0.01, 0.99) * second.resistance(end)
        share = 1.0 if rng.random() < 0.5 else rng.uniform(0.01, 1)
        depths = []
        for g, part in ((first, share), (second, 1.0)):
            q, length = draw_exponent(rng), 10.0 ** rng.uniform(-3, 5)
            history = draw_history(rng, q, length, part * load)
            depths += grow(g, history, [history.end])
        assert depths[0] <= depths[1] * (1 + 1e-8)
        below += depths[0] < depths[1] * (1 - 1e-6)
    assert below > 60


def ductility_case(rng):
    """One case of `test_ductility`. Returns whether the crack of (ii) ended shallower."""
    start, end = draw_way(rng)
    length = draw_profile(rng, start, end, 10.0 ** rng.uniform(-1, 1))
    ductile = draw_profile(rng, start, end, 10.0 ** rng.uniform(-3, 0))
    constant, q = 10.0 ** rng.uniform(-3, 3), draw_exponent(rng, 3.0)
    weight = combined(lambda r: r**-q, length)
    whole = combined(lambda e, w: e * w, ductile, weight).integral(end) / constant
    mean = constant * whole / weight.integral(end)
    values = np.concatenate([f(np.linspace(x, y, 400)) for x, y, f in ductile.pieces(end)])
    assert values.min() * (1 - 1e-3) <= mean <= values.max() * (1 + 1e-3)

    # (i) this load takes the crack to `end`, and so it does in uniform material of the mean
    g = combined(lambda r, e: constant * r**q / e, length, ductile)
    history = draw_history(rng, q, 10.0 ** rng.uniform(-3, 5), whole)
    for same in (g, combined(lambda r: constant * r**q / mean, length)):
        depth = grow(same, history, [history.end])[0]
        assert same.resistance(depth) == pytest.approx(whole, rel=1e-7)
        assert same.resistance(end) == pytest.approx(whole, rel=1e-9)

    # (ii) the ductility at the tip is the profile, plus parts that go with the stress, the creep
    # power, the depth and the time, and jump with the load
    history = history.scaled(rng.uniform(0.01, 0.99) * whole)
    count = len(history.pieces)
    more = 10.0 ** rng.uniform(-3, 1, 4) * rng.choice([0, 1], 4)
    stress, waves = 10.0 ** rng.uniform(-3, 0, count), rng.uniform(0, 10, 2)

    def rate(f):
        def growth(a, t, x):
            piece = min(bisect_right(history.edges, t), count) - 1
            wave = waves[0] * (a - start) / (end - start) + waves[1] * t / history.end
            added = more @ [stress[piece], 1 / (1 + x), math.sin(wave) ** 2, t / history.end]
            return f(a) * x / (1 + added)

        return growth

    times = draw_times(rng, history)
    real = march([rate(f) for f in g.functions], g.steps, start, history, times)
    limit = grow(g, history, times)
    assert all(a <= b * (1 + 1e-8) for a, b in zip(real, limit, strict=True))
    return real[-1] < limit[-1] * (1 - 1e-6)


def test_ductility():
    """(i) Draws the driving length and the ductility with steps of their own, D over six powers of
    ten and q from 0.05 to 3, since R^q spans too many powers of ten for a float beyond that. (ii)
    Draws ductilities that are a profile with steps, or more by an amount that depends on depth,
    stress, creep power and time."""
    rng = np.random.default_rng(603)
    assert sum(ductility_case(rng) for _ in range(70)) > 35


def test_shape():
    """Draws growth functions with 0 to 4 steps that do not fall, or do not rise, and compares the
    growth in two equal steps of growth load, each depth under a history of its own."""
    rng = np.random.default_rng(604)
    for _ in range(100):
        start, end = draw_way(rng)
        sign = int(rng.choice([-1, 1]))
        g = draw_profile(rng, start, end, monotone=sign)
        q, first, step = draw_exponent(rng), rng.uniform(1e-6, 0.5), rng.uniform(0.01, 0.24)
        depths = []
        for share in first + step * np.arange(3):
            history = draw_history(rng, q, 1.0, share * g.resistance(end))
            depths += grow(g, history, [history.end])
        growth = np.diff(depths)
        assert sign * (growth[1] - growth[0]) >= -1e-7 * depths[-1]


def test_shape_needs_the_exponent():
    """A constant growth function and q = 1 give a straight line. Three tests at falling creep power
    lie on a concave curve if their growth loads are taken with q = 0.85, so the exponent has to be
    known before the shape of measured depths excludes a growth function."""
    g = DepthProfile(1.0, [], [lambda x: 1.0 + 0 * x])
    powers, loads = np.array([100.0, 10.0, 1.0]), np.array([1.0, 2.0, 3.0])
    ends = loads / powers
    depths = [
        grow(g, PowerHistory([0.0, t], [(p, 1.0, 0.0)], 1.0), [t])[0]
        for p, t in zip(powers, ends, strict=True)
    ]
    assert np.diff(depths) / np.diff(loads) == pytest.approx([1, 1])
    slopes = np.diff(depths) / np.diff(powers**0.85 * ends)
    assert slopes[1] < 0.6 * slopes[0]


def test_shape_needs_a_shallow_start():
    """A single crack in uniform material, with the driving length in proportion to the depth, fits
    the 14 published depths of the 0.14 mm layers about as well as a straight line if it starts at
    0.13 mm. From 0.02 mm it misses them by four times as much. So the straight line excludes such
    a crack only if the cracks began far shallower."""
    data, q = comparison.tests(), 0.85
    work = (data.stress * data.strain)[data.thick]
    load = work**q * data.hours[data.thick] ** (1 - q)
    load, depth = load / load.max(), data.deepest[data.thick]

    def misfit(start):
        def miss(rate):
            return (start ** (1 - q) + rate * load) ** (1 / (1 - q)) - depth

        return 2 * least_squares(miss, 0.1, bounds=(0, np.inf)).cost

    line = np.sum((np.polyval(np.polyfit(load, depth, 1), load) - depth) ** 2)
    assert misfit(0.126) < 1.15 * line
    assert misfit(0.02) > 16 * line


def test_shape_does_not_exclude_a_layer_alone():
    """At the edge of a brittle layer the growth function falls, so the proposition says nothing
    about one crack that starts at 0.02 mm in a layer on ductile metal. If the ductility of the bulk
    is free, its depths scatter no more about the 23 published ones than with neighbours as well.
    With the measured ductility they do. So sizes exclude it, by the constants of the growth law."""
    data = comparison.tests()

    def scatter(spacing, bulk):
        return comparison.against(comparison.predict(data, spacing, bulk=bulk), data.deepest)

    alone, together = scatter(math.inf, 1.3), scatter(10 / 24, comparison.BULK_DUCTILITY)
    assert alone["mean"] == pytest.approx(1, abs=0.05)
    assert alone["scatter"] < together["scatter"]
    assert scatter(math.inf, comparison.BULK_DUCTILITY)["scatter"] > 1.3 * together["scatter"]


def test_ductility_and_time():
    """At a steady stress, twice the ductility means twice the time to a depth in steady creep. In
    primary creep, where the strain goes as a power of time below one, it means more."""
    rng = np.random.default_rng(607)
    for _ in range(20):
        start, end = draw_way(rng)
        g = draw_profile(rng, start, end)
        half, q = combined(lambda x: x / 2, g), rng.uniform(0.1, 1)
        for power in (1.0, rng.uniform(0.2, 0.8)):
            history = PowerHistory([0.0, 2.0], [(1.0, 0.0, power - 1)], q)
            history = history.scaled(rng.uniform(0.1, 0.9) * g.resistance(end))
            first, second = grow(g, history, [1.0])[0], grow(half, history, [2.0])[0]
            if power == 1:
                assert g.resistance(second) == pytest.approx(g.resistance(first), rel=1e-6)
            else:
                assert g.resistance(second) < g.resistance(first) * (1 - 1e-3)


def passing_case(rng):
    """g >= m from a_0 to b, a third of the cases with g = m, and any g beyond b."""
    start, end = draw_way(rng)
    least, extra = 10.0 ** rng.uniform(-3, 3), rng.choice([0.0, 1.0, 1.0])
    inside = combined(lambda x: least * (1 + extra * x), draw_profile(rng, start, end))
    beyond = least * 10.0 ** rng.uniform(-2, 2)
    g = DepthProfile(start, [*inside.steps, end], [*inside.functions, lambda _: beyond])
    load = (end - start) / least * (1 + 10.0 ** rng.uniform(-4, 0))
    history = draw_history(rng, draw_exponent(rng), 1.0, load)
    assert grow(g, history, [history.end])[0] > end


def arrested_case(rng):
    """g = beta (b - x) times a stepped factor of at most 1, a third of the cases with 1. The
    variable is y = 1 - ln(u / u_0) with the distance left u = b - a, so dot(y) = g / u p^q."""
    start, end = draw_way(rng)
    beta, extra = 10.0 ** rng.uniform(-3, 3), rng.choice([0.0, 1.0, 1.0])
    other = draw_profile(rng, start, end)
    load = 10.0 ** rng.uniform(-2, math.log10(300)) / beta
    history = draw_history(rng, draw_exponent(rng), 1.0, load)

    def rate(y, _, x):
        return beta / (1 + extra * other(end - (end - start) * math.exp(1 - y))) * x

    times = draw_times(rng, history)
    for t, y in zip(times, march([rate], [], 1.0, history, times), strict=True):
        left = (end - start) * math.exp(1 - y)
        assert left > 0
        assert left >= (end - start) * math.exp(-beta * history.load(t)) * (1 - 1e-6)


def test_arrest():
    """First case: draws growth functions of at least m up to b, and loads just above (b - a_0) / m
    or more. Second case: draws growth functions of at most beta (b - x) with steps, and loads up
    to 300 / beta."""
    rng = np.random.default_rng(605)
    for _ in range(80):
        passing_case(rng)
        arrested_case(rng)


def test_any_law():
    """Draws dwells with 1 to 300 pieces of creep rate, from zero to spikes, any positive E, Z and
    T, and q in (0, 1]. The stress falls to any value down to zero. Dwells of constant creep power
    that use the whole stress are among them, where the bound is met."""
    rng = np.random.default_rng(606)
    closest = 0.0
    for case in range(4000):
        young, follow = 10.0 ** rng.uniform(3, 6), 10.0 ** rng.uniform(-1, 2)
        stress, length = 10.0 ** rng.uniform(-1, 3), 10.0 ** rng.uniform(-3, 6)
        q = 1.0 if rng.random() < 0.1 else 1 - rng.uniform(0, 1)
        if case % 10 == 0:
            # sigma^2 falls in a straight line to zero: the creep power is constant
            ends, spans = stress * np.sqrt(np.linspace(1, 0, 20001)), np.full(20000, length / 20000)
        else:
            count = rng.integers(1, 301)
            times = np.sort(rng.uniform(0, 1, count - 1)) ** rng.choice([1, rng.uniform(1, 20)])
            spans = np.diff([0.0, *times, 1.0]) * length
            rates = 10.0 ** rng.uniform(-rng.uniform(0, 8), 0, count) * (rng.random(count) > 0.3)
            fall = np.cumsum([0.0, *(rates * spans)])
            used = 1.0 if rng.random() < 0.3 else rng.uniform(0, 1)
            ends = stress * (1 - used * fall / (fall[-1] or 1.0))
        # within a piece the stress falls in a straight line, so (sigma rate)^q is integrated
        drops = -np.diff(ends)
        on = (drops > 0) & (spans > 0)
        rates = drops[on] * follow / young / spans[on]
        powers = -np.diff(ends ** (q + 1))[on] / ((q + 1) * drops[on])
        load = np.sum(rates**q * powers * spans[on])
        bound = (follow * stress**2 / (2 * young)) ** q * length ** (1 - q)
        assert load <= bound * (1 + 1e-6)
        closest = max(closest, load / bound)
    assert closest > 0.999


def test_any_law_from_an_infinite_rate():
    """Draws dwells in which the stress falls as a power below one of the time, as in primary
    creep, so that the creep rate is infinite at the start and its integral finite. With s = the
    time to this power the integrand has no pole."""
    rng = np.random.default_rng(608)
    for _ in range(400):
        young, follow = 10.0 ** rng.uniform(3, 6), 10.0 ** rng.uniform(-1, 2)
        stress, length = 10.0 ** rng.uniform(-1, 3), 10.0 ** rng.uniform(-3, 6)
        q, m, used = 1 - rng.uniform(0, 1), rng.uniform(0.02, 1), rng.uniform(0, 1)
        # sigma = stress (1 - used s), s = (t / length)^m, rate = Z / E stress used ds/dt
        shape, _ = quad(
            lambda s, u=used, q=q, k=(1 / m - 1) * (1 - q): (1 - u * s) ** q * s**k, 0, 1
        )
        scale = (stress**2 * follow / young * used * m) ** q * length ** (1 - q) / m
        bound = (follow * stress**2 / (2 * young)) ** q * length ** (1 - q)
        assert scale * shape <= bound * (1 + 1e-6)


def test_any_law_needs_an_exponent_up_to_one():
    """For q = 2 the growth load of a dwell with Norton creep increases without limit with the creep
    coefficient, so the bound without a creep law holds only for q up to one."""
    young, stress, length, n, q = 150e3, 300.0, 1000.0, 5.0, 2.0
    bound = (stress**2 / (2 * young)) ** q * length ** (1 - q)
    over = [
        norton_load(stress, young, 1.0, length, n, q, coefficient)[1] / bound
        for coefficient in (1e-16, 1e-14, 1e-12)
    ]
    assert over[0] > 10
    assert over[1] > 50 * over[0]
    assert over[2] > 50 * over[1]


def test_any_law_needs_a_dwell_without_a_primary_load():
    """A dwell from 300 MPa with a primary stress of 200 MPa, the modulus and the secondary creep of
    the paper and Z = 1. The stress relaxes by the creep rate in excess of that at the primary
    stress. It stays above 200 MPa, so the growth load is at least that of a steady 200 MPa, which
    increases in proportion to time and exceeds the bound. The same dwell without the primary stress
    is below the bound."""
    young, start, n, coefficient, q = 185e3, 300.0, 8.2, 5.28e-26, 0.85

    def over_bound(primary, length):
        def rates(y, state):
            time, creep = math.exp(y), coefficient * state[0] ** n
            fall = young * (creep - coefficient * primary**n)
            return [-fall * time, (state[0] * creep) ** q * time]

        span = (math.log(1e-6), math.log(length))
        found = solve_ivp(rates, span, [start, 0.0], method="LSODA", rtol=1e-9, atol=1e-13)
        bound = (start**2 / (2 * young)) ** q * length ** (1 - q)
        steady = (coefficient * primary ** (n + 1)) ** q * length
        assert found.y[0, -1] >= primary * (1 - 1e-6)
        assert found.y[1, -1] >= steady * (1 - 1e-6)
        return found.y[1, -1] / bound, steady / bound

    assert over_bound(0.0, 1e4)[0] < 1
    whole, steady = over_bound(200.0, 1e4)
    assert steady > 2.5
    assert whole == pytest.approx(3.0, abs=0.05)
    assert over_bound(200.0, 1e5)[0] > 5 * whole
