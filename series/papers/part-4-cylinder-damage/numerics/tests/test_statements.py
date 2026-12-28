"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion."""

import itertools
import math
from collections.abc import Callable, Sequence
from dataclasses import dataclass

import numpy as np
import pytest
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

SQRT3 = math.sqrt(3.0)
CASES = 40
Strength = Callable[[float], float]


# ---------------------------------------------------------------- the equations of Section 2


def von_mises(radial: float, hoop: float, axial: float) -> float:
    """The von Mises stress of three principal stresses."""
    return math.sqrt(((radial - hoop) ** 2 + (hoop - axial) ** 2 + (axial - radial) ** 2) / 2)


def equivalent_rate(radial: float, hoop: float, axial: float) -> float:
    """The equivalent strain rate of three principal rates that sum to zero."""
    return math.sqrt(2 * (radial**2 + hoop**2 + axial**2) / 3)


@dataclass
class Wall:
    """A wall of rings from `edges[0]` = a to `edges[-1]` = b, each with a strength of its own."""

    edges: Sequence[float]
    strengths: Sequence[Strength]
    exponent: float
    pressure: float

    def ring(self, radius: float) -> int:
        """The ring that holds a radius; an interface belongs to the ring outside it."""
        last = len(self.strengths) - 1
        return min(int(np.searchsorted(self.edges, radius, side="right")) - 1, last)

    def strength(self, radius: float) -> float:
        return self.strengths[self.ring(radius)](radius)

    def integral(self) -> float:
        """W as printed, by quadrature ring by ring."""
        power = -1 - 2 / self.exponent
        rings = zip(self.edges[:-1], self.edges[1:], self.strengths, strict=True)
        return sum(
            quad(lambda s, k=k: k(s) * s**power, low, high, epsabs=0, epsrel=1e-11, limit=200)[0]
            for low, high, k in rings
        )


@dataclass
class State:
    """The steady state at one radius: velocity, creep rates and stresses."""

    radius: float
    velocity: float
    rates: tuple[float, float, float]
    stresses: tuple[float, float, float]

    @property
    def rate(self) -> float:
        return equivalent_rate(*self.rates)

    @property
    def equivalent(self) -> float:
        return von_mises(*self.stresses)

    @property
    def triaxiality(self) -> float:
        return sum(self.stresses) / 3 / self.equivalent


def at_radius(strength: float, exponent: float, radius: float, velocity: float, radial: float):
    """The state at a radius, from the velocity and the radial stress there: no axial creep, no
    change of volume, Norton's law and the flow rule turned round."""
    hoop_rate, axial_rate = velocity / radius, 0.0
    rates = (-hoop_rate - axial_rate, hoop_rate, axial_rate)
    rate = equivalent_rate(*rates)
    stress = strength * rate ** (1 / exponent)
    deviator = [2 / 3 * stress / rate * component for component in rates]
    stresses = tuple(radial + component - deviator[0] for component in deviator)
    return State(radius, velocity, rates, stresses)


def shoot(wall: Wall, log_velocity: float, radii: Sequence[float]) -> list[State]:
    """Integrates compatibility and equilibrium inwards from the free surface, in log r."""
    n, outer = wall.exponent, wall.edges[-1]
    velocity = math.exp(log_velocity)
    surface = at_radius(wall.strengths[-1](outer), n, outer, velocity, 0.0)
    values, states = np.array([velocity, 0.0]), []
    for j in reversed(range(len(wall.strengths))):
        low, high = wall.edges[j], wall.edges[j + 1]

        def slope(log_radius, y, strength=wall.strengths[j], low=low, high=high):
            radius = min(max(math.exp(log_radius), low), high)
            state = at_radius(strength(radius), n, radius, y[0], y[1])
            return [radius * state.rates[0], state.stresses[1] - state.stresses[0]]

        stations = [r for r in radii if wall.ring(r) == j]
        solution = solve_ivp(
            slope,
            (math.log(high), math.log(low)),
            values,
            method="DOP853",
            max_step=math.log(high / low) / 8,
            rtol=1e-11,
            atol=[1e-13 * velocity, 1e-13 * surface.equivalent],
            dense_output=True,
        )
        assert solution.success
        for r in stations:
            y = solution.sol(math.log(r))
            states.append(at_radius(wall.strengths[j](r), n, r, y[0], y[1]))
        values = solution.y[:, -1]
    return [*states, State(wall.edges[0], values[0], (0, 0, 0), (values[1], 0, 0))]


def steady_state(wall: Wall, radii: Sequence[float]) -> list[State]:
    """The steady state at the given radii, which rise. It solves the equations of Section 2 by
    shooting for the velocity of the outer surface, and uses none of the printed results."""

    def misfit(log_velocity: float) -> float:
        return math.log(-shoot(wall, log_velocity, [])[-1].stresses[0] / wall.pressure)

    x0, x1 = 0.0, 1.0
    y0, y1 = misfit(x0), misfit(x1)
    for _ in range(30):
        x0, x1 = x1, x1 - y1 * (x1 - x0) / (y1 - y0)
        y0, y1 = y1, misfit(x1)
        if abs(y1) < 1e-12 or x0 == x1:
            break
    assert abs(y1) < 1e-10
    return sorted(shoot(wall, x1, radii)[:-1], key=lambda state: state.radius)


# ---------------------------------------------------------------- draws


def spread(rng: np.random.Generator, low: float, high: float) -> float:
    """A number spread evenly over the decades from `low` to `high`."""
    return float(math.exp(rng.uniform(math.log(low), math.log(high))))


def draw_edges(rng: np.random.Generator, rings: int) -> list[float]:
    """Radii of the interfaces: a bore of any size, a wall from very thin to very thick."""
    inner, ratio = spread(rng, 0.1, 100), 1 + spread(rng, 1e-3, 15)
    cuts = np.sort(rng.uniform(0.02, 0.98, rings - 1))
    return [inner, *(inner * (1 + (ratio - 1) * cut) for cut in cuts), inner * ratio]


def uniform_strength(value: float) -> Strength:
    return lambda radius: value


def draw_strength(rng: np.random.Generator, low: float, high: float) -> Strength:
    """A positive continuous strength that may rise, fall and turn within its ring."""
    level, slope = spread(rng, 0.1, 10), rng.uniform(-2, 2)
    wave, turns, phase = rng.uniform(0, 1), rng.uniform(0, 9), rng.uniform(0, 6)

    def strength(radius: float) -> float:
        t = (radius - low) / (high - low)
        return level * math.exp(slope * t + wave * math.sin(turns * t + phase))

    return strength


def draw_wall(rng: np.random.Generator) -> Wall:
    """Any wall of Section 2: a strength that varies in any way, with jumps, any n and P."""
    edges = draw_edges(rng, int(rng.integers(1, 6)))
    strengths = [draw_strength(rng, *pair) for pair in itertools.pairwise(edges)]
    return Wall(edges, strengths, spread(rng, 0.3, 40), spread(rng, 0.01, 10))


def draw_rings(rng: np.random.Generator) -> tuple[Wall, list[float]]:
    """A wall of uniform rings, with the strength of each."""
    edges = draw_edges(rng, int(rng.integers(2, 8)))
    values = [spread(rng, 0.1, 10) for _ in edges[1:]]
    strengths = [uniform_strength(value) for value in values]
    return Wall(edges, strengths, spread(rng, 0.3, 40), spread(rng, 0.01, 10)), values


def draw_radii(rng: np.random.Generator, wall: Wall, count: int = 6) -> list[float]:
    """Radii in the wall, with the bore and the outer surface."""
    a, b = wall.edges[0], wall.edges[-1]
    return [a, *(float(r) for r in np.sort(rng.uniform(a, b, count))), b]


def close(value: float) -> object:
    return pytest.approx(value, rel=2e-7, abs=1e-300)


# ---------------------------------------------------------------- the statements


def creep_law(name: str, strength: float, exponent: float) -> Callable[[float], float]:
    """A creep rate that follows the von Mises stress."""
    laws = {
        "norton": lambda s: (s / strength) ** exponent,
        "sinh": lambda s: math.sinh(min(s / strength, 50.0)) ** exponent,
        "two powers": lambda s: s / strength + (s / strength) ** exponent,
        "threshold": lambda s: max(s / strength - 1, 0.0) ** exponent,
    }
    return laws[name]


@pytest.mark.parametrize("name", ["norton", "sinh", "two powers", "threshold"])
def test_closed_ends(name):
    """Draws radial stresses in equilibrium between -P and zero, with a jump of the hoop stress, and
    creep laws whose strength varies through the wall and whose kind, strength and exponent jump at
    an interface, and solves "no axial creep" for the axial stress. The wall creeps at every
    radius: the threshold is below any von Mises stress possible there."""
    rng = np.random.default_rng(401)
    nodes, weights = np.polynomial.legendre.leggauss(12)
    for _ in range(CASES):
        a, pressure = spread(rng, 0.1, 100), spread(rng, 0.01, 10)
        b = a * (1 + spread(rng, 1e-2, 15))
        kink, c, d, e = rng.uniform(0.1, 0.9), *rng.normal(0, 2, 3)
        beyond = str(rng.choice(["norton", "sinh", "two powers", "threshold"]))
        sides = [
            (*side, spread(rng, 0.1, 10), rng.uniform(-2, 2), spread(rng, 0.3, 10))
            for side in ((name, 0.0, kink), (beyond, kink, 1.0))
        ]

        def radial(t, c=c, d=d, e=e, kink=kink):
            return -(1 - t) + t * (1 - t) * (c + d * t + e * abs(t - kink))

        def radial_slope(t, c=c, d=d, e=e, kink=kink):
            inside = c + d * t + e * abs(t - kink)
            return 1 + (1 - 2 * t) * inside + t * (1 - t) * (d + e * math.copysign(1, t - kink))

        force = 0.0
        for kind, low, high, level, slope, exponent in sides:
            for node, weight in zip(nodes, weights, strict=True):
                t = (low + high) / 2 + node * (high - low) / 2
                r = a + t * (b - a)
                sr = pressure * radial(t)
                st = sr + r * pressure * radial_slope(t) / (b - a)
                strength = pressure * level * math.exp(slope * t)
                if kind == "threshold":
                    strength = min(strength, 0.9 * SQRT3 / 2 * abs(st - sr))
                law = creep_law(kind, strength, exponent)

                def axial_rate(sz, sr=sr, st=st, law=law):
                    equivalent = von_mises(sr, st, sz)
                    return 1.5 * law(equivalent) / equivalent * (sz - (sr + st + sz) / 3)

                size = abs(sr) + abs(st) + pressure
                sz = brentq(axial_rate, -3.1 * size, 2.7 * size, xtol=1e-13 * size, rtol=1e-14)
                assert sz == pytest.approx((sr + st) / 2, abs=1e-9 * size)
                force += 2 * math.pi * r * sz * weight * (high - low) / 2 * (b - a)
        assert force == pytest.approx(math.pi * a**2 * pressure, rel=1e-6)


def test_closed_ends_needs_creep_at_every_radius():
    """Lame's elastic stresses of a tube in plane strain, below the threshold of its creep law.
    Nothing creeps, so there is no axial creep, and both conclusions are false."""
    a, b, pressure, poisson = 1.0, 2.0, 1.0, 0.3
    law = creep_law("threshold", 5.0, 3.0)
    level = pressure * a**2 / (b**2 - a**2)
    axial = 2 * poisson * level
    for r in np.linspace(a, b, 9):
        radial, hoop = level * (1 - (b / r) ** 2), level * (1 + (b / r) ** 2)
        assert law(von_mises(radial, hoop, axial)) == 0
        assert abs(axial - (radial + hoop) / 2) > 0.1 * pressure
    force = math.pi * (b**2 - a**2) * axial
    assert force < 0.7 * math.pi * a**2 * pressure


def test_surface_strain():
    """Draws walls of any strength, thickness, exponent and pressure, and at each depth any
    ductility and factor; the damage of the depth is run to one at the steady rate."""
    rng = np.random.default_rng(402)
    for _ in range(CASES):
        wall = draw_wall(rng)
        b = wall.edges[-1]
        states = steady_state(wall, draw_radii(rng, wall))
        surface = states[-1]
        hoop = surface.velocity / b
        for state in states:
            r = state.radius
            assert r * state.velocity == close(b * surface.velocity)
            assert state.rate == close(2 / SQRT3 * (b / r) ** 2 * hoop)
            ductility, factor, depth = spread(rng, 1e-4, 1), spread(rng, 0.1, 10), b - r
            time = factor * ductility / state.rate
            strain = SQRT3 / 2 * ((b - depth) / b) ** 2 * factor * ductility
            assert time * hoop == close(strain)


def test_steady():
    """Draws walls of any strength and walls of uniform rings, for any thickness, exponent and
    pressure, and solves the equations of Section 2 for them."""
    rng = np.random.default_rng(403)
    for case in range(2 * CASES):
        wall, values = draw_rings(rng) if case % 2 else (draw_wall(rng), None)
        n, pressure, whole = wall.exponent, wall.pressure, wall.integral()
        states = steady_state(wall, draw_radii(rng, wall))
        for state in states:
            r = state.radius
            stress = SQRT3 / 2 * pressure * wall.strength(r) * r ** (-2 / n) / whole
            assert state.equivalent == close(stress)
            assert state.rate == close((SQRT3 * pressure / (2 * whole)) ** n / r**2)
        if values is None:
            continue
        pairs = itertools.pairwise(wall.edges)
        shares = [n * (low ** (-2 / n) - high ** (-2 / n)) / 2 for low, high in pairs]
        assert whole == close(sum(w * k for w, k in zip(shares, values, strict=True)))
        for one in states:
            for two in states:
                first, second = wall.ring(one.radius), wall.ring(two.radius)
                if first == second and one.radius < two.radius:
                    assert one.equivalent > two.equivalent
                if values[first] > values[second]:
                    reduced = [s.equivalent * s.radius ** (2 / n) for s in (one, two)]
                    assert reduced[0] > reduced[1]


def test_steady_stronger_ring_below_the_bore():
    """One thick wall in which the outer, stronger ring has less von Mises stress than the bore."""
    wall = Wall([1.0, 2.0, 3.0], [uniform_strength(1.0), uniform_strength(1.2)], 5.0, 1.0)
    bore, ring = steady_state(wall, [1.0, 2.5])
    assert ring.equivalent < bore.equivalent


def test_uniform():
    """Draws walls of uniform rings and a layer of the rings from any interface or the bore to the
    outer surface, and solves the wall with the rings and with the one layer."""
    rng = np.random.default_rng(404)
    for _ in range(CASES):
        wall, values = draw_rings(rng)
        n, count = wall.exponent, len(values)
        first = int(rng.integers(0, count))
        inside = range(first, count)
        pairs = list(itertools.pairwise(wall.edges))
        shares = [n * (low ** (-2 / n) - high ** (-2 / n)) / 2 for low, high in pairs]
        mean = sum(shares[j] * values[j] for j in inside) / sum(shares[j] for j in inside)
        edges = [*wall.edges[: first + 1], wall.edges[-1]]
        merged = [*values[:first], mean]
        single = Wall(edges, [uniform_strength(k) for k in merged], n, wall.pressure)
        radii = draw_radii(rng, wall)
        for ringed, plain in zip(
            steady_state(wall, radii), steady_state(single, radii), strict=True
        ):
            assert ringed.rates[:2] == pytest.approx(plain.rates[:2], rel=2e-7, abs=0)
            j = wall.ring(ringed.radius)
            if j in inside:
                assert ringed.equivalent == close(values[j] / mean * plain.equivalent)
            else:
                size = 1e-7 * (wall.pressure + plain.equivalent)
                assert ringed.stresses == pytest.approx(plain.stresses, rel=1e-7, abs=size)


def test_uniform_needs_the_steady_state():
    """Just after elastic loading both walls have the stresses of Lame, for any strengths. The creep
    rate in each ring of the layer then differs from that in the uniform layer, and the von Mises
    stress does not follow the strength."""
    (a, middle, b), start, n, pressure = (8.0, 9.5, 10.0), 9.0, 5.0, 1.0
    values = [1.0, 2.0]
    edges = [start, middle, b]
    shares = [n * (x ** (-2 / n) - y ** (-2 / n)) / 2 for x, y in itertools.pairwise(edges)]
    mean = sum(w * k for w, k in zip(shares, values, strict=True)) / sum(shares)
    level = pressure * a**2 / (b**2 - a**2)
    for r, strength in ((9.25, values[0]), (9.75, values[1])):
        stress = von_mises(level * (1 - (b / r) ** 2), level * (1 + (b / r) ** 2), level)
        ringed, plain = (stress / strength) ** n, (stress / mean) ** n
        assert abs(math.log(ringed / plain)) > 1
        assert abs(strength / mean - 1) > 0.3


def spindler(p: float, q: float, first: float, mean: float) -> float:
    """Spindler's factor from the first principal and the mean stress over the von Mises stress."""
    return math.exp(p * (1 - first) + q * (1 / 2 - 3 * mean / 2))


def appendix_a(exponent: float) -> dict[str, Callable[[float], float]]:
    """The other factors of Appendix A as functions of the triaxiality, for a creep exponent."""
    k = (exponent - 1 / 2) / (exponent + 1 / 2)
    return {
        "Cocks and Ashby": lambda t: math.sinh(2 * k / 3) / math.sinh(2 * k * t),
        "Manjoine, first form": lambda t: 1 / (3 * t),
        "Manjoine, second form": lambda t: 2 ** (1 - 3 * t),
        "Wen and Tu": lambda t: math.exp(2 * k / 3 - 2 * k * t),
        "Rice and Tracey": lambda t: math.exp(1 / 2 - 3 * t / 2),
        "Kim et al.": lambda t: 1.609 * math.exp(-3 * t / 2) + 0.162,
    }


def draw_constants(rng: np.random.Generator) -> tuple[float, float]:
    """Spindler's constants with p + 3 q / 2 >= 0, of either sign, with equality now and then."""
    p, q = rng.normal(0, 3, 2)
    if rng.random() < 0.1:
        return -1.5 * q, q
    return (p, q) if p + 1.5 * q >= 0 else (-p, -q)


def test_stress_state():
    """Draws stresses of any sign with the hoop above the radial stress and no axial creep, and
    walls of any strength in the steady state; the constants p and q have either sign. The other
    forms of Appendix A are tried for n above 1/2 and a positive triaxiality."""
    rng = np.random.default_rng(405)
    for _ in range(2000):
        radial = rng.choice([-1, 0, 1]) * spread(rng, 1e-3, 1e3)
        hoop = radial + spread(rng, 1e-2, 1e3)
        axial = brentq(lambda z, r=radial, h=hoop: z - (r + h + z) / 3, -1e4, 1e4, xtol=1e-14)
        equivalent = von_mises(radial, hoop, axial)
        ratio = radial / equivalent
        first, mean = max(radial, hoop, axial), (radial + hoop + axial) / 3
        assert first == hoop
        assert equivalent == pytest.approx(SQRT3 / 2 * (hoop - radial), rel=1e-9)
        assert mean / equivalent == pytest.approx(1 / SQRT3 + ratio, rel=1e-8, abs=1e-8)
        assert first / equivalent == pytest.approx(2 / SQRT3 + ratio, rel=1e-8, abs=1e-8)
        p, q = rng.normal(0, 3, 2) / (1 + abs(ratio))
        base = math.exp(-(2 / SQRT3 - 1) * p - (SQRT3 - 1) / 2 * q)
        printed = base * math.exp(-(p + 3 * q / 2) * ratio)
        assert spindler(p, q, first / equivalent, mean / equivalent) == pytest.approx(printed)
    for _ in range(200):
        low, high = np.sort([spread(rng, 1e-2, 20) for _ in range(2)])
        for form in appendix_a(0.5 + spread(rng, 1e-3, 100)).values():
            assert form(low) >= form(high)
        p, q = draw_constants(rng)
        low, high = np.sort(rng.normal(0, 3, 2))
        falls = math.log(spindler(p, q, low + 1 / SQRT3, low))
        assert falls >= math.log(spindler(p, q, high + 1 / SQRT3, high)) - 1e-10
    for _ in range(CASES):
        wall = draw_wall(rng)
        states = steady_state(wall, draw_radii(rng, wall))
        surface = states[-1]
        assert surface.stresses[0] == pytest.approx(0, abs=1e-12 * wall.pressure)
        p, q = draw_constants(rng)
        base = math.exp(-(2 / SQRT3 - 1) * p - (SQRT3 - 1) / 2 * q)
        step, height = rng.uniform(-3, 1 / SQRT3), rng.uniform(0, 3)

        def stairs(x, step=step, height=height):
            """A factor that falls by a jump."""
            return -height * (x > step)

        for state in states:
            assert state.stresses[1] > state.stresses[0]
            ratio, t = state.stresses[0] / state.equivalent, state.triaxiality
            assert ratio <= 1e-9
            assert t == pytest.approx(1 / SQRT3 + ratio, abs=1e-9 * (1 + abs(ratio)))
            exponent = p * (1 - state.stresses[1] / state.equivalent) + q * (1 / 2 - 3 * t / 2)
            assert exponent >= math.log(base) - 1e-8 * (1 + abs(ratio)) * (1 + abs(p) + abs(q))
            if state is surface:
                assert math.exp(exponent) == pytest.approx(base)
            for falling in (stairs, lambda x: math.atan(-x), lambda x: 1.0):
                assert falling(t) >= falling(1 / SQRT3 + 1e-9) - 1e-8
            if t > 0 and wall.exponent > 1 / 2:
                for form in appendix_a(wall.exponent).values():
                    assert form(t) >= form(1 / SQRT3) * (1 - 1e-8)


def test_stress_state_needs_an_exponent_above_one_half():
    """A uniform wall with n = 0.3: the factor of Wen and Tu is lower at the bore than outside."""
    wall = Wall([1.0, 2.0], [uniform_strength(1.0)], 0.3, 1.0)
    bore, surface = (state.triaxiality for state in steady_state(wall, [1.0, 2.0]))
    factor = appendix_a(0.3)["Wen and Tu"]
    assert 0 < bore < surface
    assert factor(bore) < 0.95 * factor(surface)


def rising_strength(level: float, rise: float, power: float, low: float, high: float) -> Strength:
    """A continuous strength that rises from `level` by the factor 1 + `rise` through its ring."""
    return lambda radius: level * (1 + rise * max((radius - low) / (high - low), 0.0) ** power)


@pytest.mark.parametrize("kind", ["does not fall", "uniform", "greater"])
def test_layer_triaxiality(kind):
    """Draws walls of any strength inside the radius r, and from r to the surface a strength that
    does not fall (flat parts, rises and jumps), is uniform, or is greater everywhere beyond r. For
    r = b both sides are zero. Closer to b than 1/1000 of the wall "without equality" is too small
    a difference for the solver, and is not checked."""
    rng = np.random.default_rng(406)
    for _ in range(CASES):
        wall = draw_wall(rng)
        count = len(wall.strengths)
        first = int(rng.integers(0, count))
        strengths, level = list(wall.strengths[:first]), spread(rng, 0.1, 10)
        for j in range(first, count):
            low, high = wall.edges[j], wall.edges[j + 1]
            flat = kind == "uniform" or (kind == "does not fall" and rng.random() < 0.4)
            rise = 0.0 if flat else spread(rng, 1e-2, 5)
            strengths.append(rising_strength(level, rise, spread(rng, 0.3, 3), low, high))
            level *= 1 + rise
            if kind != "uniform" and rng.random() < 0.5:
                level *= 1 + spread(rng, 1e-2, 5)
        wall = Wall(wall.edges, strengths, wall.exponent, wall.pressure)
        n, b = wall.exponent, wall.edges[-1]
        inner = float(wall.edges[first])
        radii = [inner, *(float(r) for r in np.sort(rng.uniform(inner, b, 6))), b]
        for state in steady_state(wall, radii):
            ratio = state.stresses[0] / state.equivalent
            bound = -n / SQRT3 * -math.expm1(2 / n * math.log(state.radius / b))
            slack = 1e-8 * abs(bound) + 1e-12
            assert ratio <= bound + slack
            if kind == "uniform":
                assert ratio == pytest.approx(bound, rel=1e-7, abs=1e-11)
            if kind == "greater" and state.radius < b - 1e-3 * (b - wall.edges[0]):
                assert ratio < bound - slack
            if state.radius == b:
                assert ratio == bound == 0


def test_surface_damage():
    """Draws a tube of any strength and the same tube with a layer of any strength, stronger or
    weaker, and any f above zero; the factor is Spindler's with constants of either sign, and in
    turn each other form of Appendix A."""
    rng = np.random.default_rng(407)
    for _ in range(CASES):
        plain = draw_wall(rng)
        n, b = plain.exponent, plain.edges[-1]
        start = float(rng.uniform(plain.edges[-2], b))
        layer = draw_strength(rng, start, b)
        edges = [*plain.edges[:-1], start, b]
        layered = Wall(edges, [*plain.strengths, layer], n, plain.pressure)
        f, ductility, damage = spread(rng, 0.1, 10), spread(rng, 1e-4, 1), spread(rng, 1e-2, 2)
        p, q = rng.normal(0, 3, 2)
        times = []
        for wall, uniaxial in ((layered, ductility), (plain, f * ductility)):
            state = steady_state(wall, [b])[-1]
            first = max(state.stresses) / state.equivalent
            factors = [spindler(p, q, first, state.triaxiality)]
            factors += [form(state.triaxiality) for form in appendix_a(n).values()]
            times.append([damage * uniaxial * factor / state.rate for factor in factors])
        printed = (layered.integral() / plain.integral()) ** n / f
        for with_layer, without in zip(*times, strict=True):
            assert with_layer / without == close(printed)


def test_surface_damage_needs_the_surface():
    """Below the surface of a layer that hardens outwards the damage rate falls by more than the
    creep rate, because the triaxiality there is lower and Spindler's factor higher."""
    n, inner, start, outer = 9.82, 6.0, 8.5, 9.0
    bulk, layer = uniform_strength(1.0), rising_strength(1.0, 1.3, 1.0, start, outer)
    plain = Wall([inner, outer], [bulk], n, 1.0)
    layered = Wall([inner, start, outer], [bulk, layer], n, 1.0)
    factors, rates = [], []
    for wall in (plain, layered):
        (state,) = steady_state(wall, [start])
        first = max(state.stresses) / state.equivalent
        factors.append(spindler(2.38, 1.04, first, state.triaxiality))
        rates.append(state.rate)
    assert rates[0] / rates[1] == close((layered.integral() / plain.integral()) ** n)
    assert factors[1] > 1.1 * factors[0]
