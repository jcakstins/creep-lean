"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion."""

from dataclasses import dataclass

import numpy as np
import pytest
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

CLOSE = 1e-6  # share of the largest strain of a case that the integration may be wrong by


def log_uniform(rng, low, high, size=None):
    return 10.0 ** rng.uniform(np.log10(low), np.log10(high), size)


def shares(rng, count):
    """Shares of a section, some of them very small."""
    parts = log_uniform(rng, 1e-3, 1.0, count)
    return parts / parts.sum()


def rate_of(kind, exponent, x):
    """A non-decreasing creep law at the stress `x`, in units of the stress scale of the slice."""
    size, sign = np.abs(x), np.sign(x)
    return np.select(
        [kind == "norton", kind == "sinh", kind == "threshold"],
        [
            sign * size**exponent,
            np.sinh(np.clip(x, -50.0, 50.0)),
            sign * np.maximum(size - 1.0, 0.0) ** exponent,
        ],
    )


def stress_at(rng, kind, exponent, rate):
    """A stress at which the law gives `rate`: any stress below the threshold for the rate zero."""
    size, sign = abs(rate), np.sign(rate)
    below = rng.uniform(-1.0, 1.0, len(kind))
    beyond = sign * (1.0 + size ** (1.0 / exponent)) if rate else below
    return np.select(
        [kind == "norton", kind == "sinh", kind == "threshold"],
        [sign * size ** (1.0 / exponent), np.arcsinh(rate), beyond],
    )


@dataclass
class Dwell:
    """Slices under a held load, followed through a dwell. The second axis of `stress` and `creep`
    is time; `strain` is the total strain."""

    modulus: np.ndarray
    steady: np.ndarray  # the steady-state stresses
    stress: np.ndarray
    creep: np.ndarray
    strain: np.ndarray

    @property
    def gained(self):
        return self.strain - self.strain[0]

    @property
    def start(self):
        """The elastic over-strains at the start."""
        return (self.stress[:, 0] - self.steady) / self.modulus

    @property
    def spread(self):
        return self.start.max() - self.start.min()

    @property
    def tolerance(self):
        return CLOSE * (self.spread + np.abs(self.creep).max() + np.abs(self.gained).max())


def dwell(rng):
    """Two to six slices with moduli, shares and creep laws of their own, in tension, compression
    or without load, from any balanced start stresses, over a short or a long dwell. The equations
    are integrated as printed: the creep strains are the unknowns, and the total strain follows from
    the load."""
    count = rng.integers(2, 7)
    phi = shares(rng, count)
    modulus = log_uniform(rng, 1.0, 100.0) * log_uniform(rng, 0.3, 3.0, count)
    scale = log_uniform(rng, 0.2, 5.0, count)
    kind = rng.choice(["norton", "sinh", "threshold"], count)
    exponent = rng.uniform(1.0, 10.0, count)
    speed = rng.choice([1.0, 1.0, 1.0, 1.0, -1.0, 0.0]) * log_uniform(rng, 0.01, 10.0)
    steady = scale * stress_at(rng, kind, exponent, speed)

    push = rng.normal(size=count) * scale
    push -= phi @ push
    push *= log_uniform(rng, 0.1, 5.0) / np.abs(push / scale).max()
    start = steady + push
    load = phi @ steady
    other = rng.normal() / modulus.mean() - start / modulus  # the strains m_i that give this start
    stiffness = phi * modulus

    def strain(creep):
        return (load + stiffness @ (creep.T + other).T) / stiffness.sum()

    def stress(creep):
        return ((strain(creep) - creep.T - other) * modulus).T

    spread = np.ptp(push / modulus)
    end = log_uniform(rng, 1.0, 100.0) * spread / (abs(speed) or 1.0)
    solved = solve_ivp(
        lambda _, creep: rate_of(kind, exponent, stress(creep) / scale),
        (0.0, end),
        np.zeros(count),
        "LSODA",
        t_eval=[0.0, *np.geomspace(1e-7 * end, end, 300)],
        rtol=1e-9,
        atol=1e-10 * spread,
    )
    assert solved.success
    other = other[:, None]
    total = (load + stiffness @ (solved.y + other)) / stiffness.sum()
    return Dwell(modulus, steady, (total - solved.y - other) * modulus[:, None], solved.y, total)


@pytest.fixture(scope="module")
def dwells():
    rng = np.random.default_rng(301)
    return [dwell(rng) for _ in range(150)]


def test_slice_strain(dwells):
    """150 dwells of 2 to 6 slices with unequal moduli, Norton, sinh and threshold creep, start
    strains of any sign, in tension, compression and without load, at 300 instants each."""
    for case in dwells:
        shed = (case.stress - case.stress[:, :1]) / case.modulus[:, None]
        assert np.abs(case.creep - (case.gained - shed)).max() <= case.tolerance


def test_measured(dwells):
    """The same 150 dwells: every slice at every instant."""
    closest = 0.0
    for case in dwells:
        beyond = case.creep - case.gained
        off = np.abs(beyond - case.start[:, None])
        assert off.max() <= case.spread + case.tolerance
        assert (
            np.abs(beyond).max(axis=1) <= np.abs(case.start) + case.spread + case.tolerance
        ).all()
        closest = max(closest, off.max() / case.spread)
    assert closest > 0.9, "some case comes close to the bound"


def test_order(dwells):
    """The same dwells, every pair of slices: the ductility of the one is what it has crept at an
    instant of the dwell, that of the other is less by twice the spread or by more."""
    rng = np.random.default_rng(303)
    reached = 0
    for case in dwells:
        for first, second in np.ndindex(len(case.modulus), len(case.modulus)):
            later = case.creep[second].max() * rng.choice([1.0, rng.uniform(0.0, 1.0)])
            earlier = (later - 2.0 * case.spread) * rng.choice([1.0, rng.uniform(0.0, 1.0)])
            if first == second or earlier <= 0.0:
                continue
            damage = case.creep[first] / earlier, case.creep[second] / later
            at = np.argmax(damage[1] >= 1.0 - 1e-12)
            assert damage[1][at] >= 1.0 - 1e-12
            assert damage[0][: at + 1].max() >= 1.0 - case.tolerance / earlier
            reached += 1
    assert reached > 200


def test_order_needs_twice_the_spread():
    """Four slices of one modulus with creep laws that do not fall: two of them, with a share of
    1/10000 each, part by 1.96 times the spread in the wrong order. So no factor below 1.96 would do
    in place of 2, and the bound of `measured` on the size is reached to 2 %."""
    phi = np.array([0.9898, 0.01, 1e-4, 1e-4])
    start = np.array([0.0, -1.0, -1.0, 0.0])
    start -= phi @ start  # over the steady state, in units in which the modulus is one
    steady = np.full(4, 2.0)

    def rates(_, creep):
        over = start - creep + phi @ creep
        held = np.clip(1.0 + 50.0 * over[2], 0.0, 1.0)
        return [1.0 + 2.0 * over[0], 1.0, held, 1.0 + 2000.0 * over[3]]

    solved = solve_ivp(rates, (0.0, 400.0), np.zeros(4), "LSODA", rtol=1e-9, atol=1e-10)
    gained = phi @ solved.y
    case = Dwell(np.ones(4), steady, (steady + start)[:, None], solved.y, gained)
    first, second = solved.y[2], solved.y[3]
    assert (np.diff(solved.y, axis=1) >= -1e-9).all()
    assert (second - first).max() == pytest.approx(1.96 * case.spread, rel=0.01)
    reached = np.abs(first - gained).max()
    assert reached > 0.97 * (abs(case.start[2]) + case.spread)


def test_bar_steady():
    """300 solid bars of 2 to 40 rings, in tension and compression. The creep law of each ring is
    its own (Norton with its own exponent, or sinh), so it varies or jumps with depth. The rates
    follow from the volume, the stresses from the flow rule and equilibrium at each radius."""
    rng = np.random.default_rng(304)
    for _ in range(300):
        rings = rng.integers(2, 41)
        radius = np.concatenate([[0.0], np.cumsum(log_uniform(rng, 0.01, 1.0, rings))])
        inner, outer = radius[:-1], radius[1:]
        axial = rng.choice([-1.0, 1.0]) * log_uniform(rng, 1e-3, 1e3)

        # Each ring keeps its volume, and nothing flows out of the axis.
        flow = np.zeros(rings + 1)
        for k in range(rings):
            gain = -0.5 * axial * (outer[k] ** 2 - inner[k] ** 2)
            flow[k + 1] = (inner[k] * flow[k] + gain) / outer[k]
        rate = np.array(
            [
                np.diff(flow) / np.diff(radius),
                (flow[1:] + flow[:-1]) / (outer + inner),
                np.full(rings, axial),
            ]
        )
        assert np.allclose(rate[0], rate[1], rtol=1e-9, atol=1e-9 * abs(axial))

        # The flow rule: the deviatoric stress is along the rate, its size from the creep law.
        speed = np.sqrt(2.0 / 3.0 * (rate**2).sum(axis=0))
        scale, exponent = log_uniform(rng, 0.1, 10.0, rings), rng.uniform(1.0, 15.0, rings)
        sinh = rng.random(rings) < 0.3
        size = scale * np.where(sinh, np.arcsinh(speed), speed ** (1.0 / exponent))
        deviator = 2.0 / 3.0 * size / speed * rate

        # Virtual work of a radial motion of each radius but the axis gives the mean stresses.
        middle, width = 0.5 * (inner + outer), outer - inner
        balance, force = np.zeros((rings, rings)), np.zeros(rings)
        for k in range(rings):
            for node, slope in ((k, -1.0 / width[k]), (k + 1, 1.0 / width[k])):
                if node == 0:
                    continue
                hoop = 0.5 / middle[k]
                area = middle[k] * width[k]
                balance[node - 1, k] += (slope + hoop) * area
                force[node - 1] -= (slope * deviator[0, k] + hoop * deviator[1, k]) * area
        stress = deviator + np.linalg.solve(balance, force)
        assert np.abs(stress[:2]).max() <= 1e-7 * np.abs(stress[2]).max()
        assert np.allclose(np.abs(stress[2]), size, rtol=1e-6)


def test_thin_layer():
    """1000 layers on a core with the same modulus and Poisson's ratio (-1 to 0.5), stresses of any
    sign and size. The equal axial and hoop strains are two equations for the hoop stress and the
    difference of the inelastic strains. Then one pair in which the layer has a tenth more modulus
    than its core: the printed stress is 5 MPa off, so the condition is needed."""
    rng = np.random.default_rng(305)

    def hoop_stress(axial, core, poisson, layer_modulus, core_modulus):
        equal_strains = [[-poisson / layer_modulus, 1.0], [1.0 / layer_modulus, -0.5]]
        difference = core / core_modulus - axial / layer_modulus
        return np.linalg.solve(equal_strains, [difference, -poisson * difference])[0]

    def printed(axial, core, poisson):
        return -(1.0 - 2.0 * poisson) * (axial - core) / (2.0 - poisson)

    for _ in range(1000):
        axial, core = rng.uniform(-500.0, 500.0, 2)
        poisson, modulus = rng.uniform(-1.0, 0.5), rng.uniform(100e3, 200e3)
        hoop = hoop_stress(axial, core, poisson, modulus, modulus)
        assert hoop == pytest.approx(printed(axial, core, poisson), abs=1e-6)
    assert np.isclose(printed(1.0, 0.0, 0.3), -4 / 17)
    unlike = hoop_stress(300.0, 200.0, 0.3, 1.1 * 146e3, 146e3)
    assert abs(unlike - printed(300.0, 200.0, 0.3)) > 4.0


def test_thin_layer_after_loading():
    """300 thin layers of 1.1 to 3 times the yield stress and the hardening of their core, loaded in
    tension with the von Mises flow rule until the core has flowed 0.05 to 3 %. The formula holds
    while the layer is elastic. It does not hold in any layer that has yielded: with these curves
    the hoop stress is smaller, and in a layer of twice the core's strength after 1 % a sixth."""
    rng = np.random.default_rng(308)
    count, steps, modulus, poisson = 300, 4000, 146e3, 0.3
    core_yield = np.append(rng.uniform(100.0, 250.0, count - 1), 170.0)
    hardening = np.append(log_uniform(rng, 300.0, 1e4, count - 1), 7000.0)
    times = np.append(rng.uniform(1.1, 3.0, count - 1), 2.0)
    flowed = np.append(log_uniform(rng, 5e-4, 0.03, count - 1), 0.01)

    stiffness = modulus / (1.0 - poisson**2) * np.array([[1.0, poisson], [poisson, 1.0]])
    stress, slip, core = np.zeros((2, count)), np.zeros(count), np.zeros(count)
    pushes = [(core_yield, 0.0), *[(hardening * flowed / steps, flowed / steps)] * steps]
    for rise, flow in pushes:
        core = core + rise
        strain = np.array([rise / modulus + flow, -poisson * rise / modulus - 0.5 * flow])
        trial = stress + stiffness @ strain
        size = np.sqrt(trial[0] ** 2 - trial[0] * trial[1] + trial[1] ** 2)
        normal = (trial - 0.5 * trial[::-1]) / size
        beyond = np.maximum(size - times * (core_yield + hardening * slip), 0.0)
        more = beyond / ((normal * (stiffness @ normal)).sum(axis=0) + times * hardening)
        stress, slip = trial - more * (stiffness @ normal), slip + more
    printed = -4.0 / 17.0 * (stress[0] - core)
    elastic = slip == 0.0
    assert min(elastic.sum(), (~elastic).sum()) > 30
    assert np.allclose(stress[1][elastic], printed[elastic], atol=1e-6)
    assert (np.abs(stress[1]) < np.abs(printed))[~elastic].all()
    assert stress[1][-1] / printed[-1] == pytest.approx(1 / 6, abs=0.03)


def test_thin_layer_in_creep():
    """200 thin layers, 1.2 to 3 times as strong as their core in creep, that have stayed elastic on
    a core that has yielded. The formula holds when the dwell starts. Then the layer creeps by the
    rule of Levy and Mises and the formula does not hold. At the end the hoop stress is gone, while
    the layer still carries more than its core."""
    rng = np.random.default_rng(309)
    modulus, poisson, core = 146e3, 0.3, 240.0
    compliance = np.array([[1.0, -poisson], [-poisson, 1.0]]) / modulus
    for _ in range(200):
        exponent, strength = rng.uniform(4.0, 11.0), rng.uniform(1.2, 3.0)
        start = core * rng.uniform(1.1, 3.0)

        def rates(strain, stress, exponent=exponent, strength=strength):
            size = np.sqrt(stress[0] ** 2 - stress[0] * stress[1] + stress[1] ** 2)
            flow = (size / core / strength) ** exponent * (stress - 0.5 * stress[::-1]) / size
            return np.linalg.solve(compliance, np.array([1.0, -0.5]) - flow)

        printed = -4.0 / 17.0 * (start - core)
        span = (0.0, 40.0 * core * strength / modulus)  # the creep strain of the core
        axial, hoop = solve_ivp(rates, span, [start, printed], "LSODA", rtol=1e-9, atol=1e-9).y
        steady = strength * core
        assert axial[-1] == pytest.approx(steady, rel=1e-3) and abs(hoop[-1]) < 1e-3 * core
        assert hoop[-1] + 4.0 / 17.0 * (axial[-1] - core) > 0.04 * core


def course(rng, ratio, done, end):
    """The strength of the layer over that of the bulk: pieces `(start, end, strength at t)`. It may
    rise, fall back, jump and swing between 1 and `ratio`, which it has from `done` on."""
    form = rng.choice(["at once", "ramp", "root", "steps", "swing"])
    finished = (done, end, lambda t: ratio)
    if form == "at once":
        return [(0.0, end, lambda t: ratio)]
    if form == "steps":
        edges = np.linspace(0.0, done, 7)
        levels = rng.uniform(1.0, ratio, 6)
        levels[rng.integers(6)] = rng.choice([1.0, ratio])
        steps = zip(edges, edges[1:], levels, strict=False)
        return [*((a, b, lambda t, s=s: s) for a, b, s in steps), finished]
    turns = rng.uniform(1.0, 5.0)
    grown = {
        "ramp": lambda t: t / done,
        "root": lambda t: np.sqrt(t / done),
        "swing": lambda t: 0.5 - 0.5 * np.cos(2.0 * np.pi * turns * t / done),
    }[form]
    return [(0.0, done, lambda t: 1.0 + (ratio - 1.0) * min(max(grown(t), 0.0), 1.0)), finished]


def norton(stress, exponent):
    return np.sign(stress) * np.abs(stress) ** exponent


def followed(phi, load, modulus, exponent, start, pieces):
    """A bulk and a layer of share `phi` that starts at the stress `start`. Returns the creep strain
    and the stress of the layer and the strain gained by the section at some instants, then these
    instants and the creep strains (layer, bulk) at any instant, for each piece of the course."""
    apart = start - (load - phi * start) / (1.0 - phi)  # layer less bulk at the start

    def stresses(creep):
        difference = apart - modulus * (creep[0] - creep[1])
        return load + (1.0 - phi) * difference, load - phi * difference

    def rates(t, creep, strength):
        layer, bulk = stresses(creep)
        return [norton(layer / strength(t), exponent), norton(bulk, exponent)]

    creep, pieces_solved = np.zeros(2), []
    for begin, stop, strength in pieces:
        inside = begin + (stop - begin) * np.array([0.0, *np.geomspace(1e-9, 1.0, 150)])
        solved = solve_ivp(
            rates,
            (begin, stop),
            creep,
            "LSODA",
            t_eval=np.minimum(inside, stop),
            args=(strength,),
            rtol=1e-9,
            atol=1e-11 * max(start, 1e-3) / modulus,
            dense_output=True,
        )
        assert solved.success
        pieces_solved.append(solved)
        creep = solved.y[:, -1]
    creep = np.concatenate([solved.y for solved in pieces_solved], axis=1)
    gained = phi * creep[0] + (1.0 - phi) * creep[1]  # the elastic part of the strain is P/E
    instants = [(solved.t, solved.sol) for solved in pieces_solved]
    return creep[0], stresses(creep)[0], gained, instants


def test_service():
    """120 pairs of sections: shares 0.001 to 0.99, strength ratios 1 to 10, exponents 0.5 to 12, a
    load of zero in some. The one layer hardens at once, on a ramp, in random steps up and down or
    in swings. The other is hard from the start, with a start stress up to where the bulk is
    pressed. The unknowns are the creep strains of layer and bulk."""
    rng = np.random.default_rng(306)
    matched = 0
    for _ in range(120):
        phi = rng.choice([log_uniform(rng, 1e-3, 0.5), rng.uniform(0.5, 0.99)])
        ratio = rng.choice([1.0, *log_uniform(rng, 1.01, 10.0, 9)])
        exponent = rng.choice([rng.uniform(0.5, 1.0), *rng.uniform(1.0, 12.0, 4)])
        load = rng.choice([0.0, *log_uniform(rng, 0.5, 2.0, 7)])
        modulus = log_uniform(rng, 1.0, 1e3)
        section = phi, load, modulus, exponent
        final = ratio * load / (1.0 + phi * (ratio - 1.0))
        high = final + rng.choice([0.0, *log_uniform(rng, 1e-3, 3.0, 6)])

        # The slowest relaxation of the finished layer sets the length of the dwell. Without load
        # and with an exponent below one the stress is gone at an instant, and the dwell ends
        # before it. The layer has hardened before the bulk creeps 100 times its elastic strain.
        slope = min(final ** (exponent - 1.0), high ** (exponent - 1.0)) if load else 1.0
        end = 40.0 * ratio**exponent / ((1.0 - phi) * modulus * exponent * slope)
        if not load and exponent < 1.0:
            speed = (1.0 - phi) * ratio**-exponent + phi**exponent * (1.0 - phi) ** (1.0 - exponent)
            end = 0.9 * high ** (1.0 - exponent) / ((1.0 - exponent) * modulus * speed) or 1.0
        within = 0.5 * end
        if load:
            within = min(within, 100.0 * load ** (1.0 - exponent) / modulus)

        strength = course(rng, ratio, within * log_uniform(rng, 1e-5, 1.0), end)
        forming, stress, gained, _ = followed(*section, load, strength)
        bound = load * (ratio - 1.0) * (1.0 - phi) / (modulus * (1.0 + phi * (ratio - 1.0)))
        tolerance = CLOSE * (high / modulus + gained.max())
        assert stress.min() >= load - modulus * tolerance
        assert stress.max() <= final + modulus * tolerance
        lag = gained - forming
        assert np.abs(lag - (stress - load) / modulus).max() <= tolerance
        assert lag.min() >= -tolerance and lag.max() <= bound + tolerance

        finished = [(0.0, end, lambda t, ratio=ratio: ratio)]
        hard, _, its_gain, ((times, creep_at),) = followed(*section, high, finished)
        ahead = hard - its_gain
        tolerance = CLOSE * (high / modulus + np.abs(its_gain).max() + gained.max())
        assert np.diff(ahead).min() >= -tolerance and ahead.min() >= -tolerance
        assert ahead.max() <= (high - final) / modulus + tolerance
        if load:
            assert ahead[-1] == pytest.approx((high - final) / modulus, abs=tolerance)

        # Instants of equal gain: some of the first section, and all that match in the second.
        for index in rng.integers(0, len(gained), 12):

            def miss(t, wanted=gained[index], phi=phi, creep_at=creep_at):
                return np.array([phi, 1.0 - phi]) @ creep_at(t) - wanted

            misses = [miss(t) for t in times]
            for k in np.flatnonzero(np.diff(np.sign(misses))):
                at = brentq(miss, times[k], times[k + 1], xtol=1e-12 * times[k + 1])
                more = creep_at(at)[0] - forming[index]
                assert -tolerance <= more <= (high - load) / modulus + tolerance
                matched += 1
    assert matched > 500


def test_service_compares_at_equal_strain():
    """The two layers are compared at equal strain of their sections. A case of the study, in units
    of the load: a share of 7.7 %, 2.27 times the creep strength, a pre-carburised layer that starts
    at 2.41, and a layer that forms while the finished section would creep 1 %. Its section creeps
    faster until the layer is finished. So at equal time the layer formed under load has crept more
    than the other, by up to 0.42 % strain."""
    phi, ratio, exponent, modulus, start = 0.0773, 2.266, 9.817, 146e3 / 240.0, 577.9 / 240.0
    steady_rate = (1.0 + phi * (ratio - 1.0)) ** -exponent
    done, end = 0.01 / steady_rate, 0.04 / steady_rate
    growing = [
        (0.0, done, lambda t: 1.0 + (ratio - 1.0) * min(t / done, 1.0)),
        (done, end, lambda t: ratio),
    ]
    finished = [(0.0, end, lambda t: ratio)]
    *_, first = followed(phi, 1.0, modulus, exponent, 1.0, growing)
    *_, ((_, hard),) = followed(phi, 1.0, modulus, exponent, start, finished)
    ahead = [formed(t)[0] - hard(t)[0] for times, formed in first for t in times]
    assert max(ahead) == pytest.approx(0.0042, abs=1e-4)
    assert ahead[-1] > 0.004


def test_stress_modified():
    """2000 sections: a layer of 1 to 8 slices on a bulk of 0 to 3, strengths over two decades, any
    share, exponents of the creep law 1 to 15 and of the ductility of both signs. The balance of the
    load gives the steady state, for the graded and for the uniform layer apart."""
    rng = np.random.default_rng(307)
    for _ in range(2000):
        layer, bulk = rng.integers(1, 9), rng.integers(0, 4)
        phi = shares(rng, layer + bulk)
        strength = log_uniform(rng, 0.1, 10.0, layer + bulk)
        inside = np.arange(layer + bulk) < layer
        load, constant = log_uniform(rng, 0.1, 10.0, 2)
        exponent = rng.uniform(1.0, 15.0)
        rate_power = rng.uniform(-2.0, 2.0)
        stress_power = rng.choice([0.0, rng.uniform(0.0, 8.0), rng.uniform(-8.0, 0.0)])

        def steady(
            strength, phi=phi, load=load, exponent=exponent, constant=constant, a=rate_power,
            b=stress_power,
        ):  # fmt: skip
            """Rate, stresses and damage rates at which every slice creeps at one rate."""
            rate = (load / (phi @ strength)) ** exponent
            stress = strength * rate ** (1.0 / exponent)
            return rate, stress, rate / (constant * rate**a * stress**-b)

        mean = phi[inside] @ strength[inside] / phi[inside].sum()
        rate, stress, damage = steady(strength)
        rate_uniform, stress_uniform, damage_uniform = steady(np.where(inside, mean, strength))
        assert rate_uniform == pytest.approx(rate, rel=1e-9)
        relative = strength[inside] / mean
        assert stress[inside] / stress_uniform[0] == pytest.approx(relative, rel=1e-9)
        printed = rate ** (1.0 - rate_power) * stress[inside] ** stress_power / constant
        assert damage[inside] == pytest.approx(printed, rel=1e-9)
        factor = damage[inside] / damage_uniform[0]
        assert factor == pytest.approx(relative**stress_power, rel=1e-9)
        if stress_power >= 0.0:
            assert factor[np.argmax(strength[inside])] >= 1.0 - 1e-9
