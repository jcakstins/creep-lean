"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion.

The probabilities are counted, not sampled: every order of the casts, or every draw from a small
population, is listed."""

import itertools
import math
from dataclasses import dataclass, replace
from fractions import Fraction

import numpy as np
import pytest
from scipy.integrate import solve_ivp
from scipy.stats import expon, norm, rankdata, uniform


def generator(*key: int) -> np.random.Generator:
    return np.random.default_rng([9, *key])


# ------------------------------------------------------------------------------- the casts


@pytest.mark.parametrize("seed", range(400))
def test_next(seed):
    """Every order of `m + 1` scores is equally likely. The scores are any, often equal."""
    rng = generator(1, seed)
    m = int(rng.integers(1, 6))
    scores = rng.integers(0, rng.integers(1, 7), m + 1)
    orders = list(itertools.permutations(scores))
    for k in range(m):
        above = sum(x[-1] > sorted(x[:-1], reverse=True)[k] for x in orders)
        assert Fraction(above, len(orders)) <= Fraction(k + 1, m + 1)


def test_next_is_attained():
    """Without equal scores the chance is the printed limit."""
    orders = list(itertools.permutations(range(6)))
    for k in range(5):
        above = sum(x[-1] > sorted(x[:-1], reverse=True)[k] for x in orders)
        assert Fraction(above, len(orders)) == Fraction(k + 1, 6)


@pytest.mark.parametrize("seed", range(300))
def test_several(seed):
    rng = generator(2, seed)
    m, p = int(rng.integers(1, 5)), int(rng.integers(1, 4))
    scores = rng.integers(0, rng.integers(1, 8), m + p)
    orders = list(itertools.permutations(scores))
    above = sum(max(x[m:]) > max(x[:m]) for x in orders)
    assert Fraction(above, len(orders)) <= Fraction(p, m + p)


def drawn_shares(rng: np.random.Generator, kinds: int) -> list[Fraction]:
    """The shares of all casts that have the lowest score, the next one, and so on."""
    counts = [int(c) for c in rng.integers(1, 40, kinds)]
    return [Fraction(c, sum(counts)) for c in counts]


@pytest.mark.parametrize("seed", range(400))
def test_confidence(seed):
    rng = generator(3, seed)
    share = drawn_shares(rng, int(rng.integers(1, 6)))
    m, epsilon = int(rng.integers(1, 40)), Fraction(int(rng.integers(0, 101)), 100)
    up_to = list(itertools.accumulate(share, initial=Fraction(0)))
    # the highest of m independent scores is the i-th level with this probability
    chance = [b**m - a**m for a, b in itertools.pairwise(up_to)]
    more = sum(c for c, b in zip(chance, up_to[1:], strict=True) if 1 - b > epsilon)
    assert more <= (1 - epsilon) ** m


@pytest.mark.parametrize("seed", range(60))
def test_norule(seed):
    """Any rule: here four families of them. The population is made after the rule is known."""
    rng = generator(4, seed)
    m, levels = int(rng.integers(0, 3)), int(rng.integers(2, 9))
    a = [Fraction(int(v), 7) for v in rng.integers(-50, 51, 4)]
    rule = [
        lambda x: a[0] * max(x, default=0) + abs(a[1]),
        lambda x: (sum(map(abs, x)) + abs(a[2])) ** 3,
        lambda x: max(x, default=0) + 50 * (max(x, default=0) - min(x, default=0)) + a[3],
        lambda x: x[0] * x[-1] + a[1] if x else a[1],
    ][int(rng.integers(4))]
    scores = [Fraction(1)]
    while len(scores) < levels:
        limits = (rule(x) for x in itertools.product(scores, repeat=m))
        scores.append(1 + max(scores[-1], *limits))
    draws = list(itertools.product(scores, repeat=m + 1))
    miss = Fraction(sum(x[-1] > rule(x[:-1]) for x in draws), len(draws))
    assert miss >= Fraction(1, m + 1) - Fraction(1, levels)


# ------------------------------------------------------------------------------- components
#
# A body is a few bars that share one displacement. The load and the thermal strains of the bars may
# change with time. The reference metal creeps by a power law, at a different rate in every bar.


@dataclass
class Bars:
    share: np.ndarray
    modulus: np.ndarray
    creep: np.ndarray
    exponent: float
    load: np.ndarray  # at the times
    thermal: np.ndarray  # bars x times
    times: np.ndarray

    @classmethod
    def drawn(cls, rng: np.random.Generator, steady: bool = False) -> "Bars":
        n, times = int(rng.integers(1, 5)), np.linspace(0, 1, 161)
        knots = np.linspace(0, 1, 1 if steady else 4)
        course = lambda size: np.interp(times, knots, rng.normal(0, size, len(knots)))  # noqa: E731
        return cls(
            share=rng.dirichlet(np.full(n, 3.0)),
            modulus=rng.uniform(0.5, 2, n),
            creep=np.exp(rng.uniform(-3, 1, n)),
            exponent=float(rng.uniform(1, 6)),
            load=1 + course(0.3),
            thermal=np.array([course(0.4) for _ in range(n)]),
            times=times,
        )

    def stress(self, creep: np.ndarray, t: float | np.ndarray) -> np.ndarray:
        load = np.interp(t, self.times, self.load)
        thermal = np.array([np.interp(t, self.times, row) for row in self.thermal])
        free = self.modulus.reshape(-1, *[1] * (creep.ndim - 1)) * (creep + thermal)
        share = self.share.reshape(-1, *[1] * (creep.ndim - 1))
        strain = (load + np.sum(share * free, axis=0)) / (self.share @ self.modulus)
        return self.modulus.reshape(-1, *[1] * (creep.ndim - 1)) * strain - free

    def rate(self, stress: np.ndarray, factor) -> np.ndarray:
        size = self.creep.reshape(-1, *[1] * (stress.ndim - 1))
        return factor * size * np.abs(stress) ** (self.exponent - 1) * stress

    def run(self, factor, end: float = 1.0) -> tuple[np.ndarray, np.ndarray]:
        """The stresses and creep rates in the metal that creeps `factor` times as fast."""
        solved = solve_ivp(
            lambda t, c: self.rate(self.stress(c, t), factor),
            (0, end * self.times[-1]),
            np.zeros(len(self.share)),
            "LSODA",
            end * self.times,
            rtol=1e-8,
            atol=1e-10,
        )
        stress = self.stress(solved.y, end * self.times)
        return stress, self.rate(stress, factor)

    def damage(self, factor: float, harm: float, bar: int) -> float:
        """The damage of a bar: `harm` times the size of its creep rate, over the time."""
        return harm * np.trapezoid(np.abs(self.run(factor)[1][bar]), self.times)

    def bound(self, width: float, harm_width: float, bar: int) -> float:
        """The least of a few trials, each with the reference metal at another speed."""
        fast, harm = math.exp(width), math.exp(harm_width)
        best = math.inf
        x = np.concatenate([-np.geomspace(1e-3, 60, 500)[::-1], [0], np.geomspace(1e-3, 60, 500)])
        for speed in (1.0, fast):
            stress, rate = self.run(speed)
            for factor in (0.05, 0.15, 0.4):
                gap = np.zeros_like(stress)
                for i in range(len(self.share)):
                    k = factor / self.share[i] * harm if i == bar else 0.0
                    s, r = stress[i][:, None], rate[i][:, None]
                    law = self.creep[i] * np.abs(x) ** (self.exponent - 1) * x
                    # linear in the creep rate, so the largest gap is at an edge of the band
                    gap[i] = np.max(
                        [(s - x) * (b * law - r) + k * np.abs(b * law) for b in (fast, 1 / fast)],
                        axis=(0, 2),
                    )
                best = min(best, np.trapezoid(self.share @ gap, self.times) / factor)
        return best


def drawn_casts(rng: np.random.Generator, n: int) -> np.ndarray:
    """The logarithms of the creep factor and of the harm of each cast, with any link."""
    return rng.normal(0, 0.8, (n, 2)) * rng.uniform(0.1, 1, 2) @ rng.uniform(-1, 1, (2, 2))


@pytest.mark.parametrize("seed", range(12))
def test_component(seed):
    """The tested casts and the next one in every order. Three components are made from it."""
    rng = generator(5, seed)
    m = int(rng.integers(1, 5))
    casts = drawn_casts(rng, m + 1)
    score = np.abs(casts).max(axis=1)
    failed = np.zeros((m + 1, m + 1), dtype=bool)  # the cast made into components x the score used
    for _ in range(3):
        body = Bars.drawn(rng)
        bar = int(rng.integers(len(body.share)))
        damage = [body.damage(*np.exp(cast), bar) for cast in casts]
        bounds = [body.bound(s, s, bar) for s in score]
        failed |= np.subtract.outer(damage, bounds) > 1e-6 * np.array(bounds)
        for i, j in itertools.product(range(m + 1), repeat=2):
            assert score[i] > score[j] or damage[i] <= bounds[j] * (1 + 1e-6)
    for k in range(m):
        misses = 0
        for order in itertools.permutations(range(m + 1)):
            tested = sorted(order[:-1], key=lambda i: -score[i])
            misses += failed[order[-1], tested[k]]
        assert Fraction(int(misses), math.factorial(m + 1)) <= Fraction(k + 1, m + 1)


@pytest.mark.parametrize("seed", range(12))
def test_unpaired(seed):
    """The new cast has the creep rate of one group and the ductility of the other. The table `link`
    says how often each pair comes up. Its rows and columns have equal sums, and it is any."""
    rng = generator(6, seed)
    m, n = int(rng.integers(1, 4)), int(rng.integers(1, 4))
    creep, harm = rng.normal(0, 0.7, m + 1), rng.normal(0, 0.5, n + 1)
    body = Bars.drawn(rng)
    bar = int(rng.integers(len(body.share)))
    size = (m + 1) * (n + 1)
    link = np.zeros((m + 1, n + 1), dtype=int)
    for i, j in enumerate(rng.permutation(size)):
        link[i % (m + 1), j % (n + 1)] += 1
    misses = 0
    for i, j in itertools.product(range(m + 1), range(n + 1)):
        width = np.delete(np.abs(creep), i).max()
        harm_width = np.delete(np.abs(harm), j).max()
        damage = body.damage(math.exp(creep[i]), math.exp(harm[j]), bar)
        misses += link[i, j] * (damage > body.bound(width, harm_width, bar) * (1 + 1e-6))
    assert Fraction(int(misses), size) <= Fraction(1, m + 1) + Fraction(1, n + 1)


@pytest.mark.parametrize("seed", range(12))
def test_share(seed):
    """A population of a few kinds of cast, each with its share."""
    rng = generator(7, seed)
    kinds = int(rng.integers(2, 6))
    casts = drawn_casts(rng, kinds)
    casts = casts[np.argsort(np.abs(casts).max(axis=1))]
    share = drawn_shares(rng, kinds)
    body = Bars.drawn(rng)
    bar = int(rng.integers(len(body.share)))
    damage = [body.damage(*np.exp(cast), bar) for cast in casts]
    bounds = [body.bound(s, s, bar) for s in np.abs(casts).max(axis=1)]
    beyond = [
        sum(p for p, d in zip(share, damage, strict=True) if d > b * (1 + 1e-6)) for b in bounds
    ]
    up_to = list(itertools.accumulate(share, initial=Fraction(0)))
    for m, epsilon in itertools.product((1, 3, 10, 30), (0.02, 0.1, 0.3, 0.7)):
        chance = [b**m - a**m for a, b in itertools.pairwise(up_to)]
        more = sum(c for c, e in zip(chance, beyond, strict=True) if e > epsilon)
        assert more <= (1 - epsilon) ** m + 1e-12


# --------------------------------------------------------------------- an unknown link


def rising(rng: np.random.Generator, size: int) -> np.ndarray:
    """A function that never falls, by its values at 0, 1, ... It may jump and stand still."""
    return np.cumsum(rng.integers(0, 3, size))


@pytest.mark.parametrize("seed", range(300))
def test_anylink(seed):
    rng = generator(8, seed)
    n = int(rng.integers(1, 12))
    a, y, strain = rng.integers(0, 8, n), rng.integers(0, 16, n), rising(rng, 8)
    x = strain[a] - rng.integers(0, 2, n)
    failed = np.sum(y <= x)
    for level in range(-1, 18):
        assert failed <= np.sum(strain[a] > level) + np.sum(y <= level)
    for a0, y0 in itertools.product(range(8), range(18)):
        if strain[a0] < y0:
            assert failed <= np.sum(a > a0) + np.sum(y < y0)


@pytest.mark.parametrize("seed", range(300))
def test_worstlink(seed):
    """Laws with steps, on 60 equal shares of the casts. The best link is found by matching: the
    casts sorted by creep strain meet the ductilities shifted by the limit."""
    rng = generator(9, seed)
    total, strain = 60, rising(rng, 8)
    a = np.sort(rng.choice(rng.integers(0, 8, 4), total))
    y = np.sort(rng.choice(rng.integers(0, 16, 4), total))
    limit = min(total, *(np.sum(strain[a] > v) + np.sum(y <= v) for v in range(-1, 18)))
    partner = (np.arange(total) + limit) % total
    assert np.sum(y[partner] <= strain[a]) == limit
    # no matching does better: the greedy one is the best for two sorted lists
    best = 0
    for value in np.sort(strain[a]):
        best += best < total and y[best] <= value
    assert best == limit


@pytest.mark.parametrize("seed", range(80))
def test_correlation(seed):
    """Laws without steps, by their values at many ranks spread evenly."""
    rng = generator(10, seed)
    n = 20000
    u = (np.arange(n) + 0.5) / n
    laws = [norm.ppf(u), expon.ppf(u), uniform.ppf(u), norm.ppf(u) ** 3]
    a = laws[rng.integers(4)]
    y = rng.uniform(0, 4) + rng.uniform(0.1, 2) * laws[rng.integers(4)]
    power = rng.choice([1, 3])
    strain = a**power + np.maximum(0, a) * rng.uniform(0, 2)
    levels = np.sort(np.concatenate([strain, y]))
    above = n - np.searchsorted(strain, levels, "right")
    shift = min(n, int(np.min(above + np.searchsorted(y, levels, "right"))))
    p = shift / n
    low, high = 2 * p**3 - 1, 1 - 6 * p * (1 - p)
    r = rng.uniform(low, high)
    block = round(((high - r) / 2) ** (1 / 3) * n)
    assert block <= n - shift + 1
    partner = (np.arange(n) + shift) % n
    partner[:block] = partner[:block][::-1].copy()
    assert np.array_equal(np.sort(partner), np.arange(n))
    failed = np.mean(y[partner] <= strain)
    assert failed == pytest.approx(p, abs=3 / n)
    ranks = np.corrcoef(rankdata(a), rankdata(y[partner]))[0, 1]
    assert ranks == pytest.approx(r, abs=2e-3)


@pytest.mark.parametrize("seed", range(25))
def test_oneanalysis(seed):
    """A steady load and steady thermal strains. The run of the reference metal is read later."""
    rng = generator(11, seed)
    body = Bars.drawn(rng, steady=True)
    bar = int(rng.integers(len(body.share)))
    factors = np.sort(np.exp(rng.normal(0, 0.8, 5)))
    strains = []
    for a in factors:
        stress, rate = body.run(a)
        early, slow = body.run(1.0, end=a)
        assert stress == pytest.approx(early, abs=1e-5)
        strains.append(np.trapezoid(np.abs(rate[bar]), body.times))
        read = np.trapezoid(np.abs(slow[bar]), a * body.times)
        assert strains[-1] == pytest.approx(read, rel=1e-5)
    assert np.all(np.diff(strains) >= 0)
    strains = np.array(strains)
    ductility = np.sort(np.exp(rng.normal(math.log(strains[2]), 0.6, 5)))
    levels = (-1, *ductility, *strains)
    limit = min(5, *(np.sum(strains > v) + np.sum(ductility <= v) for v in levels))
    failed = [
        sum(ductility[j] <= s for j, s in zip(order, strains, strict=True))
        for order in itertools.permutations(range(5))
    ]
    assert max(failed) == limit


def drawn_correlation(rng: np.random.Generator) -> float:
    """Any correlation between -1 and 1, often close to an end."""
    near = 1 - 10 ** rng.uniform(-6, 0)
    return float([rng.uniform(-1, 1), near, -near][rng.integers(3)])


def chance_of_reaching(x0, y0, alpha, beta, rho) -> float:
    """`P(x >= y)` of two lognormals: given `ln x = ln x0 + alpha z`, `ln y` is normal with the mean
    `ln y0 + beta rho z` and the standard deviation `beta sqrt(1 - rho^2)`. Summed over `z`."""
    width = beta * math.sqrt((1 - rho) * (1 + rho))
    slope = alpha - beta * rho
    ends = np.linspace(-10, 10, 41)
    if slope != 0:  # finer where the strain and the mean ductility cross
        ends = np.concatenate([ends, -math.log(x0 / y0) / slope + width / abs(slope) * ends])
    ends = np.unique(np.clip(ends, -10, 10))
    nodes, weights = np.polynomial.legendre.leggauss(20)
    half = np.diff(ends)[:, None] / 2
    z = ends[:-1, None] + half * (1 + nodes)
    reached = norm.cdf((math.log(x0 / y0) + slope * z) / width)
    return float(np.sum(half * weights * norm.pdf(z) * reached))


@pytest.mark.parametrize("seed", range(600))
def test_normal(seed):
    """Draws both medians over twelve decades, often close or equal, both deviations from 0.001 to
    20, often equal, and two correlations up to 1e-6 from -1 and 1."""
    rng = generator(12, seed)
    x0 = 10 ** rng.uniform(-6, 6)
    y0 = [10 ** rng.uniform(-6, 6), x0 * math.exp(rng.normal(0, 1)), x0][seed % 3]
    alpha, beta = np.exp(rng.uniform(math.log(1e-3), math.log(20), 2))
    if rng.integers(4) == 0:
        beta = alpha
    low, high = sorted(drawn_correlation(rng) for _ in range(2))

    def argument(rho):
        return math.log(x0 / y0) / math.sqrt(alpha**2 + beta**2 - 2 * rho * alpha * beta)

    for rho in (low, high):
        chance = chance_of_reaching(x0, y0, alpha, beta, rho)
        assert chance == pytest.approx(norm.cdf(argument(rho)), abs=1e-9)
        # the same from the words: casts drawn with these medians, deviations and correlation
        n = 20000
        z, other = rng.normal(size=(2, n))
        strain = np.log(x0) + alpha * z
        ductility = np.log(y0) + beta * (rho * z + math.sqrt((1 - rho) * (1 + rho)) * other)
        spread_of_count = max(chance * (1 - chance), 0) / n  # the sum may round to 1 + 1e-16
        error = 6 * math.sqrt(spread_of_count) + 10 / n
        assert abs(np.mean(strain >= ductility) - chance) < error
        if x0 == y0:
            assert chance == pytest.approx(0.5, abs=1e-9)
    # strictly, by the logarithm of the smaller tail, which does not round to 0 or 1
    if x0 < y0:
        assert norm.logcdf(argument(high)) < norm.logcdf(argument(low))
    if x0 > y0:
        assert norm.logsf(argument(high)) < norm.logsf(argument(low))


# --------------------------------------------------------------------- the scatter passed on


@pytest.mark.parametrize("seed", range(40))
def test_cast(seed):
    """Steady load and thermal strains. The ductility is any function of the stress."""
    rng = generator(13, seed)
    body = Bars.drawn(rng, steady=True)
    e, y, power, bar = *np.exp(rng.normal(0, 0.8, 2)), rng.uniform(-3, 3), 0
    ductility = lambda s: 0.1 + np.abs(s) ** power / (1 + np.abs(s) ** power)  # noqa: E731
    stress, rate = body.run(e)
    damage = np.trapezoid(np.abs(rate[bar]) / (y * ductility(stress[bar])), body.times)
    stress, rate = body.run(1.0, end=e)
    read = np.trapezoid(np.abs(rate[bar]) / ductility(stress[bar]), e * body.times) / y
    assert damage == pytest.approx(read, rel=1e-4)
    # the test at a constant stress: the strain grows until it reaches the ductility
    s = rng.uniform(0.1, 2)
    test_rate, limit = body.creep[bar] * s**body.exponent, ductility(s)
    life, life_of_cast = limit / test_rate, y * limit / (e * test_rate)
    assert life_of_cast / life == pytest.approx(y / e)


class Slowing:
    """Any damage that never falls and whose mean rate never rises: in terms of the logarithms its
    slope lies between 0 and 1."""

    def __init__(self, rng: np.random.Generator):
        self.knots = np.linspace(-12, 12, 25)
        kind = rng.integers(3)
        self.slopes = [
            rng.uniform(0, 1, 24),
            rng.integers(0, 2, 24).astype(float),
            np.full(24, rng.choice([0.0, 1.0, 0.4])),
        ][kind]
        values = np.concatenate([[0], np.cumsum(self.slopes)])
        self.values = values - values[12] + rng.normal(0, 1.5)  # the damage at the time 1

    def __call__(self, t):
        return np.exp(np.interp(np.log(t), self.knots, self.values))

    def ratio(self, t) -> float:
        return float(self.slopes[np.searchsorted(self.knots, np.log(t)) - 1])

    def cast(self, time, k, y):
        return self(y / k * time) / y


@pytest.mark.parametrize("seed", range(200))
def test_slowing(seed):
    """Any damage rate that does not rise: it may jump, stand still, or start at infinity."""
    rng = generator(14, seed)
    n = 400
    steps = rng.exponential(1, n) * rng.integers(0, 2, n)
    rate = np.cumsum(steps[::-1])[::-1] * rng.integers(0, 2) + rng.uniform(0, 1)
    times = np.cumsum(rng.uniform(0, 1, n))
    start = 2 * rng.uniform(0, 5) * np.sqrt(times)  # from the rate c / sqrt(t)
    damage = np.cumsum(rate * np.diff(times, prepend=0)) + start
    assert np.all(np.diff(damage) >= 0)
    assert np.all(np.diff(damage / times) <= 1e-12 * (damage / times)[1:])


@pytest.mark.parametrize("seed", range(300))
def test_between(seed):
    rng = generator(15, seed)
    damage, time = Slowing(rng), math.exp(rng.normal(0, 1))
    k, y, k2, y2 = np.exp(rng.normal(0, 1, 4))
    factor = damage.cast(time, k2, y2) / damage.cast(time, k, y)
    low, high = sorted((k / k2, y / y2))
    assert low * (1 - 1e-9) <= factor <= high * (1 + 1e-9)


@pytest.mark.parametrize("seed", range(60))
def test_between_in_bars(seed):
    """Real components. Points whose mean damage rate rises at some time are left out."""
    rng = generator(16, seed)
    body = Bars.drawn(rng, steady=True)
    (k, y), (k2, y2) = np.exp(rng.normal(0, 0.6, (2, 2)))
    longest = max(y / k, y2 / k2)
    _, rate = body.run(1.0, end=longest)
    times = longest * body.times
    for bar in range(len(body.share)):
        size = np.abs(rate[bar])
        damage = np.concatenate([[0], np.cumsum((size[1:] + size[:-1]) / 2 * np.diff(times))])
        mean = damage[1:] / times[1:]
        if np.any(np.diff(mean) > 1e-6 * mean[1:]):
            continue
        cast = [
            np.trapezoid(np.abs(body.run(b / a)[1][bar]), body.times) / b
            for a, b in ((k, y), (k2, y2))
        ]
        low, high = sorted((k / k2, y / y2))
        assert low * (1 - 1e-4) <= cast[1] / cast[0] <= high * (1 + 1e-4)


@pytest.mark.parametrize("seed", range(200))
def test_weights(seed):
    """The change of ln(damage) for a small change of both ratios, in any direction."""
    rng = generator(17, seed)
    time, (k, y) = math.exp(rng.normal(0, 1)), np.exp(rng.normal(0, 1, 2))
    q, c = rng.uniform(-3, 4), rng.uniform(0, 2)
    x = y / k * time
    damage = lambda t: c + t**q  # noqa: E731
    kappa = x * q * x ** (q - 1) / damage(x)
    dk, dy = 1e-5 * rng.normal(0, 1, 2)
    log = lambda k, y: math.log(damage(y / k * time) / y)  # noqa: E731
    change = (
        log(k * math.exp(dk), y * math.exp(dy)) - log(k * math.exp(-dk), y * math.exp(-dy))
    ) / 2
    assert change == pytest.approx(-kappa * dk - (1 - kappa) * dy, abs=1e-9)
    # slowing exactly if the weight is between 0 and 1
    slow = Slowing(rng)
    assert 0 <= slow.ratio(x) <= 1


def spread(share: np.ndarray, values: np.ndarray) -> float:
    return float(share @ (values - share @ values) ** 2)


@pytest.mark.parametrize("seed", range(400))
def test_variance(seed):
    """A few kinds of cast, with any shares, so with any link between life and ductility."""
    rng = generator(18, seed)
    kinds = int(rng.integers(1, 7))
    share = rng.dirichlet(np.full(kinds, rng.choice([0.2, 1])))
    log_k, log_y = rng.choice([0.0, 1.0], (2, kinds)) if seed % 2 else rng.normal(0, 1, (2, kinds))
    damage = Slowing(rng).cast(math.exp(rng.normal(0, 1)), np.exp(log_k), np.exp(log_y))
    limit = spread(share, log_k) + spread(share, log_y)
    assert spread(share, np.log(damage)) <= limit * (1 + 1e-9) + 1e-12


@pytest.mark.parametrize("seed", range(200))
def test_untested(seed):
    """The tested casts and the next one in every order, and four components made of it."""
    rng = generator(19, seed)
    m = int(rng.integers(1, 5))
    casts = np.exp(rng.normal(0, 1, (m + 1, 2)) @ rng.uniform(-1, 1, (2, 2)))
    factor = np.max(1 / casts, axis=1)
    made = [(Slowing(rng), math.exp(rng.normal(0, 1))) for _ in range(4)]
    for j in range(m):
        misses = 0
        for order in itertools.permutations(range(m + 1)):
            level = sorted(factor[list(order[:-1])], reverse=True)[j]
            misses += any(
                damage.cast(time, *casts[order[-1]]) > level * damage(time) * (1 + 1e-9)
                for damage, time in made
            )
        assert Fraction(misses, math.factorial(m + 1)) <= Fraction(j + 1, m + 1)


@pytest.mark.parametrize("seed", range(200))
def test_power(seed):
    """Any power, also negative ones, and any link."""
    rng = generator(25, seed)
    kinds = int(rng.integers(1, 7))
    share, (log_k, log_y) = rng.dirichlet(np.ones(kinds)), rng.normal(0, 1, (2, kinds))
    power, constant, time = rng.uniform(-3, 3), *np.exp(rng.normal(0, 1, 2))
    k, y = np.exp(log_k), np.exp(log_y)
    damage = constant * (y / k * time) ** power / y
    link = share @ ((log_k - share @ log_k) * (log_y - share @ log_y))
    formula = power**2 * spread(share, log_k) + (1 - power) ** 2 * spread(share, log_y)
    formula += 2 * power * (1 - power) * link
    assert spread(share, np.log(damage)) == pytest.approx(formula, rel=1e-9, abs=1e-12)


@pytest.mark.parametrize("seed", range(20))
def test_level(seed):
    """A second component with other loads, moduli, creep and damage rates. Each cast has a solution
    of its own in both, at the same time over the redistribution time."""
    rng = generator(28, seed)
    body, bar = Bars.drawn(rng, steady=True), 0
    n, m, time = body.exponent, rng.uniform(-2, 8), rng.uniform(0.3, 3)
    load, stiff, fast, harm = np.exp(rng.normal(0, 0.5, 4))
    other = replace(
        body,
        modulus=stiff * body.modulus,
        creep=fast * body.creep,
        load=load * body.load,
        thermal=load / stiff * body.thermal,
    )
    s, (modulus, size) = rng.uniform(0.3, 3), np.exp(rng.normal(0, 1, 2))
    unit = s / (modulus * size * s**n)
    other_unit = load * s / (stiff * modulus * fast * size * (load * s) ** n)
    other_time = time / unit * other_unit

    def outcome(of: Bars, end: float, k: float, y: float, rate: float) -> tuple:
        stress = of.run(y / k, end)[0][bar]
        wear = rate * np.abs(stress) ** m / k
        damage = np.trapezoid(wear, end * of.times)
        return stress, damage, end * wear[-1] / damage

    factors = []
    for k, y in [(1.0, 1.0), *np.exp(rng.normal(0, 0.5, (3, 2)))]:
        stress, damage, weight = outcome(body, time, k, y, 1.0)
        other_stress, other_damage, other_weight = outcome(other, other_time, k, y, harm)
        assert other_stress == pytest.approx(load * stress, rel=1e-5, abs=1e-6)
        assert other_weight == pytest.approx(weight, rel=1e-4)
        factors.append(other_damage / damage)
    assert factors == pytest.approx([factors[0]] * 4, rel=1e-4)


# --------------------------------------------------------------------------- one strength


@pytest.mark.parametrize("seed", range(200))
def test_strength(seed):
    """Each of the three statements holds or fails with the others. `m` may have any sign."""
    rng = generator(20, seed)
    casts = int(rng.integers(1, 5))
    n, m = rng.uniform(0.2, 12), rng.uniform(-3, 12)
    a = np.exp(rng.normal(0, 1, casts))
    explained = seed % 2 == 0
    b = 2.0 * a ** (-m / n) * (1 if explained else np.exp(rng.normal(0, 0.3, casts)))
    number = b * a ** (m / n)
    same = np.ptp(number) < 1e-9 * number[0]
    assert same == (explained or casts == 1)
    # one curve: the stresses that give one creep rate in every cast give one life or not
    rate = math.exp(rng.normal(0, 1))
    stress = (rate / a) ** (1 / n)
    lives = b * stress ** (-m)
    assert (np.ptp(lives) < 1e-9 * lives[0]) == same
    # one strength for each cast: the creep rates fix it up to one factor, and the lives follow
    strength = a ** (-1 / n)
    reference = b * strength ** (-m)
    assert (np.ptp(reference) < 1e-9 * reference[0]) == same


@pytest.mark.parametrize("seed", range(200))
def test_testscatter(seed):
    rng = generator(21, seed)
    kinds, (n, m) = int(rng.integers(1, 7)), rng.uniform(-12, 12, 2)
    share, strength = rng.dirichlet(np.ones(kinds)), np.exp(rng.normal(0, 0.3, kinds))
    stress = rng.uniform(1, 3)
    rate = (stress / strength) ** n / stress**n
    life = (stress / strength) ** (-m) / stress ** (-m)
    size = lambda values: math.sqrt(spread(share, np.log(values)))  # noqa: E731
    one = size(strength)
    assert life * rate == pytest.approx(strength ** (m - n))
    assert size(rate) == pytest.approx(abs(n) * one, abs=1e-12)
    assert size(life) == pytest.approx(abs(m) * one, abs=1e-12)
    assert size(life * rate) == pytest.approx(abs(m - n) * one, abs=1e-12)


@pytest.mark.parametrize("seed", range(300))
def test_scatter(seed):
    rng = generator(22, seed)
    kinds, (n, m) = int(rng.integers(1, 7)), rng.uniform(-4, 12, 2)
    share, strength = rng.dirichlet(np.ones(kinds)), np.exp(rng.normal(0, 0.3, kinds))
    damage = Slowing(rng).cast(math.exp(rng.normal(0, 1)), strength**m, strength ** (m - n))
    limit = max(abs(m), abs(m - n)) * math.sqrt(spread(share, np.log(strength)))
    assert math.sqrt(spread(share, np.log(damage))) <= limit * (1 + 1e-9) + 1e-9


@pytest.mark.parametrize("seed", range(200))
def test_worst(seed):
    """A stronger cast has less damage exactly if the weight of life is above 1 - m/n."""
    rng = generator(23, seed)
    n, m, time = rng.uniform(1, 12), rng.uniform(-3, 12), math.exp(rng.normal(0, 1))
    strength, q, c = math.exp(rng.normal(0, 0.2)), rng.uniform(-2, 3), rng.uniform(0, 2)
    damage = lambda t: c + t**q  # noqa: E731
    x = strength ** (-n) * time
    kappa = q * x**q / damage(x)
    log = lambda s: math.log(damage(s ** (-n) * time) / s ** (m - n))  # noqa: E731
    h = 1e-5
    slope = (log(strength * math.exp(h)) - log(strength * math.exp(-h))) / (2 * h)
    assert slope == pytest.approx(n * (1 - m / n - kappa), abs=1e-5)
    if abs(kappa - (1 - m / n)) > 1e-4:
        assert (slope < 0) == (kappa > 1 - m / n)


@pytest.mark.parametrize("seed", range(300))
def test_failure(seed):
    """The strengths near the two limits and far from them."""
    rng = generator(24, seed)
    damage, time = Slowing(rng), math.exp(rng.normal(0, 1))
    d, m = damage(time), rng.uniform(0.2, 10)
    n = m + rng.uniform(0.1, 6)
    low, high = d ** (1 / m), d ** (-1 / (n - m))
    strength = np.concatenate([np.exp(rng.normal(0, 1, 60)), low * np.exp(rng.normal(0, 0.01, 20))])
    strength = np.concatenate([strength, high * np.exp(rng.normal(0, 0.01, 20))])
    failed = damage.cast(time, strength**m, strength ** (m - n)) >= 1 + 1e-9
    assert np.all((strength <= low)[failed] | (strength >= high)[failed])


@pytest.mark.parametrize("seed", range(200))
def test_cancel(seed):
    """The exponents may have any sign. In every other case the power is the one that cancels."""
    rng = generator(26, seed)
    kinds, (n, m) = int(rng.integers(2, 7)), rng.uniform(-12, 12, 2)
    share, strength = rng.dirichlet(np.ones(kinds)), np.exp(rng.normal(0, 0.3, kinds))
    power = 1 - m / n if seed % 2 else rng.uniform(-3, 3)
    k, y = strength**m, strength ** (m - n)
    damage = 0.1 * (y / k * 5.0) ** power / y
    one, size = (math.sqrt(spread(share, np.log(x))) for x in (strength, damage))
    assert size == pytest.approx(abs(n * (1 - power) - m) * one, abs=1e-9)
    assert (size < 1e-9) == bool(seed % 2)


@pytest.mark.parametrize("seed", range(40))
def test_heldbar(seed):
    """Each cast relaxes along its own creep law, integrated over the logarithm of time. Late in the
    hold the damages of two casts are as their strengths to the power m / (n - 1)."""
    rng = generator(27, seed)
    n = rng.uniform(3, 12)
    m = rng.uniform(0.2, 0.7) * (n - 1)
    limit = 1 - m / (n - 1)
    first = rng.uniform(0.5, 2)
    ends = math.log(1e-9), math.log(1e6) / limit
    strengths, slope = np.exp(rng.normal(0, 0.1, 2)), 1e-2
    damage, weights = [], []
    for strength in strengths:

        def change(log_time, state, strength=strength):
            stress = math.exp(state[0])
            creep, wear = (stress / strength) ** n, (stress / strength) ** m
            return [-math.exp(log_time) * creep / stress, math.exp(log_time) * wear]

        start = [math.log(first), math.exp(ends[0]) * (first / strength) ** m]
        found = solve_ivp(change, ends, start, "LSODA", [ends[1] - slope, ends[1]], rtol=1e-9)
        damage.append(found.y[1, -1])
        weights.append(math.log(found.y[1, 1] / found.y[1, 0]) / slope)
    assert weights == pytest.approx([limit, limit], abs=1e-3)
    expected = (strengths[1] / strengths[0]) ** (m / (n - 1))
    assert damage[1] / damage[0] == pytest.approx(expected, rel=1e-3)
