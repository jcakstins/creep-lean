"""Tries to break every numbered statement as it is printed: `test_<key>` draws cases from the
printed conditions, all of them and no others, and checks the printed conclusion.

The probabilities are counted, not sampled: every order of the casts, or every draw from a small
population, is listed."""

import itertools
import math
from dataclasses import dataclass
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
    low, high = 1 - 6 * p * (1 - p) - 2 * (1 - p) ** 3, 1 - 6 * p * (1 - p)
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


@pytest.mark.parametrize("seed", range(200))
def test_normal(seed):
    """The failure probability, integrated over the creep rate, against the printed formula."""
    rng = generator(12, seed)
    median, alpha, beta = np.exp(rng.normal(0, 1)), *np.exp(rng.uniform(-3, 1, 2))
    z = np.linspace(-9, 9, 40001)

    def failure(rho):
        top = (math.log(median) + (alpha - beta * rho) * z) / (beta * math.sqrt(1 - rho**2))
        return np.trapezoid(norm.pdf(z) * norm.cdf(top), z)

    def printed(rho):
        return norm.cdf(math.log(median) / math.sqrt(alpha**2 + beta**2 - 2 * rho * alpha * beta))

    low, high = np.sort(rng.uniform(-0.98, 0.98, 2))
    assert failure(low) == pytest.approx(printed(low), abs=1e-6)
    assert failure(high) == pytest.approx(printed(high), abs=1e-6)
    assert (failure(high) - failure(low)) * (median - 1) >= -1e-6
