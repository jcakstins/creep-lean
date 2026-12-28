"""Tests of the results on untested casts, written from the printed text alone.

The author of these tests had seen neither the Lean statements nor the other tests."""

# ruff: noqa: B023  (each function is called in the pass of the loop that makes it)
import math
import random
from fractions import Fraction as Q
from itertools import pairwise, permutations, product


def jth_highest(xs, j):
    return sorted(xs, reverse=True)[j - 1]


def scores(rng, n):
    """n scores: any sign, with ties in about half of the cases, also all equal, also huge
    spread."""
    kind = rng.randrange(5)
    if kind == 0:
        return [Q(rng.randint(-2, 2)) for _ in range(n)]
    if kind == 1:
        return [Q(rng.randint(-(10**6), 10**6), rng.randint(1, 50)) for _ in range(n)]
    if kind == 2:
        return [Q(rng.choice([0, 1]))] * n
    if kind == 3:
        return [Q(10) ** rng.randint(-9, 9) for _ in range(n)]
    top = [Q(5)] * rng.randint(1, n)
    return top + [Q(rng.randint(-5, 5)) for _ in range(n - len(top))]


def test_next():
    """Exchangeable = mixture of random orders of fixed vectors; brute force over all orders, all j,
    all p."""
    rng = random.Random(1)
    n_cases = equal1 = equalp = 0
    for _ in range(400):
        m, p = rng.randint(1, 4), rng.randint(0, 3)
        if m + p > 6:
            continue
        # a mixture of up to three base vectors
        weights = [Q(rng.randint(1, 9)) for _ in range(rng.randint(1, 3))]
        total = sum(weights)
        above = [Q(0)] * (m + 1)
        least = Q(0)
        distinct = True
        for w in weights:
            base = scores(rng, m + p)
            distinct &= len(set(base)) == m + p
            orders = list(permutations(base))
            pr = w / total / len(orders)
            for x in orders:
                tested, un = x[:m], x[m:]
                least += pr * any(u > max(tested) for u in un)
                if p == 1:
                    for j in range(1, m + 1):
                        above[j] += pr * (un[0] > jth_highest(tested, j))
        assert least <= Q(p, m + p)
        equalp += p > 0 and least == Q(p, m + p)
        if distinct:
            assert least == Q(p, m + p)
        if p == 1:
            for j in range(1, m + 1):
                assert above[j] <= Q(j, m + 1), (m, j, above[j])
                equal1 += above[j] == Q(j, m + 1)
                if distinct:
                    assert above[j] == Q(j, m + 1)
        n_cases += 1
    assert n_cases > 300 and equal1 > 30 and equalp > 30


def test_next_large():
    """m and p up to 60: which cast is last (p = 1), and the count of subsets that hold every
    highest score."""
    rng = random.Random(2)
    for _ in range(600):
        m, p = rng.randint(1, 60), rng.randint(1, 60)
        x = scores(rng, m + 1)
        for j in {1, m, rng.randint(1, m)}:
            hits = sum(x[i] > jth_highest(x[:i] + x[i + 1 :], j) for i in range(m + 1))
            assert Q(hits, m + 1) <= Q(j, m + 1)
        z = scores(rng, m + p)
        r = z.count(max(z))
        prob = Q(math.comb(m + p - r, p - r), math.comb(m + p, p)) if r <= p else Q(0)
        assert prob <= Q(p, m + p)


def test_next_independent():
    """First sentence: independent draws from any finite population have a joint law that no order
    changes; also the bound."""
    rng = random.Random(3)
    for _ in range(60):
        n, m, p = rng.randint(1, 4), rng.randint(1, 3), rng.randint(1, 2)
        vals = list(dict.fromkeys(scores(rng, n)))
        w = [Q(rng.randint(1, 9)) for _ in vals]
        w = [a / sum(w) for a in w]
        law = {}
        for idx in product(range(len(vals)), repeat=m + p):
            law[tuple(vals[i] for i in idx)] = math.prod((w[i] for i in idx), start=Q(1))
        for perm in permutations(range(m + p)):
            assert all(law[tuple(x[i] for i in perm)] == q for x, q in law.items())
        pr = sum(q for x, q in law.items() if max(x[m:]) > max(x[:m]))
        assert pr <= Q(p, m + p)
        if p == 1:
            for j in range(1, m + 1):
                assert sum(q for x, q in law.items() if x[m] > jth_highest(x[:m], j)) <= Q(j, m + 1)


def test_confidence():
    """Finite populations with atoms, brute force over all m draws; epsilon in [0, 1], ends and the
    shares themselves."""
    rng = random.Random(4)
    tight = 0
    for _ in range(500):
        n, m = rng.randint(1, 5), rng.randint(1, 4)
        vals = list(dict.fromkeys(scores(rng, n)))
        w = [Q(rng.choice([1, 1, 2, 5, 50])) for _ in vals]
        w = [a / sum(w) for a in w]
        share = {v: sum((b for u, b in zip(vals, w, strict=False) if u > v), Q(0)) for v in vals}
        eps = [Q(0), Q(1), Q(rng.randint(0, 100), 100), *list(share.values())]
        eps += [max(Q(0), s - Q(1, 10**9)) for s in share.values()]
        for e in eps:
            pr = Q(0)
            for idx in product(range(len(vals)), repeat=m):
                if share[max(vals[i] for i in idx)] > e:
                    pr += math.prod((w[i] for i in idx), start=Q(1))
            assert pr <= (1 - e) ** m, (vals, w, e, m)
            tight += 0 < e < 1 and pr > (1 - e) ** m * Q(999, 1000)
    assert tight > 100


def test_confidence_mixed():
    """Uniform part plus an atom: F(x) = (1-a) x + a [x >= s] on [0, 1]; P(share > e) = F(q-)^m with
    q the quantile."""
    rng = random.Random(5)
    for _ in range(2000):
        a, s, e = (Q(rng.randint(0, 100), 100) for _ in range(3))
        m = rng.randint(1, 80)
        # {x : 1 - F(x) > e} = {x : F(x) < 1 - e}; its probability by hand
        c = 1 - e
        if a == 1:
            below = Q(0)  # only the atom, share above it is 0
        elif c <= (1 - a) * s:
            below = c  # inside the continuous part under the atom
        elif c <= (1 - a) * s + a:
            below = (1 - a) * s  # 1 - e falls in the jump
        else:
            below = c
        assert below**m <= (1 - e) ** m
        if a == 0:
            assert below == c  # continuous: equality


RULES = {
    "highest": lambda x: max(x),
    "second": lambda x: jth_highest(x, min(2, len(x))),
    "lowest": lambda x: min(x),
    "ten times the highest": lambda x: 10 * max(x),
    "sum of squares": lambda x: sum(a * a for a in x) + 7,
    "mean + 5 range": lambda x: sum(x, Q(0)) / len(x) + 5 * (max(x) - min(x)),
    "order matters": lambda x: 100 * x[0] - x[-1],
    "constant": lambda x: Q(1000),
    "negative": lambda x: -max(x),
    "larger for small scores": lambda x: 10**6 / min(x),
    "jumps": lambda x: 10**5 if int(sum(x)) % 3 == 0 else Q(-1),
}


def exceed(rule, pop, m):
    """P(next > limit) for a uniform population, by summation over all m + 1 draws."""
    hits = 0
    for x in product(pop, repeat=m):
        lim = rule(x)
        hits += sum(v > lim for v in pop)
    return Q(hits, len(pop) ** (m + 1))


def test_norule():
    """Every rule x m x eta: a population built from the rule alone reaches 1/(m+1) - eta; positive,
    finite."""
    cases = 0
    for name, rule in RULES.items():
        for m, etas in (
            (1, (Q(2), Q(1, 10), Q(1, 80))),
            (2, (Q(1, 6), Q(1, 30))),
            (3, (Q(1, 5), Q(1, 14))),
            (4, (Q(1, 10),)),
        ):
            for eta in etas:
                if name == "sum of squares" and eta < Q(1, 20):
                    continue  # the numbers double their digits in every step
                n = math.ceil(1 / (2 * eta))
                pop = [Q(1)]
                while len(pop) < n:
                    lim = max(rule(x) for x in product(pop, repeat=m))
                    pop.append(max(Q(lim), pop[-1]) + 1)
                assert all(v > 0 for v in pop)
                assert exceed(rule, pop, m) >= Q(1, m + 1) - eta
                cases += 1
    assert cases == 8 * len(RULES) - 2  # 1/80 and 1/30 are below 1/20


def test_norule_level_is_best():
    """Title: no level above 1/(m+1) can stand there, since the rule 'highest' never exceeds it."""
    rng = random.Random(6)
    for _ in range(300):
        m = rng.randint(1, 3)
        pop = [abs(v) + 1 for v in scores(rng, rng.randint(1, 6))]
        assert exceed(RULES["highest"], pop, m) <= Q(1, m + 1)


def curve(rng, depth=3):
    """A function with D not decreasing and D/t not increasing: a, b t, and their max, min and sum,
    nested."""
    if depth == 0 or rng.random() < 0.2:
        c = Q(rng.choice([0, 1, 1, 1, 1, 1])) * Q(rng.randint(1, 1000), rng.randint(1, 1000))
        return (lambda t: c) if rng.random() < 0.5 else (lambda t: c * t)
    f, g = curve(rng, depth - 1), curve(rng, depth - 1)
    op = rng.choice([max, min, lambda a, b: a + b])
    return lambda t: op(f(t), g(t))


def ratio(rng):
    return rng.choice(
        [Q(1), Q(rng.randint(1, 30), rng.randint(1, 30)), Q(10) ** rng.randint(-4, 4)]
    )


def test_untested():
    """Only the factors f are exchangeable: k and y of the last cast are chosen at will for the
    given f, each component too."""
    rng = random.Random(7)
    reached = 0
    for _ in range(1500):
        m = rng.randint(1, 8)
        f = [ratio(rng) for _ in range(m + 1)]
        comps = []
        for _ in range(rng.choice([1, 2, 7])):
            d, t = curve(rng), ratio(rng)
            ts = sorted(ratio(rng) for _ in range(6))
            assert all(d(a) <= d(b) and d(a) / a >= d(b) / b for a, b in pairwise(ts))
            comps.append((d, t))
        for j in range(1, m + 1):
            hits = 0
            for last in range(m + 1):  # every cast is the last one with probability 1/(m+1)
                lim = jth_highest(f[:last] + f[last + 1 :], j)
                worst = False
                for u in (Q(1), Q(0), Q(rng.randint(1, 99), 100)):
                    for swap in (False, True):
                        a, b = f[last], f[last] * (u if u else Q(1, 10**9))
                        k, y = (1 / a, 1 / b) if swap else (1 / b, 1 / a)
                        assert max(1 / k, 1 / y) == f[last]
                        worst |= any(d(y * t / k) / y > lim * d(t) for d, t in comps)
                hits += worst
            assert hits <= j, (f, j)
            reached += hits == j
    assert reached > 500


def test_untested_bar():
    """From the definitions: bar at constant strain, rate e v0, ductility y v0 L0, damage by
    quadrature, against f_(1) D."""
    from scipy.integrate import quad

    rng = random.Random(8)
    for _ in range(40):
        n, q = rng.uniform(1.5, 9), rng.uniform(0.5, 9)
        m = rng.randint(1, 6)
        k = [math.exp(rng.gauss(0, 1)) for _ in range(m + 1)]
        y = [math.exp(rng.gauss(0, 0.6)) for _ in range(m + 1)]
        T = 10 ** rng.uniform(-2, 3)

        def damage(ki, yi):
            e = yi / ki  # sigma' = -e sigma^n, sigma(0) = 1, 1/L0 = 0.1 sigma^q

            def s(t):
                return (1 + (n - 1) * e * t) ** (-1 / (n - 1))

            def r(x):
                return e * s(math.exp(x)) ** q * 0.1 / yi * math.exp(x)

            return quad(r, math.log(T) - 40, math.log(T), limit=400)[0]

        f = [max(1 / a, 1 / b) for a, b in zip(k, y, strict=False)]
        ref = damage(1, 1)
        for j in range(1, m + 1):
            hits = sum(
                damage(k[i], y[i]) > jth_highest(f[:i] + f[i + 1 :], j) * ref * (1 + 1e-7)
                for i in range(m + 1)
            )
            assert hits <= j
