"""Tests of mixed.py on a small group: the integral over m and d, and the search."""

import numpy as np
from mixed import Likelihood
from model import EFFECTS, Group


def group(rng, heats=6, tests=7):
    """Lives of heats with a curve of the fourth degree, each heat at three temperatures."""
    heat = np.repeat([f"heat {i}" for i in range(heats)], tests)
    stress = np.exp(rng.uniform(np.log(60), np.log(250), len(heat)))
    kelvin = np.tile([823.0, 848.0, 873.0], len(heat))[: len(heat)]
    out = Group(heat, stress, kelvin, np.zeros(len(heat)), degree=4)
    wave = -4 * out.x + 6 * out.x**3 - 300 * out.z * 0.02  # not monotonic in the range of the data
    out.y = wave + 0.3 * rng.standard_normal(len(heat))
    return out


def point(model, lives, m, d):
    """A place of the search with independent constants and a curve that turns."""
    beta = np.zeros(len(lives.powers))
    for power, value in {(1, 0): -4.0, (3, 0): 6.0, (0, 1): -6.0}.items():
        beta[lives.powers.index(power)] = value
    cov = np.diag([0.5, m, 20.0, d]) ** 2
    index = [EFFECTS.index(e) for e in model.effects]
    return model.point(beta, 0.3, cov[np.ix_(index, index)], model.effects)


def direct(model, lives, place, reach=7.0, number=561):
    """-2 ln L by the rule of the trapezoid over m and d, with the normal density of each heat."""
    beta, sigma, low = model.split(place)
    line = np.linspace(-reach, reach, number)
    c = np.stack([g.ravel() for g in np.meshgrid(line, line, indexing="ij")])
    m, d = low[:2, :2] @ c
    d, mean, answer = np.maximum(d, -0.95), low[2:, :2] @ c, 0.0
    for first, count in zip(model.first, model.number, strict=True):
        own = slice(first, first + count)
        x, z, kq = model.x[own], model.z[own], model.line[own]
        u = (1 + d) * (x[:, None] - m)
        terms = zip(model.powers, beta, strict=True)
        value = sum(b * u**i * z[:, None] ** j for (i, j), b in terms)
        rest = lives.y[model.order][own][:, None] - value - kq @ mean
        cov = sigma**2 * np.eye(count) + kq @ low[2:, 2:] @ low[2:, 2:].T @ kq.T
        height = (rest * np.linalg.solve(cov, rest)).sum(0) + (c**2).sum(0)
        scale = np.linalg.slogdet(2 * np.pi * cov)[1] + 2 * np.log(2 * np.pi)
        top = -height.min() / 2
        area = np.exp(-height / 2 - top).sum() * (line[1] - line[0]) ** 2
        answer += scale - 2 * (top + np.log(area))
    return answer


def test_integral():
    """The value is the integral, also if a curve fits the tests of a heat in two ways."""
    for seed in range(4):
        lives = group(np.random.default_rng(seed))
        model = Likelihood(lives, "kmqd", joint=True)
        model.rule(61)
        place = point(model, lives, m=0.5, d=0.3)
        value = model.value(place, lives.y[model.order])[0]
        assert abs(value - direct(model, lives, place)) < 0.02


def test_most_probable():
    """No place of a fine grid is more probable than the one that is found."""
    lives = group(np.random.default_rng(5))
    model = Likelihood(lives, "kmqd", joint=True)
    beta, sigma, low = model.split(point(model, lives, m=0.5, d=0.3))
    y = lives.y[model.order]
    found = model.height(y, beta, sigma, low, model.middle(y, beta, sigma, low))[:, 0]
    line = np.linspace(-6, 6, 121)
    grid = np.stack([g.ravel() for g in np.meshgrid(line, line, indexing="ij")])
    c = np.repeat(grid[:, None, :], len(model.first), 1)
    assert (found <= model.height(y, beta, sigma, low, c).min(1) + 1e-6).all()


def test_gradient():
    """The gradient agrees with differences of the value."""
    lives = group(np.random.default_rng(6))
    model = Likelihood(lives, "kmqd", joint=True)
    place, y = point(model, lives, m=0.2, d=0.1), lives.y[model.order]
    gradient = model.value(place, y)[1]
    for i in range(len(place)):
        step = 1e-5 * (np.arange(len(place)) == i)
        change = model.value(place + step, y)[0] - model.value(place - step, y)[0]
        assert abs(change / 2e-5 - gradient[i]) < 1e-2 * (1 + abs(gradient[i]))


def test_not_above_the_start():
    """A search never ends above its first place, so that a larger model is never the worse one."""
    lives = group(np.random.default_rng(7))
    small, large = (Likelihood(lives, e, joint=True) for e in ("kmq", "kmqd"))
    first = small.best(lives.y, [point(small, lives, m=0.2, d=0.1)])
    beta, sigma, _ = small.split(first[1])
    start = large.point(beta, sigma, small.covariance(first[1]), EFFECTS)
    large.rule(61)
    value = large.value(start, lives.y[large.order])[0]
    assert large.best(lives.y, [start])[0] <= value + 1e-6


def test_search():
    """20 of 24 random first places lead to the same value, and each value is that of its place."""
    reached = 0
    for seed in range(4):
        lives, rng = group(np.random.default_rng(seed)), np.random.default_rng(100 + seed)
        model = Likelihood(lives, "kmq", joint=bool(seed % 2))
        model.rule(61)
        ends = []
        for _ in range(6):
            beta = rng.normal(0, 3, len(lives.powers))
            sd = np.exp(rng.normal([0, -0.5, 3], 1.0))
            value, place = model.search(lives.y, model.point(beta, 0.1, np.diag(sd) ** 2, "kmq"))
            assert abs(value - model.value(place, lives.y[model.order])[0]) < 1e-6
            ends.append(value)
        reached += sum(v < min(ends) + 0.05 for v in ends)
    assert reached >= 20
