"""Calculations on crack growth in early creep, before the creep is steady.

    uv run early_creep.py            compare the tables with results/, in about a minute on 4 cores
    uv run early_creep.py --write    write them

1. Is the formula of R5 for C(t) an upper value? A crack in a disc under antiplane shear is computed
   from the moment of loading.
2. Can Theorem 6 be broken? Random components with several cracks grow by the formula.
3. How much time does early creep cost? A plate with a crack in the middle, and the pipe of
   example.py."""

from __future__ import annotations

import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from calculix_life import Model, early
from common.results import Table, keep
from crack_life import in_steps
from example import MODULUS, OUTER, deck, pipe
from scipy import sparse
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.sparse.linalg import splu

GAUSS = (-(3**-0.5), 3**-0.5)
UNIT = np.eye(2)


def formula(ratio, power):
    """C(t)/C* of R5 for a ratio of creep strain to elastic strain."""
    return -1 / np.expm1(-power * np.log1p(ratio))


class Disc:
    """Half of a disc of radius 1 with a crack from the rim to the centre. The shear modulus is 1,
    the creep rate is |s|^(n-1) s, and the rim carries the shear stress sin(k angle)."""

    def __init__(self, n: float, k: float, around: int) -> None:
        self.n, self.inner = n, {3: 1e-8, 5: 1e-7}.get(n, 1e-5)
        out = round(around * np.log(1 / self.inner) / 6.5)
        x, angle = np.linspace(np.log(self.inner), 0, out + 1), np.linspace(0, np.pi, around + 1)
        i, j = (a.ravel() for a in np.meshgrid(np.arange(out), np.arange(around), indexing="ij"))
        first = i * (around + 1) + j
        self.nodes = np.stack([first, first + around + 1, first + around + 2, first + 1], 1)
        self.size, hx, ht = (out + 1) * (around + 1), x[1] - x[0], angle[1] - angle[0]
        self.free = np.flatnonzero(np.arange(self.size) % (around + 1) != 0)
        shape, weight, radius, turn = [], [], [], []
        for a in GAUSS:
            for b in GAUSS:
                r = np.exp(x[i] + hx * (1 + a) / 2)
                da = np.array([b - 1, 1 - b, 1 + b, -1 - b]) / (2 * hx)
                db = np.array([a - 1, -1 - a, 1 + a, 1 - a]) / (2 * ht)
                shape.append(np.stack([da / r[:, None], db / r[:, None]], 1))
                weight.append(r**2 * hx * ht / 4)
                radius.append(r)
                turn.append(angle[j] + ht * (1 + b) / 2)
        self.shape = np.stack(shape, 1)
        self.weight, self.r, self.angle = (np.stack(v, 1) for v in (weight, radius, turn))
        self.load = np.zeros(self.size)
        for b in GAUSS:
            pull = np.sin(k * (angle[:-1] + ht * (1 + b) / 2)) * ht / 4
            self.load[self.size - around - 1 : -1] += pull * (1 - b)
            self.load[self.size - around :] += pull * (1 + b)

    def strain(self, w):
        return np.einsum("egai,ei->ega", self.shape, w[self.nodes])

    def solve(self, respond, w, energy=None):
        """Newton's method. `respond` gives stress and tangent, `energy` guides the steps."""
        rows, cols = np.repeat(self.nodes, 4, 1).ravel(), np.tile(self.nodes, (1, 4)).ravel()
        for _ in range(200):
            stress, tangent = respond(self.strain(w))
            inner = np.einsum("egai,ega,eg->ei", self.shape, stress, self.weight)
            force = np.bincount(self.nodes.ravel(), inner.ravel(), minlength=self.size) - self.load
            if abs(force[self.free]).max() < 1e-9 * abs(self.load).max():
                return w, stress
            parts = np.einsum("egai,egab->egbi", self.shape, tangent * self.weight[..., None, None])
            stiff = np.einsum("egbi,egbj->eij", parts, self.shape)
            matrix = sparse.csc_matrix((stiff.ravel(), (rows, cols)), shape=(self.size,) * 2)
            step, length = np.zeros(self.size), 1.0
            step[self.free] = -splu(matrix[self.free][:, self.free]).solve(force[self.free])
            if energy:
                now, slope = energy(w), force @ step
                while energy(w + length * step) > now + 1e-4 * length * slope and length > 1e-6:
                    length /= 2
            w = w + length * step
        raise RuntimeError("no convergence")

    def release(self, stress, rate, density, low, high):
        """The energy release rate as an integral over the ring from `low` to `high`."""
        ring = np.where((self.r > low) & (self.r < high), -1 / np.log(high / low) / self.r, 0)
        ahead = rate[..., 0] * np.cos(self.angle) - rate[..., 1] * np.sin(self.angle)
        flux = stress[..., 0] * ahead - density * np.cos(self.angle)
        return 2 * float((flux * ring * self.weight).sum())

    def steady(self, w, m):
        def respond(g):
            a = np.sqrt((g**2).sum(-1) + 1e-30)[..., None, None]
            k = a ** (1 / m - 1)
            return k[..., 0] * g, k * (UNIT + (1 / m - 1) * g[..., None] * g[..., None, :] / a**2)

        def energy(v):
            a = np.sqrt((self.strain(v) ** 2).sum(-1) + 1e-30)
            return (a ** (1 / m + 1) * self.weight).sum() * m / (m + 1) - self.load @ v

        return self.solve(respond, w, energy)

    def history(self, steps: int) -> tuple[np.ndarray, np.ndarray]:
        """Times as multiples of G/C*, and C(t)/C*. The error of the time steps is first order."""
        n, near = self.n, (30 * self.inner, 300 * self.inner)
        w, elastic = self.solve(lambda g: (g, np.broadcast_to(UNIT, (*g.shape, 2))), 0 * self.load)
        g = self.release(elastic, elastic, (elastic**2).sum(-1) / 2, 1e-3, 1e-1)
        v = w
        for m in [*np.arange(1.5, n, 0.5), n]:
            v, slow = self.steady(v, m)
        size = np.sqrt((slow**2).sum(-1))
        rate = size[..., None] ** (n - 1) * slow
        c_star = self.release(slow, rate, n / (n + 1) * size ** (n + 1), 1e-3, 1e-1)
        times = np.geomspace(1e-9 if n > 5 else 1e-5, 30, steps)
        found, before, stress = [], 0.0, elastic
        for time in times * g / c_star:
            dt, old, start, before = time - before, stress, w, time

            def respond(strain, dt=dt, old=old, start=start):
                trial = old + strain - self.strain(start)
                whole = np.sqrt((trial**2).sum(-1))
                y = np.minimum(whole, (whole / dt) ** (1 / n))
                for _ in range(60):
                    y = y - (y + dt * y**n - whole) / (1 + dt * n * y ** (n - 1))
                k, h = y / whole, 1 / (1 + dt * n * y ** (n - 1))
                way = trial / whole[..., None]
                turn = (h - k)[..., None, None] * way[..., None] * way[..., None, :]
                return k[..., None] * trial, k[..., None, None] * UNIT + turn

            w, stress = self.solve(respond, w)
            rate, size = self.strain(w - start) / dt, np.sqrt((stress**2).sum(-1))
            found.append(self.release(stress, rate, n / (n + 1) * size ** (n + 1), *near))
        return times, np.array(found) / found[-1]


RIM = {0.5: "sin(θ/2)", 1.0: "sin θ"}  # the shear stress on the rim


def tip_row(case: tuple[float, float]) -> list:
    n, k = case
    disc, steps = Disc(n, k, 24), 65 if n < 9 else 100
    times, coarse = disc.history(steps)
    ratio = 2 * disc.history(2 * steps - 1)[1][::2] - coarse  # twice the steps change it by 0.3 %
    used = (times > 1e-3) & (ratio > 1.01)
    times, ratio = times[used], ratio[used]
    over = (ratio / formula(times, n + 1)).max()
    needed = (times / np.expm1(-np.log1p(-1 / ratio) / (n + 1))).max()
    return [n, RIM[k], over, needed]


def grow(q, power, speed, release, state, end, primary=(0.0, 0.5)):
    """The cracks grow by the law of R5, with the creep strain that is there. `release` gives C* of
    each front, `state` the elastic strain and the rate of the creep strain. `end` is the area at
    which the run stops. `primary` = (a, p): the creep rate is 1 + (a/t)^p times the secondary one.
    Gives time, creep time H, areas of the fronts, and the greatest H over the strain ratio."""
    a, p = primary

    def creep(t):
        return t + a**p * t ** (1 - p) / (1 - p)

    def change(u, y):
        t = max(u, 1e-300) ** (1 / (1 - q))
        elastic, rate = state(y[:-1])
        strain = max(y[-1], 1e-9 * rate * creep(t))
        more = 1 + (a / t) ** p
        c = more * release(y[:-1]) * formula(strain / elastic, power)
        dt = t**q / (1 - q)
        return np.append(speed * c**q * dt, more * rate * dt)

    def full(_, y):
        return y[:-1].sum() - end

    full.terminal = True
    fronts = len(speed)
    start = 1e-7 * (end / (speed * release(np.zeros(fronts)) ** q).sum()) ** (1 - q)
    _, rate = state(np.zeros(fronts))
    first = np.append(np.zeros(fronts), rate * creep(start ** (1 / (1 - q))))
    run = solve_ivp(change, (start, np.inf), first, events=full, rtol=1e-9, atol=1e-13)
    time = run.t ** (1 / (1 - q))
    ratio = [creep(t) * state(y[:-1])[0] / y[-1] for t, y in zip(time, run.y.T, strict=True)]
    return time, creep(time), run.y[:-1], max(ratio)


def random_case(seed: int) -> tuple[float, float]:
    """A random component with up to five fronts. The guaranteed time over the time, for many steps
    and for few."""
    rng = np.random.default_rng(seed)
    fronts, bars, n, q = (
        rng.integers(1, 6),
        rng.integers(1, 4),
        rng.uniform(2, 12),
        rng.uniform(0.3, 0.9),
    )
    weight, size = rng.uniform(0, 1, (bars, fronts)), rng.uniform(0.1, 1, bars)
    growth, speed = 10 ** rng.uniform(-2, 2), rng.uniform(0.2, 1, fronts)
    speed[rng.integers(fronts)] = 1
    end = 0.6 / weight.max()
    power = 1 / (1 - q) + rng.choice([0, rng.uniform(0, 8)])

    def rest(a):
        return np.maximum(1 - weight @ a, 0.1)  # it stays above 0.4 until the end

    def release(a):
        return weight.T @ (size * rest(a) ** -(n + 1))

    def omega(a):
        return size @ rest(a) ** -n / n

    steady = end / (growth * speed.sum() * release(np.full(fronts, end / 2 / fronts)).mean() ** q)
    modulus = 1 / (steady * 10 ** rng.uniform(-3, 0.5))

    def state(a):
        stress = 1 / rest(a).min()
        return stress / modulus, stress**n

    primary = (steady * rng.choice([0, 10 ** rng.uniform(-3, 0)]), rng.uniform(0.2, 0.8))
    _, creep, areas, late = grow(q, power, growth * speed, release, state, end, primary)
    area, rise = areas.sum(axis=0), np.array([omega(a) for a in areas.T])
    found = []
    large = np.flatnonzero(area > 1e-3 * end)  # below, the rise of the power is lost in rounding
    for some in (
        np.r_[0, large],
        np.r_[0, large[np.linspace(0, len(large) - 1, 4).astype(int)[1:]]],
    ):
        least = in_steps(np.r_[0, area[some[1:]]], np.r_[omega(0 * speed), rise[some[1:]]],
                         fronts, q) / growth  # fmt: skip
        found.append(early(least, late, q) / creep[-1])
    return found[0], found[1]


def stage(text: str, share: float) -> np.ndarray:
    """The creep power of the model from both sides, and that for the exponent 1, which is the
    elastic energy for the modulus 1 at constant volume."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "stage.inp"
        path.write_text(text, encoding="utf-8")
        model = Model.read(path)
    return np.array([*model.bounds(share=share)[:2], *model.bounds(1.0, share=share)[:2]])


def plate(n: float, length: float) -> str:
    x, y = np.linspace(0, 1, 21), np.linspace(0, 0.5, 11)
    return deck("CPS8R", x, y, lambda a: abs(a - 0.5) < length / 2 - 1e-9, 1, n, 1.0)


CASES = 1000
LENGTHS = np.linspace(0.1, 0.6, 6)
Q = 0.7  # below n/(n+1) for all n in the table


def plate_rows(n: float, found: np.ndarray) -> list[list[float]]:
    """The crack in the plate grows from 0.1 to 0.6. The reference stress is that of the limit
    load."""
    lower, upper = 2 * found[:, 0], 2 * found[:, 1]
    middle = CubicSpline(LENGTHS - 0.1, np.log((lower + upper) / 2))

    def release(a):
        x = np.clip(a.sum(), 0, 0.5)
        return np.full(2, np.exp(middle(x)) * middle(x, 1))

    x = np.linspace(0, 0.5, 4001)
    steady = np.trapezoid((np.exp(middle(x)) * middle(x, 1)) ** -Q, x) / 2
    least = in_steps(LENGTHS - 0.1, np.array([lower[0], *upper[1:]]), 2, Q)
    rows = []
    for part in (0.01, 0.03, 0.1, 0.3):
        first = 1 / 0.9
        modulus = first ** (1 - n) / (part * steady)

        def state(a, modulus=modulus):
            stress = 1 / (0.9 - np.clip(a.sum(), 0, 0.5))
            return stress / modulus, stress**n

        time, _, _, late = grow(Q, 1 / (1 - Q), np.ones(2), release, state, 0.5)
        safe = 1 / 0.4 / modulus / first**n  # elastic strain at the end, creep rate at the start
        assert late <= safe
        times = [least, time[-1], early(least, safe, Q), early(least, late, Q)]
        rows.append([n, part, *(time / steady for time in times)])
    return rows


def pipe_time(found: np.ndarray | None = None) -> float:
    """An estimate of the redistribution time of the pipe: the slope of the elastic energy over that
    of the creep power, for a crack that grows from 4 to 6 mm."""
    if found is None:
        found = np.array([stage(pipe(depth), 0.01) for depth in (4, 6)])
    creep, elastic = found[:, :2].mean(axis=1), found[:, 2:].mean(axis=1) / MODULUS
    return float(np.diff(elastic)[0] / np.diff(creep)[0])


# growth in mm/h for C* in MJ/m2h, and the exponent. The ductility is 0.026
LAWS = {
    "3 (C*)^0.85 / ductility, times 50 for plane strain": (50 * 3 / 0.026, 0.85),
    "3 (C*)^0.85 / ductility, plane stress": (3 / 0.026, 0.85),
    "upper line of the long tests of Mehmanparast et al. (2016)": (1.83 * 9, 0.73),
}


def pipe_rows(found: np.ndarray) -> list[list]:
    """The least times to a depth of 16 mm, for depths of 4, 6, 8, 12 and 16 mm in the files."""
    late, files, tip = pipe_time(found[:2]), [0, 2, 3, 4], OUTER - 4
    area = np.pi * (tip**2 - (OUTER - np.array([4, 8, 12, 16])) ** 2)
    power, rows = 2 * np.r_[found[0, 0], found[files[1:], 1]], []
    for name, (growth, q) in LAWS.items():
        constant = growth / 1000**q  # for C* in N/(mm h)
        least = in_steps(area, power, 2 * np.pi * tip, q) / constant
        times = least, early(least, late, q), early(least, 2 * late, q)
        rows.append([name, constant, q, late, *times])
    return rows


def random_components(found: np.ndarray) -> str:
    """What the record of the work says about the random components."""
    (many, few), (many_middle, few_middle) = found.max(0), np.median(found, 0)
    return (
        f"In {len(found)} random components the guaranteed time was at most {many:.4f} of the time "
        f"that the cracks needed. The middle value was {many_middle:.3f}. With three steps these "
        f"are {few:.2f} and {few_middle:.3f}."
    )


def tables(tips: list, plates: np.ndarray, pipes: np.ndarray) -> dict[str, Table]:
    share = "over the computed time in steady creep"
    return {
        "formula-at-tip": Table(
            "C(t) of a crack in a disc under antiplane shear from the moment of loading, over the "
            "formula of R5, and the redistribution time with which the formula is not exceeded",
            {
                "n": "none",
                "stress on the rim": "",
                "highest C(t) over the formula": "none",
                "redistribution time needed": "G/C*",
            },
            tips,
        ),
        "early-creep-plate": Table(
            "A plate with one crack in the middle that grows from 0.1 to 0.6 of the width, with "
            f"early creep, q = {Q}",
            {
                "n": "none",
                "redistribution time at the start": "computed time in steady creep",
                f"least time in steady creep {share}": "none",
                f"computed time with early creep {share}": "none",
                f"least time, redistribution time from the ends, {share}": "none",
                f"least time, shortest redistribution time, {share}": "none",
            },
            [
                row
                for n, found in zip((3, 5, 10), plates, strict=True)
                for row in plate_rows(n, found)
            ],
        ),
        "early-creep-pipe": Table(
            "Least time in which the ring crack in the pipe of example.py grows from 4 to 16 mm",
            {
                "growth law": "",
                "D": "mm/h per (N/(mm h))^q",
                "q": "none",
                "redistribution time": "h",
                "least time in steady creep": "h",
                "least time with early creep": "h",
                "least time with twice the redistribution time": "h",
            },
            pipe_rows(pipes),
        ),
    }


def main() -> None:
    plates = [(plate(n, length), 0.01) for n in (3.0, 5.0, 10.0) for length in LENGTHS]
    with Pool(4) as pool:
        tips = pool.map_async(tip_row, [(n, k) for n in (10, 5, 3) for k in (1.0, 0.5)], 1)
        stages = pool.starmap_async(stage, plates, 1)
        pipes = pool.starmap_async(stage, [(pipe(d), 0.01) for d in (4, 6, 8, 12, 16)], 1)
        random = np.array(pool.map(random_case, range(CASES), 10))
        plates = np.array(stages.get()).reshape(3, len(LENGTHS), 4)
        found = tables(tips.get()[::-1], plates, np.array(pipes.get()))
    print(random_components(random), "\n")
    keep(__file__, found, "--write" in sys.argv)


if __name__ == "__main__":
    main()
