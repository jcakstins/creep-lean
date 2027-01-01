"""Calculations with growing cracks: does the guaranteed life hold, and how close is it?

The body is a plate of width 1 in plane stress and in steady power-law creep, under a constant
load, with ends that stay straight. The nominal stress is 1 and the creep rate at that stress is 1.
The cell is 0 < y < height, with mirror symmetry on both planes, and cracks lie on these planes.
Every crack tip moves at `v = C*^q`. C* of a tip is a domain integral. The creep power comes from
the rate at which the ends part. When a tip is part of the way through an element, the creep power
of that part is C* times its length. All other creep powers are computed without C*.

    uv run crack_life.py            compare the tables with results/, in ten minutes on 4 cores
    uv run crack_life.py --write    write them

On another type of processor three numbers of cracks on parallel planes with n = 10 change by more
than the comparison allows, the largest by 0.0001. The comparison then fails.
"""

import sys
from multiprocessing import Pool

import numpy as np
from common.results import Table, keep, load, rounded
from scipy import sparse
from scipy.interpolate import CubicSpline
from scipy.sparse.linalg import splu

Q = 0.85  # exponent of the growth law
LEAST = 4  # cracks that are closer than this many elements join
STOP = 0.6  # a run ends when the cracks take this share of a plane
SHAPE = 4 / 3 * np.array([[1, 0.5, 0], [0.5, 1, 0], [0, 0, 0.25]])  # equivalent rate, plane stress

# cracks (start, end) in hundredths of the width, on y = 0 and on y = height
CASES = {
    "one at an edge": ([(0, 15)], []),
    "one in the middle": ([(42, 58)], []),
    "two of unequal length": ([(20, 26), (34, 50)], []),
    "one at an edge, one inside": ([(0, 10), (40, 52)], []),
    "five small": ([(8, 13), (24, 30), (45, 49), (62, 70), (84, 89)], []),
    "two on parallel planes": ([(20, 36)], [(55, 71)]),
    "four on parallel planes": ([(5, 12), (50, 62)], [(28, 36), (80, 90)]),
}


class Plate:
    def __init__(self, n, height, nx, two_planes=False):
        self.n, self.height, self.nx, self.h = n, height, nx, 1 / nx
        top = height / 2 if two_planes else height
        y, d = [0.0], self.h
        while y[-1] < top - 1e-12:
            y.append(y[-1] + d)
            d *= 1.12 if len(y) > 9 else 1
        y = np.array(y) * top / y[-1]
        self.y = np.concatenate([y, height - y[-2::-1]]) if two_planes else y
        self.x, self.ny = np.linspace(0, 1, nx + 1), len(self.y) - 1
        i, j = (k.ravel() for k in np.meshgrid(np.arange(nx), np.arange(self.ny), indexing="ij"))
        node = [self.node(i, j), self.node(i + 1, j), self.node(i + 1, j + 1), self.node(i, j + 1)]
        self.nodes = np.stack(node, 1)
        self.dofs = np.stack([2 * self.nodes, 2 * self.nodes + 1], 2).reshape(len(i), 8)
        self.size, self.u = 2 * (nx + 1) * (self.ny + 1), None
        hy = np.diff(self.y)[j]
        self.area, self.points, g = self.h * hy / 4, [], 3**-0.5
        for a, b in [(-g, -g), (-g, g), (g, -g), (g, g)]:
            grad = np.zeros((len(i), 4, 2))
            grad[:, :, 0] = np.array([b - 1, 1 - b, 1 + b, -1 - b]) / 2 / self.h
            grad[:, :, 1] = np.array([a - 1, -1 - a, 1 + a, 1 - a]) / 2 / hy[:, None]
            strain = np.zeros((len(i), 3, 8))
            strain[:, 0, 0::2] = strain[:, 2, 1::2] = grad[:, :, 0]
            strain[:, 1, 1::2] = strain[:, 2, 0::2] = grad[:, :, 1]
            self.points.append((strain, grad))
        self.rows = np.repeat(self.dofs, 8, 1).ravel()
        self.cols = np.tile(self.dofs, (1, 8)).ravel()

    def node(self, i, j):
        return i * (self.ny + 1) + j

    def respond(self, rate, n):
        """Dissipation potential, stress and tangent."""
        a = rate @ SHAPE
        q = np.sqrt(np.einsum("ei,ei->e", a, rate) + 1e-16)
        k = q ** (1 / n - 1)
        tangent = ((1 / n - 1) * k / q**2)[:, None, None] * a[:, :, None] * a[:, None, :]
        return n / (n + 1) * k * q**2, k[:, None] * a, k[:, None, None] * SHAPE + tangent

    def assemble(self, u, n, tangent=True):
        energy, force = 0.0, np.zeros((len(self.nodes), 8))
        stiff = np.zeros((len(self.nodes), 8, 8))
        for b, _ in self.points:
            w, s, c = self.respond(np.einsum("eij,ej->ei", b, u[self.dofs]), n)
            energy += w @ self.area
            force += np.einsum("eji,ej,e->ei", b, s, self.area)
            if tangent:
                stiff += np.swapaxes(b, 1, 2) @ (c * self.area[:, None, None]) @ b
        return energy, np.bincount(self.dofs.ravel(), force.ravel(), minlength=self.size), stiff

    def load(self, low, high):
        """Load when the ends part at the unit mean strain rate. `low` and `high` say which nodes
        of the two planes are not cracked."""
        fixed = np.zeros(self.size, bool)
        axial = fixed[1::2].reshape(self.nx + 1, -1)
        axial[:, 0], axial[:, -1] = low, high
        k = int(np.flatnonzero(high)[0])
        pin = 2 * self.node(k, self.ny)
        fixed[pin] = True
        ladder = [self.n]
        if self.u is None:
            x, y = np.meshgrid(self.x, self.y, indexing="ij")
            self.u = np.zeros(self.size)
            self.u[0::2], self.u[1::2] = -(x.ravel() - self.x[k]) / 2, y.ravel()
            ladder = [m for m in (1, 2, 3, 5, 7) if m < self.n] + ladder
        u, free = self.u.copy(), np.flatnonzero(~fixed)
        u[0::2] -= u[pin]
        for n in ladder:
            for _ in range(80):
                energy, force, stiff = self.assemble(u, n)
                matrix = sparse.csc_matrix(
                    (stiff.ravel(), (self.rows, self.cols)), shape=(self.size, self.size)
                )[free][:, free]
                step, length = np.zeros(self.size), 1.0
                options = {"SymmetricMode": True}
                factor = splu(matrix, "MMD_AT_PLUS_A", diag_pivot_thresh=0.0, options=options)
                step[free] = -factor.solve(force[free])
                slope = force @ step
                while length > 1e-4 and (
                    self.assemble(u + length * step, n, False)[0] > energy + 1e-4 * length * slope
                ):
                    length /= 2
                u += length * step
                if -slope < 1e-10 * energy:
                    break
            else:
                raise RuntimeError("no convergence")
        self.u = u
        return self.assemble(u, self.n, False)[1][1::2].reshape(self.nx + 1, -1)[:, -1].sum()

    def release(self, node, direction, plane, room):
        """C* of a tip at the unit mean strain rate, by the domain integral on two boxes."""
        up = self.y if plane == 0 else self.height - self.y
        x, y = np.meshgrid(self.x, up, indexing="ij")
        values = []
        for reach in (0.95 * room, 0.7 * room):
            box = np.maximum(abs(x - self.x[node]), y) / reach
            weight, total = np.clip(2 * (1 - box), 0, 1).ravel(), 0.0
            for b, grad in self.points:
                w, s, _ = self.respond(np.einsum("eij,ej->ei", b, self.u[self.dofs]), self.n)
                slope = np.einsum("eia,ei->ea", grad, weight[self.nodes])
                along = [
                    np.einsum("ei,ei->e", grad[:, :, 0], self.u[2 * self.nodes + k]) for k in (0, 1)
                ]
                flux_x = s[:, 0] * along[0] + s[:, 2] * along[1] - w
                flux_y = s[:, 2] * along[0] + s[:, 1] * along[1]
                total += (flux_x * slope[:, 0] + flux_y * slope[:, 1]) @ self.area
            values.append(2 * direction * total)  # the cell is half of the body at each crack
        return float(np.mean(values))


def grow(n, height, low, high, nx):
    """Let all cracks grow. A tip keeps its speed while it crosses an element. Columns: time, grown
    length, number of tips, creep power, sum of C* times new length, cracked share of the plane
    y = 0, rise of the creep power when cracks join, and length that was cut by joining."""
    plate = Plate(n, height, nx, bool(high))
    cracks = [[list(c) for c in low], [list(c) for c in high]]
    done, rows, last = {}, [], None  # done: grown share of the element ahead of each tip
    time = grown = released = jumps = joining = 0.0

    def whole(plane):
        nodes = np.ones(nx + 1, bool)
        for a, b in cracks[plane]:
            nodes[a + (a > 0) : b + (b == nx)] = False
        return nodes

    while True:
        before = [[tuple(c) for c in p] for p in cracks]
        for p in cracks:
            for c in p:
                c[0] = 0 if c[0] < LEAST else c[0]
                c[1] = nx if c[1] > nx - LEAST else c[1]
            p.sort()
            k = 0
            while k < len(p) - 1:
                if p[k + 1][0] - p[k][1] < LEAST:
                    p[k][1] = max(p[k][1], p.pop(k + 1)[1])
                else:
                    k += 1
        after = [[tuple(c) for c in p] for p in cracks]
        joined = before != after
        joining += sum(b - a for p in after for a, b in p) / nx
        joining -= sum(b - a for p in before for a, b in p) / nx
        cut = [sum(b - a for a, b in p) / nx for p in cracks]
        tips = [
            (p, k, e)
            for p in (0, 1)
            for k, c in enumerate(cracks[p])
            for e in (0, 1)
            if 0 < c[e] < nx
        ]
        if max(cut) > STOP or not tips:
            return np.array(rows)
        load = plate.load(whole(0), whole(1))
        power = 2 * height * load**-n / (n + 1)
        if joined and last:
            jumps += power - last
        c_star = []
        for p, k, e in tips:
            here = cracks[p][k][e]
            others = [x for c in cracks[p] for x in c if x != here] + [0, nx]
            far = (0.45 if high else 0.9) * height * nx
            room = min([abs(here - x) for x in others if x != here] + [12 * nx / 100, far]) / nx
            c_star.append(plate.release(here, 2 * e - 1, p, room) * load ** -(n + 1))
        c_star = np.array(c_star)
        key = [(p, cracks[p][k][e], e) for p, k, e in tips]
        share = np.array([done.get(x, 0.0) for x in key])
        # the plate sees whole elements only: add the power of the growth inside them
        total = power + c_star @ share / nx
        rows.append((time, grown, len(tips), total, released, cut[0], jumps, joining))
        speed, ahead = c_star**Q, (1 - share) / nx
        dt = (ahead / speed).min()
        time, grown = time + dt, grown + speed.sum() * dt
        released += (c_star * speed).sum() * dt
        done, last = {}, power
        for (p, k, e), left, v, c in zip(tips, ahead, speed, c_star, strict=True):
            share = 1 - (left - v * dt) * nx
            if share > 1 - 1e-9:
                cracks[p][k][e] += 2 * e - 1
                share, last = 0.0, last + c / nx
            done[(p, cracks[p][k][e], e)] = share


def one_step(area, rise, tips):
    """Theorem 1, solved for the time, with D = 1."""
    return area ** (1 + Q) / (tips * rise**Q)


def in_steps(area, power, tips, q=Q):
    """Theorem 2 with D = 1 for the best choice of the steps: the lower convex hull of the
    points."""
    hull = [(area[0], power[0])]
    for a, p in zip(area[1:], power[1:], strict=True):
        while len(hull) > 1 and (p - hull[-1][1]) * (hull[-1][0] - hull[-2][0]) <= (
            hull[-1][1] - hull[-2][1]
        ) * (a - hull[-1][0]):
            hull.pop()
        hull.append((a, p))
    d = np.diff(np.array(hull), axis=0)
    return float((d[:, 0] * (d[:, 1] / d[:, 0]) ** -q).sum() / tips)


def strips(n, height, cut):
    """Theorem 3a: uniform stress in the uncracked strips, over the whole length."""
    return 2 * height * (1 - cut) ** -n / (n + 1)


def local(n, height, cut, edges):
    """Upper bound from a stress field that differs from the uniform one only near the cracks:
    syy = 1 + (s - 1) f(y), sxy = -f' S, sxx = f'' R with S' = s - 1, R' = S. Here s is the stress
    on the crack plane, f = 1 - 3 (y/h)^2 + 2 (y/h)^3, and h is the best of 40 heights."""
    m = 500  # a grid three times finer changes the guaranteed time by less than 0.1 %
    x, y = (np.arange(m) + 0.5) / m, (np.arange(60) + 0.5) / 60
    crack = abs(x - 0.5) > (1 - cut) / 2 if edges else abs(x - 0.5) < cut / 2
    s = np.where(crack, 0, 1 / (~crack).mean())
    first = np.cumsum(s - 1) / m - (s - 1) / 2 / m
    second = np.cumsum(first) / m
    assert abs(first[-1]) < 5e-3 and abs(second[-1]) < 5e-3  # no traction on the free sides
    best = strips(n, height, cut)
    for h in np.geomspace(0.05, height, 40):
        a = 1 + np.outer(s - 1, 1 - 3 * y**2 + 2 * y**3)
        shear = np.outer(first, 6 * y - 6 * y**2) / h
        b = np.outer(second, 12 * y - 6) / h**2
        inside = ((a * a + b * b - a * b + 3 * shear**2) ** ((n + 1) / 2)).mean()
        best = min(best, 2 * (h * inside + height - h) / (n + 1))
    return best


def many(job):
    name, n, height, nx = job
    r = grow(n, height, *([(a * nx // 100, b * nx // 100) for a, b in p] for p in CASES[name]), nx)
    time, area, power, tips = r[:, 0], r[:, 1], r[:, 3], int(r[:, 2].max())
    rise = power[1:] - power[0]
    balance = r[1:, 4] / (rise - r[1:, 6])
    single = one_step(area[1:], rise, tips) / time[1:]
    used = np.append(np.diff(area) > 1e-12, True)  # after a join: the higher power
    used[0] = True
    steps = in_steps(area[used], power[used], tips) / time[-1]
    limit = None
    if not CASES[name][1]:
        start = r[0, 5] + r[-1, 7]  # length cut by joining counts as cracked from the start
        fine = np.linspace(0, area[-1], 2001)
        upper = strips(n, height, start + fine)
        upper[0] = strips(n, height, 0)
        limit = in_steps(fine, upper, tips) / time[-1]
        assert (power <= strips(n, height, start + area) * (1 + 1e-9)).all()
    return [name, tips, n, nx, balance.min(), balance.max(), single.max(), single[-1], steps, limit]


CUTS = np.array([0.10, 0.14, 0.18, 0.22, 0.26, 0.32, 0.38, 0.44, 0.50, 0.56, 0.60])


def symmetric(job):
    """One crack in the middle, or two equal ones at the edges: two tips that move alike."""
    edges, n, height, cut = job
    nx, half = 100, round(cut * 50)
    whole = np.ones(nx + 1, bool)
    if edges:
        whole[:half] = whole[nx - half + 1 :] = False
    else:
        whole[50 - half + 1 : 50 + half] = False
    plate = Plate(n, height, nx)
    load = plate.load(whole, np.ones(nx + 1, bool))
    room = min(0.12, (1 - cut) / 2, cut / 2)
    c_star = plate.release(half if edges else 50 + half, 1, 0, room)
    return 2 * height * load**-n / (n + 1), c_star * load ** -(n + 1)


def shapes(job):
    (edges, n, height), values = job
    power, c_star = np.array(values).T
    fine, zero = np.linspace(CUTS[0], CUTS[-1], 201), strips(n, height, 0)
    c_star = np.exp(CubicSpline(CUTS, np.log(c_star))(fine))
    exact = np.exp(CubicSpline(CUTS, np.log(power))(fine))
    life = np.trapezoid(c_star**-Q, fine) / 2
    near = np.array([local(n, height, c, edges) for c in fine])
    assert (near >= 0.999 * exact).all()
    least = [one_step(fine[-1] - fine[0], exact[-1] - exact[0], 2), in_steps(fine, exact, 2)]
    for upper in (near, strips(n, height, fine)):
        upper[0] = zero
        least.append(in_steps(fine, upper, 2))
    name = "two at the edges" if edges else "one in the middle"
    return [name, n, 2 * height, *(time / life for time in least)]


LENGTHS = np.linspace(CUTS[0], CUTS[-1], 101)  # of the crack in the middle, for the graphs


def curves(values):
    """Creep power and C* of a tip on LENGTHS, from those on CUTS."""
    return np.exp(CubicSpline(CUTS, np.log(values))(LENGTHS)).T


def shares(power, c_star):
    """The computed time, and the least time over it for 1 to 10 equal steps of the length."""
    life = np.trapezoid(c_star**-Q, LENGTHS) / 2
    steps = [np.linspace(0, 100, k + 1).round().astype(int) for k in range(1, 11)]
    return [[k, life, in_steps(LENGTHS[s], power[s], 2) / life] for k, s in enumerate(steps, 1)]


def growing_crack():
    """The results on one crack in the middle as the graphs use them, for each exponent n."""
    found = {}
    for n in (3, 10):
        rows = [r[1:] for r in load("crack-life-bound/growing-crack").rows if r[0] == n]
        steps = [r[1:] for r in load("crack-life-bound/growing-crack-steps").rows if r[0] == n]
        found[str(n)] = {
            "omega": [rounded(power, ".5g") for _, power, _ in rows],
            "c_star": [rounded(c_star, ".5g") for *_, c_star in rows],
            "life": rounded(steps[0][1], ".5g"),
            "shares": [rounded(share, ".4g") for *_, share in steps],
        }
    return {"q": Q, "a": [round(length, 4) for length, *_ in rows]} | found


def tables(pool):
    jobs = [(c, n, 0.5, 100) for n in (3.0, 10.0) for c in CASES]
    jobs += [(c, n, 0.5, 200) for n in (3.0, 10.0) for c in list(CASES)[1:3]]
    kinds = [(e, n, h) for e in (False, True) for n in (3.0, 5.0, 10.0) for h in (0.5, 2.0)]
    first = pool.map_async(many, jobs, chunksize=1)
    values = pool.map(symmetric, [(*k, c) for k in kinds for c in CUTS], chunksize=1)
    values = {k: values[len(CUTS) * i :][: len(CUTS)] for i, k in enumerate(kinds)}
    second = pool.map(shapes, values.items())
    middle = {n: curves(values[False, n, 0.5]) for n in (3.0, 10.0)}
    least, plate = "least time over computed time", f"plate of width 1 in plane stress, q = {Q}"
    return {
        "several-cracks": Table(
            f"Cracks that grow by v = C*^q until they take 0.6 of a plane: {plate}, length 1",
            {
                "cracks": "",
                "tips": "none",
                "n": "none",
                "elements across": "none",
                "energy balance, lowest": "none",
                "energy balance, highest": "none",
                f"{least}, one step, highest": "none",
                f"{least}, one step, end": "none",
                f"{least}, steps, end": "none",
                f"{least}, steps with the limit load, end": "none",
            },
            first.get(),
        ),
        "two-equal-tips": Table(
            f"Two tips that grow alike from 0.1 to 0.6 of the width: {plate}",
            {
                "cracks": "",
                "n": "none",
                "length of the plate": "width",
                f"{least}, one step": "none",
                f"{least}, steps": "none",
                f"{least}, steps with the local stress field": "none",
                f"{least}, steps with the limit load": "none",
            },
            second,
        ),
        "growing-crack": Table(
            f"One crack in the middle: {plate}, length 1, nominal stress and its creep rate 1",
            {"n": "none", "crack length": "width", "creep power": "none", "C* of a tip": "none"},
            [[n, *row] for n, (w, c) in middle.items() for row in zip(LENGTHS, w, c, strict=True)],
        ),
        "growing-crack-steps": Table(
            f"One crack in the middle that grows from 0.1 to 0.6 of the width: {plate}, length 1",
            {"n": "none", "equal steps": "none", "computed time": "none", least: "none"},
            [[n, *row] for n, curve in middle.items() for row in shares(*curve)],
        ),
    }


def main():
    with Pool(4) as pool:
        found = tables(pool)
    keep(__file__, found, "--write" in sys.argv)


if __name__ == "__main__":
    main()
