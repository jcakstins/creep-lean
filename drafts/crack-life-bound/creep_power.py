"""The creep power of a body in steady Norton creep, enclosed from both sides.

The creep power is `min of the integral of A q(s)^(n+1) / (n+1)` over the stress fields s that
balance the loads, with the equivalent stress q of von Mises.

Above: any balanced field gives an upper value. Here the stress is linear in each triangle, its
divergence is zero, and the traction is continuous across all sides. The best such field is found by
Newton's method.

Below: any velocity field v that the supports allow gives a lower value, the power of the loads less
the integral of `n / (n+1) A^(-1/n) e(v)^(1 + 1/n)`. Here v is quadratic in each triangle. In plane
strain and in a body of revolution its volume rate is zero at every point.

Both integrals are taken on the safe side. A convex function on a triangle is at most the mean of
its values at the corners, and the triangles are cut into small ones for this. So both values are
safe wherever the iteration stops, except for rounding.

A body of revolution is written in R = r s_rr, Z = r s_zz, T = r s_rz and in the velocity q = r v.
Balance is then `dT/dr + dZ/dz = 0` with the hoop stress `dR/dr + dT/dz`, and constant volume is
`div q = 0`. The power per area, `r w(S/r)`, is convex in the position when S is linear.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import NamedTuple

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu

PLANE_STRESS, PLANE_STRAIN, REVOLUTION = "plane stress", "plane strain", "body of revolution"
_CORNERS = np.array([[1, 2], [2, 0], [0, 1]])  # the side opposite to each corner of a triangle

# q^2 = s M s for the stresses (xx, yy, xy), and (rr, zz, rz, hoop) in a body of revolution
_STRESS = {
    PLANE_STRESS: np.array([[1, -0.5, 0], [-0.5, 1, 0], [0, 0, 3]]),
    PLANE_STRAIN: np.array([[0.75, -0.75, 0], [-0.75, 0.75, 0], [0, 0, 3]]),
    REVOLUTION: np.array(
        [[1, -0.5, 0, -0.5], [-0.5, 1, 0, -0.5], [0, 0, 3, 0], [-0.5, -0.5, 0, 1]]
    ),
}
# e^2 = d M d for the strain rates (xx, yy, twice xy), and (rr, zz, twice rz, hoop)
_STRAIN = {
    PLANE_STRESS: np.array([[4, 2, 0], [2, 4, 0], [0, 0, 1]]) / 3,
    PLANE_STRAIN: np.array([[2, 0, 0], [0, 2, 0], [0, 0, 1]]) / 3,
    REVOLUTION: np.diag([2, 2, 1, 2]) / 3,
}


@dataclass(frozen=True)
class Body:
    """Triangles and what acts on their outer sides. In each direction an outer side is held, or
    belongs to a group that moves as one with the given total force, or has the given traction.

    The thickness is 1. In a body of revolution x is the radius and y the axis, and the forces are
    those on the whole circumference."""

    kind: str
    nodes: np.ndarray  # (nodes, 2)
    triangles: np.ndarray  # (triangles, 3), counterclockwise
    sides: np.ndarray  # (outer sides, 2)
    held: np.ndarray  # (outer sides, 2), whether held in x and y
    group: np.ndarray  # (outer sides, 2), number of the group or -1
    traction: np.ndarray  # (outer sides, 2)
    forces: np.ndarray  # (groups, 2), direction 0 or 1 and total force
    points: np.ndarray  # (points, 2), node and direction, for single nodes that are held


class Bounds(NamedTuple):
    lower: float
    upper: float
    imbalance: float  # what rounding leaves of the balance, as a share of the largest load
    triangles: int


def small_triangles(m: int) -> tuple[np.ndarray, np.ndarray]:
    """Barycentric corners of the m^2 equal triangles in a triangle, and which three each one
    has."""
    points = [(i, j, m - i - j) for i in range(m + 1) for j in range(m + 1 - i)]
    place = {p: k for k, p in enumerate(points)}
    found = []
    for i, j, k in points:
        if k > 0:
            found.append([place[i, j, k], place[i + 1, j, k - 1], place[i, j + 1, k - 1]])
        if k > 1:
            found.append(
                [place[i + 1, j, k - 1], place[i + 1, j + 1, k - 2], place[i, j + 1, k - 1]]
            )
    return np.array(points) / m, np.array(found)


def corner_rule(m: int) -> tuple[np.ndarray, np.ndarray]:
    """Points and weights. The sum is never below the mean of a convex function on the triangle."""
    points, small = small_triangles(m)
    return points, np.bincount(small.ravel(), minlength=len(points)) / (3 * m * m)


def _areas(nodes: np.ndarray, triangles: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Area of each triangle, and the gradient of the linear function that is 1 at each corner."""
    p = nodes[triangles]
    a, b = p[:, 1] - p[:, 0], p[:, 2] - p[:, 0]
    area = (a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0]) / 2
    if (area <= 0).any():
        raise ValueError("a triangle has no area or is turned over")
    side = p[:, _CORNERS[:, 1]] - p[:, _CORNERS[:, 0]]
    return area, np.stack([-side[..., 1], side[..., 0]], 2) / (2 * area)[:, None, None]


def _find_sides(triangles: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """All sides, each once with the smaller node first, and the number of each side of a
    triangle."""
    pairs = np.sort(triangles[:, _CORNERS].reshape(-1, 2), axis=1)
    sides, number = np.unique(pairs, axis=0, return_inverse=True)
    return sides, number.reshape(-1, 3)


def _match(sides: np.ndarray, wanted: np.ndarray) -> np.ndarray:
    """The number of each wanted side among the sorted sides."""
    size = sides.max() + 1
    key, sought = sides @ [size, 1], np.sort(wanted, axis=1) @ [size, 1]
    found = np.searchsorted(key, sought)
    if (key[np.minimum(found, len(key) - 1)] != sought).any():
        raise ValueError("an outer side is not a side of a triangle")
    return found


class _Solver:
    """A sparse symmetric system, with rounding removed by a few corrections. A tiny multiple of the
    identity makes it solvable where the unknowns are not unique. `order` is that of an earlier
    system with the same unknowns."""

    def __init__(self, matrix: sparse.csc_matrix, order: np.ndarray | None = None) -> None:
        self.scale = 1 / np.sqrt(np.maximum(matrix.diagonal(), 1e-300))
        scale = sparse.diags(self.scale)
        self.matrix = (scale @ matrix @ scale).tocsc()
        whole = self.matrix + 1e-13 * sparse.eye(self.matrix.shape[0], format="csc")
        # Without what rounding left where zero belongs, and column by column, this is up to 60
        # times as fast.
        whole.data[np.abs(whole.data) < 1e-14] = 0
        whole.eliminate_zeros()
        options = {"diag_pivot_thresh": 0, "options": {"SymmetricMode": True}}
        options |= {"panel_size": 1, "relax": 1}
        if order is None:
            order = np.argsort(splu(whole, permc_spec="MMD_AT_PLUS_A", **options).perm_c)
        self.order = order
        self.factors = splu(whole[order][:, order].tocsc(), permc_spec="NATURAL", **options)

    def __call__(self, right: np.ndarray) -> np.ndarray:
        right = right * self.scale
        x = np.zeros_like(right)
        for _ in range(4):
            x[self.order] += self.factors.solve((right - self.matrix @ x)[self.order])
        return x * self.scale


def _curvature(
    at: np.ndarray, form: np.ndarray, along: np.ndarray, stiff: np.ndarray, bend: np.ndarray
) -> np.ndarray:
    """The second derivative of each triangle: the sum over the points of `stiff` times `form` and
    of `bend` times the square of `along`, for fields that follow from the unknowns by `at`."""
    count, points, parts, unknowns = at.shape
    left = (form @ at * stiff[..., None, None]).reshape(count, points * parts, unknowns)
    pull = (along[:, :, None] @ at)[:, :, 0]
    curve = left.transpose(0, 2, 1) @ at.reshape(count, points * parts, unknowns)
    return curve + (pull * bend[..., None]).transpose(0, 2, 1) @ pull


def _exponents(n: float) -> list[float]:
    """The solution for one exponent is the start for the next."""
    return [*(k for k in (1.5, 2.0, 3.0, 4.5, 7.0, 10.0, 14.0, 20.0) if k < 0.95 * n), n]


class Stresses:
    """The balanced stress fields of a body, with the values at the corners as unknowns."""

    def __init__(self, body: Body) -> None:
        self.body, round_ = body, body.kind == REVOLUTION
        nodes, triangles = body.nodes, body.triangles
        self.area, slope = _areas(nodes, triangles)
        count = len(triangles)
        # balance inside each triangle; unknowns are ordered by corner, then xx, yy, xy
        inside = np.zeros((count, 2, 9))
        inside[:, 0, 1::3], inside[:, 0, 2::3] = slope[..., 1], slope[..., 0]
        inside[:, 1, 0::3], inside[:, 1, 2::3] = slope[..., 0], slope[..., 1]
        self.hoop = inside[:, 1]
        inside = inside[:, :1] if round_ else inside
        self.inside = inside
        self.base = np.linalg.svd(inside)[2][:, inside.shape[1] :].transpose(0, 2, 1)

        sides, self.number = _find_sides(triangles)
        outer = _match(sides, body.sides)
        if sorted(outer) != np.flatnonzero(np.bincount(self.number.ravel()) == 1).tolist():
            raise ValueError("the outer sides are not those of the triangles")
        given = np.ones((len(sides), 2, 2), dtype=bool)  # side, end, direction
        group = np.full((len(sides), 2), -1)
        group[outer] = body.group
        free = ~body.held & (body.group < 0)
        given[outer] = free[:, None, :]
        rows = np.full(given.shape, -1)
        rows[given] = np.arange(given.sum())
        self.count = given.sum() + len(body.forces)
        self.right = np.zeros(self.count)
        ends = nodes[sides]
        load = np.repeat(np.where(free, body.traction, 0)[:, None], 2, axis=1)
        if round_:
            load = load * ends[outer][:, :, :1]
        self.right[rows[outer][given[outer]]] = load[given[outer]]
        around = 2 * np.pi if round_ else 1
        self.right[given.sum() :] = body.forces[:, 1] / around

        along = ends[:, 1] - ends[:, 0]
        length = np.linalg.norm(along, axis=1)
        normal = np.stack([along[:, 1], -along[:, 0]], axis=1) / length[:, None]
        traction = np.zeros((count, 3, 2, 2, 9))  # side, end, direction, unknown
        row = np.zeros((count, 3, 2, 2), dtype=int)
        each = np.arange(count)
        for k, corners in enumerate(_CORNERS):
            side = self.number[:, k]
            turned = triangles[:, corners[0]] != sides[side, 0]
            inward = ((nodes[triangles[:, k]] - ends[side, 0]) * normal[side]).sum(axis=1) > 0
            out = normal[side] * np.where(inward, -1, 1)[:, None]
            for end in range(2):
                corner = np.where(turned, corners[1 - end], corners[end])
                traction[each, k, end, 0, 3 * corner] = out[:, 0]
                traction[each, k, end, 0, 3 * corner + 2] = out[:, 1]
                traction[each, k, end, 1, 3 * corner + 1] = out[:, 1]
                traction[each, k, end, 1, 3 * corner + 2] = out[:, 0]
                for d in range(2):
                    row[:, k, end, d] = rows[side, end, d]
                    tied = group[side, d] >= 0
                    row[tied, k, end, d] = given.sum() + group[side[tied], d]
                    traction[tied, k, end, d] *= length[side[tied], None] / 2
        self.row = row.reshape(count, 12)
        used = self.row >= 0
        self.traction = traction.reshape(count, 12, 9) * used[..., None]
        self.row = np.where(used, self.row, 0)
        self.reduced = self.traction @ self.base

        self.form = _STRESS[body.kind]
        points, self.weight = corner_rule(3)
        self.map, self.measure = self._at(points)
        metric = np.einsum("p,epci,epcj->eij", self.weight, self.map, self.map)
        self.order: np.ndarray | None = None
        self.plain = self._system(metric * self.area[:, None, None])

    def _at(self, points: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """The stresses at points of each triangle from the unknowns, and thickness or
        circumference."""
        count = len(self.area)
        linear = np.einsum("pi,cd->pcid", points, np.eye(3)).reshape(len(points), 3, 9)
        if self.body.kind != REVOLUTION:
            return np.broadcast_to(linear, (count, *linear.shape)), np.ones((count, len(points)))
        radius = self.body.nodes[self.body.triangles, 0] @ points.T
        hoop = np.broadcast_to(self.hoop[:, None, None], (count, len(points), 1, 9))
        return np.concatenate([linear / radius[..., None, None], hoop], 2), 2 * np.pi * radius

    def _system(self, metric: np.ndarray) -> tuple[np.ndarray, _Solver]:
        """For the balanced field that is nearest in a metric: the inverse metric of each triangle,
        and the equations of the tractions."""
        inverse = np.linalg.inv(self.base.transpose(0, 2, 1) @ metric @ self.base)
        local = self.reduced @ inverse @ self.reduced.transpose(0, 2, 1)
        rows, columns = np.repeat(self.row, 12, axis=1), np.tile(self.row, (1, 12))
        shape = (self.count, self.count)
        entries = (local.ravel(), (rows.ravel(), columns.ravel()))
        solver = _Solver(sparse.coo_matrix(entries, shape=shape).tocsc(), self.order)
        self.order = solver.order
        return inverse, solver

    def _sum(self, local: np.ndarray) -> np.ndarray:
        return np.bincount(self.row.ravel(), local.ravel(), self.count)

    def _missing(self, s: np.ndarray) -> np.ndarray:
        return self.right - self._sum(np.einsum("eij,ej->ei", self.traction, s))

    def _expand(self, inverse: np.ndarray, local: np.ndarray) -> np.ndarray:
        return np.einsum("eij,ejk,ek->ei", self.base, inverse, local)

    def balance(self, s: np.ndarray) -> np.ndarray:
        """The nearest field that balances the loads."""
        inverse, solve = self.plain
        for _ in range(3):
            push = solve(self._missing(s))[self.row]
            s = s + self._expand(inverse, np.einsum("eji,ej->ei", self.reduced, push))
        return s

    def imbalance(self, s: np.ndarray) -> float:
        """The largest error in the tractions on the sides, and in the balance inside a triangle
        times its size."""
        inside = np.abs(np.einsum("eij,ej->ei", self.inside, s)).max(axis=1) * np.sqrt(self.area)
        return float(max(np.abs(self._missing(s)).max(), inside.max()))

    def equivalent(self, stress: np.ndarray) -> np.ndarray:
        return np.sqrt(((stress @ self.form) * stress).sum(axis=2).clip(0))

    def power(self, s: np.ndarray, n: float, parts: int = 3) -> np.ndarray:
        """The creep power of each triangle for A = 1, never below the exact integral."""
        points, weight = corner_rule(parts)
        at, measure = (self.map, self.measure) if parts == 3 else self._at(points)
        q = self.equivalent(np.einsum("epci,ei->epc", at, s))
        return (q ** (n + 1) * measure) @ weight * self.area / (n + 1)

    def best(self, n: float, last: float = 1e-6, start: np.ndarray | None = None) -> np.ndarray:
        """The best field. `start` is one that is balanced inside each triangle and near the
        best."""
        s = self.balance(np.zeros((len(self.area), 9)) if start is None else start)
        # Where the stress is low the creep power is almost flat, and Newton's step is far too long.
        # So the stiffness has a lower limit, which falls after a full step and rises after a
        # shortened one.
        least = 1e-3
        for k in _exponents(n) if start is None else [n]:
            for _ in range(40):
                stress = np.einsum("epci,ei->epc", self.map, s)
                q, along = self.equivalent(stress), stress @ self.form
                part = self.weight * self.measure * self.area[:, None]
                mean = ((q ** (k + 1) * part).sum() / part.sum()) ** (1 / (k + 1))
                slope = np.einsum(
                    "epc,epci->ei", along * (q ** (k - 1) * part)[..., None], self.map
                )
                stiff = np.maximum(q ** (k - 1), least * mean ** (k - 1)) * part
                bend = (k - 1) * stiff / np.maximum(q, 1e-30) ** 2
                # a little stiffness against pressure, on which the creep power does not depend
                form = self.form + 1e-2 * np.eye(len(self.form))
                curve = _curvature(self.map, form, along, stiff, bend)
                inverse, solve = self._system(curve)
                inner = np.einsum("eji,ej->ei", self.base, slope)
                known = np.einsum("eij,ejk,ek->ei", self.reduced, inverse, inner)
                push = solve(self._missing(s) + self._sum(known))[self.row]
                change = np.einsum("eji,ej->ei", self.reduced, push) - inner
                step = self.balance(s + self._expand(inverse, change)) - s
                before, size = self.power(s, k).sum(), 1.0
                fall = (slope * step).sum()
                while (
                    size > 1e-4
                    and self.power(s + size * step, k).sum() > before + 1e-4 * size * fall
                ):
                    size /= 2
                least = max(least / 10, 1e-6) if size == 1 else min(least / size, 1.0)
                s = s + size * step
                if before - self.power(s, k).sum() < (last if k == n else 1e-2) * before:
                    break
        return self.balance(s)


class Velocities:
    """The velocity fields that the supports allow, with the values at the corners and at the
    middles of the sides as unknowns."""

    def __init__(self, body: Body) -> None:
        self.body, round_ = body, body.kind == REVOLUTION
        nodes, triangles = body.nodes, body.triangles
        self.area, self.slope = _areas(nodes, triangles)
        sides, number = _find_sides(triangles)
        self.local = np.concatenate([triangles, len(nodes) + number], axis=1)
        places = np.concatenate([nodes, nodes[sides].mean(axis=1)])
        outer = np.concatenate(
            [body.sides, len(nodes) + _match(sides, body.sides)[:, None]], axis=1
        )

        held = np.zeros(places.shape, dtype=bool)
        held[body.points[:, 0], body.points[:, 1]] = True
        group = np.full(places.shape, -1)
        for d in range(2):
            held[outer[body.held[:, d]], d] = True
            tied = body.group[:, d] >= 0
            group[outer[tied], d] = body.group[tied, d, None]
        if (held & (group >= 0)).any():
            raise ValueError("a node is held and belongs to a group that moves")
        free = ~held & (group < 0)
        column = np.full(places.shape, -1)
        column[free] = np.arange(free.sum())
        column[group >= 0] = free.sum() + group[group >= 0]
        factor = np.ones(places.shape)
        if round_:
            factor[group >= 0] = np.repeat(places[:, :1], 2, axis=1)[group >= 0]
        rows = np.flatnonzero(column.ravel() >= 0)
        self.count = free.sum() + len(body.forces)
        entries = (factor.ravel()[rows], (rows, column.ravel()[rows]))
        self.allowed = sparse.csr_matrix(entries, shape=(places.size, self.count))
        # the power of the loads: Simpson's rule is exact for a uniform traction
        length = np.linalg.norm(nodes[body.sides[:, 1]] - nodes[body.sides[:, 0]], axis=1)
        given = np.where(~body.held & (body.group < 0), body.traction, 0)
        load, around = np.zeros(places.shape), 2 * np.pi if round_ else 1
        share = np.array([1, 1, 4]) / 6 * around
        for k in range(3):
            np.add.at(load, outer[:, k], given * length[:, None] * share[k])
        self.load = self.allowed.T @ load.ravel()
        self.load[free.sum() :] += body.forces[:, 1]

        self.order: np.ndarray | None = None
        self.form = _STRAIN[body.kind]
        points, self.weight = corner_rule(3)
        self.map, self.measure = self._at(points)
        corner = self._gradients(np.eye(3))
        volume = corner[..., 0, :, None] * np.array([1, 0]) + corner[..., 1, :, None] * np.array(
            [0, 1]
        )
        self.volume = volume.reshape(len(triangles), 3, 12)
        self.unknown = (2 * self.local[:, :, None] + np.arange(2)).reshape(-1, 12)

    def _values(self, points: np.ndarray) -> np.ndarray:
        """The six quadratic functions: 1 at a corner, or 1 at the middle opposite to a corner."""
        a, b, c = points.T
        middle = [4 * b * c, 4 * c * a, 4 * a * b]
        return np.stack([a * (2 * a - 1), b * (2 * b - 1), c * (2 * c - 1), *middle], axis=1)

    def _gradients(self, points: np.ndarray) -> np.ndarray:
        """Their gradients: (triangle, point, direction, function)."""
        a, b, c = points.T
        zero = np.zeros(len(points))
        by = np.array(
            [
                [4 * a - 1, zero, zero, zero, 4 * c, 4 * b],
                [zero, 4 * b - 1, zero, 4 * c, zero, 4 * a],
                [zero, zero, 4 * c - 1, 4 * b, 4 * a, zero],
            ]
        )
        return np.einsum("kfp,ekd->epdf", by, self.slope)

    def _rates(self, points: np.ndarray) -> np.ndarray:
        """Strain rates from the unknowns; in a body of revolution they are multiplied by r^2."""
        g = self._gradients(points)
        zero = np.zeros_like(g[:, :, 0])
        rows = [(g[:, :, 0], zero), (zero, g[:, :, 1]), (g[:, :, 1], g[:, :, 0])]
        rates = np.stack([np.stack(pair, axis=-1) for pair in rows], axis=2)
        if self.body.kind == REVOLUTION:
            radius = (self.body.nodes[self.body.triangles, 0] @ points.T)[..., None, None]
            value = np.broadcast_to(self._values(points), zero.shape)
            rates = rates * radius[..., None]
            rates[:, :, 0, :, 0] -= value
            rates[:, :, 2, :, 1] -= value
            hoop = np.stack([value, zero], axis=-1)[:, :, None]
            rates = np.concatenate([rates, hoop], axis=2)
        return rates.reshape(*rates.shape[:3], 12)

    def _at(self, points: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        rates = self._rates(points)
        if self.body.kind != REVOLUTION:
            return rates, np.ones(rates.shape[:2])
        radius = self.body.nodes[self.body.triangles, 0] @ points.T
        return rates / radius[..., None, None] ** 2, 2 * np.pi * radius

    def equivalent(self, rate: np.ndarray) -> np.ndarray:
        return np.sqrt(((rate @ self.form) * rate).sum(axis=2).clip(0))

    def spent(self, v: np.ndarray, n: float) -> np.ndarray:
        """Integral of n/(n+1) e^(1+1/n) over each triangle, by the rule that the iteration uses."""
        e = self.equivalent(np.einsum("epci,ei->epc", self.map, v[self.unknown]))
        return n / (n + 1) * (e ** (1 + 1 / n) * self.measure) @ self.weight * self.area

    def spent_at_most(self, v: np.ndarray, n: float, parts: int = 8) -> float:
        """The same integral, never below the exact one."""
        power = 1 + 1 / n
        if self.body.kind != REVOLUTION:
            points, weight = corner_rule(parts)
            e = self.equivalent(np.einsum("epci,ei->epc", self._rates(points), v[self.unknown]))
            return float(n / (n + 1) * (e**power @ weight) @ self.area)
        # On a small triangle r^2 times the rates is quadratic, with Bernstein's six control values.
        # Its power is at most the sum of theirs times Bernstein's functions. The rest, a falling
        # power of r, is at most linear between the corners. `share` has the integrals of the
        # products.
        share = np.array([[3, 1, 1], [1, 3, 1], [1, 1, 3], [1, 2, 2], [2, 1, 2], [2, 2, 1]]) / 30
        points, _ = small_triangles(2 * parts)
        corners, cut = small_triangles(parts)
        rates = np.einsum("epci,ei->epc", self._rates(points), v[self.unknown])
        place = {tuple(np.rint(p * 2 * parts).astype(int)): k for k, p in enumerate(points)}
        whole = np.rint(corners * 2 * parts).astype(int)
        radius = self.body.nodes[self.body.triangles, 0] @ corners.T
        total = np.zeros(len(self.area))
        for three in cut:
            at = [rates[:, place[tuple(whole[i])]] for i in three]
            control = list(at)
            for i, j in _CORNERS:
                middle = place[tuple((whole[three[i]] + whole[three[j]]) // 2)]
                control.append(2 * rates[:, middle] - (at[i] + at[j]) / 2)
            e = self.equivalent(np.stack(control, axis=1))
            total += np.einsum("ei,ij,ej->e", e**power, share, radius[:, three] ** (1 - 2 * power))
        return float(2 * np.pi * n / (n + 1) * total @ self.area / len(cut))

    def least_power(self, v: np.ndarray, n: float) -> float:
        """The lower value of the creep power for A = 1, for the best multiple of v."""
        gain, spent = float(self.load @ self._free(v)), self.spent_at_most(v, n)
        return float((max(gain, 0) * n / ((n + 1) * spent)) ** n * max(gain, 0) / (n + 1))

    def _free(self, v: np.ndarray) -> np.ndarray:
        weight = np.asarray(self.allowed.multiply(self.allowed).sum(axis=0)).ravel()
        return self.allowed.T @ v / weight

    def _solver(self, local: np.ndarray) -> _Solver:
        rows, columns = np.repeat(self.unknown, 12, axis=1), np.tile(self.unknown, (1, 12))
        size = self.allowed.shape[0]
        entries = (local.ravel(), (rows.ravel(), columns.ravel()))
        full = sparse.coo_matrix(entries, shape=(size, size)).tocsr()
        solver = _Solver((self.allowed.T @ full @ self.allowed).tocsc(), self.order)
        self.order = solver.order
        return solver

    def _step(self, local: np.ndarray, right: np.ndarray, v: np.ndarray) -> np.ndarray:
        """Newton's step, or in a body of constant volume the one that ends with no volume rate."""
        if self.body.kind == PLANE_STRESS:
            return self.allowed @ self._solver(local)(right)
        size = np.einsum("eii->e", local) / np.einsum("epi->e", self.volume**2)
        push = 1e5 * size[:, None, None] * self.volume.transpose(0, 2, 1)
        solve = self._solver(local + push @ self.volume)
        step, pressure = np.zeros(self.count), np.zeros((len(self.area), 12))
        excess = np.einsum("eip,epj,ej->ei", push, self.volume, v[self.unknown])
        for _ in range(4):
            moved = (self.allowed @ step)[self.unknown]
            now = np.einsum("eij,ej->ei", local, moved) + pressure + excess
            force = np.bincount(self.unknown.ravel(), now.ravel(), self.allowed.shape[0])
            step = step + solve(right - self.allowed.T @ force)
            whole = (v + self.allowed @ step)[self.unknown]
            excess = np.einsum("eip,epj,ej->ei", push, self.volume, whole)
            pressure += excess
        return self.allowed @ step

    def best(self, n: float, last: float = 1e-6, q: np.ndarray | None = None) -> np.ndarray:
        """The best field. The equivalent stresses `q` at the points of the rule, if known, give the
        viscosity to start with."""
        v = np.zeros(self.allowed.shape[0])
        # 1 is Newton's step, and 0 the step with the present viscosity, which always falls but
        # slowly
        trust = 1.0
        part = self.weight * self.measure * self.area[:, None]
        if q is not None:
            soft = np.maximum(q, 0.2 * np.sqrt((q**2 * part).sum() / part.sum())) ** (1 - n)
            at = self.form @ self.map * (soft * part)[..., None, None]
            v = self._step(np.einsum("epci,epcj->eij", at, self.map), self.load, v)
        for k in [1.0, *_exponents(n)] if q is None else [n]:
            for _ in range(40):
                rate = np.einsum("epci,ei->epc", self.map, v[self.unknown])
                e, along = self.equivalent(rate), rate @ self.form
                mean = (e * part).sum() / part.sum() or 1.0
                low = np.maximum(e, 1e-5 * mean)
                stiff = low ** (1 / k - 1) * part
                slope = np.einsum("epc,epci->ei", along * stiff[..., None], self.map)
                bend = trust * (1 / k - 1) * stiff / low**2
                curve = _curvature(self.map, self.form, along, stiff, bend)
                force = np.bincount(self.unknown.ravel(), slope.ravel(), len(v))
                right = self.load - self.allowed.T @ force
                step = self._step(curve, right, v)
                goal = self.spent(v, k).sum() - self.load @ self._free(v)
                size = 1.0
                while size > 1e-4:
                    after = self.spent(v + size * step, k).sum() - self.load @ self._free(
                        v + size * step
                    )
                    if after < goal:
                        break
                    size /= 2
                trust = (1 + trust) / 2 if size == 1 else trust * 0.7
                v = v + size * step
                if goal - after < (last if k == n else 1e-2) * abs(after):
                    break
        return self.keep_volume(v)

    def keep_volume(self, v: np.ndarray) -> np.ndarray:
        """The nearest field with no volume rate at any point, except for rounding."""
        if self.body.kind == PLANE_STRESS:
            return v
        plain = np.einsum("p,epci,epcj->eij", self.weight, self.map, self.map)
        plain *= self.area[:, None, None]
        for _ in range(3):
            v = v + self._step(plain, np.zeros(self.count), v)
        return v

    def volume_rate(self, v: np.ndarray) -> float:
        """The largest volume rate that is left, as a share of the largest strain rate."""
        if self.body.kind == PLANE_STRESS:
            return 0.0
        left = np.einsum("epi,ei->ep", self.volume, v[self.unknown])
        return float(
            np.abs(left).max() / np.abs(self._gradients(np.eye(3))).max() / np.abs(v).max()
        )


def split(body: Body) -> Body:
    """Each triangle cut into three at its centre. Fields of constant volume need this."""
    centre = len(body.nodes) + np.arange(len(body.triangles))
    nodes = np.concatenate([body.nodes, body.nodes[body.triangles].mean(axis=1)])
    parts = [np.column_stack([body.triangles[:, pair], centre]) for pair in _CORNERS]
    return replace(body, nodes=nodes, triangles=np.stack(parts, axis=1).reshape(-1, 3))


def refine(body: Body, marked: np.ndarray, times: int = 1) -> tuple[Body, np.ndarray]:
    """Marked triangles halved, `times` times, and others until no node lies on a side. A triangle
    is halved from its first corner, and `longest_first` chooses that corner at the start. The
    second answer is the triangle that each new one was part of."""
    sides, number = _find_sides(body.triangles)
    cut = np.zeros(len(sides), dtype=bool)
    cut[number[marked]] = True
    while (more := cut[number].any(axis=1) & ~cut[number[:, 0]]).any():
        cut[number[more, 0]] = True
    middle = np.full(len(sides), -1)
    middle[cut] = len(body.nodes) + np.arange(cut.sum())
    nodes = np.concatenate([body.nodes, body.nodes[sides[cut]].mean(axis=1)])
    a, b, c = body.triangles.T
    m, on_b, on_c = middle[number].T  # on_b is the middle of the side from c to a
    whole = m < 0
    found, parents = [body.triangles[whole]], [np.flatnonzero(whole)]
    for first, second, third, halved in ((m, a, b, on_c), (m, c, a, on_b)):
        plain, twice = ~whole & (halved < 0), ~whole & (halved >= 0)
        found.append(np.stack([first, second, third], axis=1)[plain])
        found.append(np.stack([halved, first, second], axis=1)[twice])
        found.append(np.stack([halved, third, first], axis=1)[twice])
        parents += [np.flatnonzero(plain), np.flatnonzero(twice), np.flatnonzero(twice)]
    outer = middle[_match(sides, body.sides)]
    keep, two = outer < 0, outer >= 0
    halves = [
        np.stack([body.sides[two, 0], outer[two]], axis=1),
        np.stack([outer[two], body.sides[two, 1]], axis=1),
    ]
    spread = {
        name: np.concatenate([value[keep], value[two], value[two]])
        for name in ("held", "group", "traction")
        for value in [getattr(body, name)]
    }
    finer = replace(
        body,
        nodes=nodes,
        triangles=np.concatenate(found),
        sides=np.concatenate([body.sides[keep], *halves]),
        **spread,
    )
    parent = np.concatenate(parents)
    if times == 1:
        return finer, parent
    finest, before = refine(finer, np.flatnonzero(np.isin(parent, marked)), times - 1)
    return finest, parent[before]


def _carry(old: Body, s: np.ndarray, new: Body, parent: np.ndarray) -> np.ndarray:
    """The stresses of a mesh on a finer one. `parent` is for the triangles before `split`."""
    parts = len(new.triangles) // len(parent)
    _, slope = _areas(old.nodes, old.triangles)
    middle = new.nodes[new.triangles].mean(axis=1)
    first = np.repeat(parent, parts) * parts
    inside = []
    for k in range(parts):
        off = middle - old.nodes[old.triangles[first + k]].mean(axis=1)
        inside.append((1 / 3 + np.einsum("eid,ed->ei", slope[first + k], off)).min(axis=1))
    own = first + np.argmax(inside, axis=0)
    off = new.nodes[new.triangles] - old.nodes[old.triangles[own]].mean(axis=1)[:, None]
    share = 1 / 3 + np.einsum("eid,ekd->eki", slope[own], off)
    return np.einsum("eki,eic->ekc", share, s[own].reshape(-1, 3, 3)).reshape(-1, 9)


def longest_first(nodes: np.ndarray, triangles: np.ndarray) -> np.ndarray:
    """The corners of each triangle in turn, counterclockwise, with the longest side opposite to the
    first."""
    p = nodes[triangles]
    a, b = p[:, 1] - p[:, 0], p[:, 2] - p[:, 0]
    turned = a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0] < 0
    triangles = np.where(turned[:, None], triangles[:, [0, 2, 1]], triangles)
    side = nodes[triangles[:, _CORNERS]]
    first = np.linalg.norm(side[:, :, 1] - side[:, :, 0], axis=2).argmax(axis=1)
    return np.take_along_axis(triangles, (first[:, None] + np.arange(3)) % 3, axis=1)


def _gap(stress: Stresses, speed: Velocities, s: np.ndarray, v: np.ndarray, n: float) -> np.ndarray:
    """What each triangle adds to the distance between the two values."""
    field = np.einsum("epci,ei->epc", stress.map, s)
    rate = np.einsum("epci,ei->epc", speed.map, v[speed.unknown])
    work = np.einsum("epc,epc,ep,p->e", field, rate, stress.measure, stress.weight) * stress.area
    return np.abs(stress.power(s, n) + speed.spent(v, n) - work)


def enclose(body: Body, n: float, share: float = 0.01, most: int = 20000, say=None) -> Bounds:
    """Lower and upper value of the creep power for A = 1. The triangles are halved where the two
    fields differ, until the values differ by less than `share` or there are more than `most`
    triangles."""
    body = replace(body, triangles=longest_first(body.nodes, body.triangles))
    lower, upper, worst, start = 0.0, np.inf, 0.0, None
    while True:
        cut = body if body.kind == PLANE_STRESS else split(body)
        stress, speed = Stresses(cut), Velocities(cut)
        s = stress.best(n, share / 100, start)
        q = stress.equivalent(np.einsum("epci,ei->epc", stress.map, s))
        v = speed.best(n, share / 100, q)
        high = float(stress.power(s, n, 8).sum())
        off = stress.imbalance(s)
        if not off < 1e-7 * np.abs(s).max():
            raise ValueError(
                f"the stress field balances the loads only to {off / np.abs(s).max():.1g} of the "
                "highest stress. Elements with a very small angle can be the reason"
            )
        lower = max(lower, speed.least_power(v, n))
        if speed.volume_rate(v) > 1e-8:
            raise ValueError("no velocity field was found that keeps the volume")
        if high < upper:
            upper, worst = high, off
        if not lower <= upper * (1 + 1e-9):
            raise ValueError(f"the lower value {lower} is above the upper value {upper}")
        if say:
            say(f"{len(cut.triangles)} triangles: {lower:.6g} to {upper:.6g}")
        if upper - lower < share * upper or len(cut.triangles) > most:
            return Bounds(lower, upper, worst, len(cut.triangles))
        gap = _gap(stress, speed, s, v, n).reshape(len(body.triangles), -1).sum(axis=1)
        order = np.argsort(-gap)
        enough = np.searchsorted(np.cumsum(gap[order]), 0.7 * gap.sum()) + 1
        local = gap.sum() > (upper - lower) / 2  # else the corner rules cause the rest
        body, parent = refine(body, order[:enough], 2) if local else refine(body, order)
        finer = body if body.kind == PLANE_STRESS else split(body)
        start = _carry(cut, s, finer, parent)
