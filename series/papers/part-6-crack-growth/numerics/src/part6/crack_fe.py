"""Finite elements: C* of an edge crack in creeping material, with or without a surface layer.

Steady-state creep is solved as its nonlinear elastic analogue: displacement stands for velocity,
strain for strain rate, and J for C*. The strain rate along the crack front is uniform. It is zero
(plane strain) unless `along` is given. The material is nearly incompressible. The crack runs from
the free surface `x = 0` to `x = depth` on the plane `y = 0`. That plane and `y = height` are
planes of mirror symmetry, so the model is one cell of a row of equal parallel cracks spaced
`2·height` apart; a large height gives a single crack. With a `neighbour` on `y = height`, cracks
of two depths alternate, spaced `height` apart. The plane `x = width` is a third plane of
symmetry. With `free_back` it is instead the free back face of a wall, which the plane `y =
height` keeps from rotating. The section is stretched in `y` at the unit strain rate.

Everything is normalised: the depth is 1, and the bulk material has the stress 1 at an
equivalent strain rate of 1. A layer `0 < x < layer` creeps by the same power law and is
`strength` times stronger at the same strain rate.
"""

from functools import cache
from itertools import pairwise
from typing import NamedTuple

import numpy as np
from numpy.typing import NDArray
from scipy import sparse
from scipy.sparse.linalg import splu

Array = NDArray[np.float64]

BULK_MODULUS = 1e4  # penalty on the change of volume, against a flow stress of 1
LADDER = (1.0, 1.5, 2.0, 3.0, 4.0, 5.5, 7.5, 10.0, 14.0)  # exponents on the way to the last one
FLOOR = 1e-7  # strain rate added in quadrature, so that the tangent stays finite
# ε_e² = ε·SHAPE·ε for the plane strain components (xx, yy, engineering xy)
SHAPE = np.array([[4, -2, 0], [-2, 4, 0], [0, 0, 3]]) / 9
TRACE = np.array([1.0, 1.0, 0.0])


class Crack(NamedTuple):
    """The crack problem. Lengths in units of the crack depth."""

    exponent: float
    height: float = 20.0
    width: float = 20.0
    layer: float = 0.0
    strength: float = 1.0
    neighbour: float = 0.0  # depth of a second crack, on the plane y = height
    free_back: bool = False  # the plane x = width is a free surface
    along: float = 0.0  # strain rate along the front over that across the crack, -1/2 if uniaxial


class Solution(NamedTuple):
    driving_force: float  # C* over (creep power of the uncracked material at the tip · depth)
    spread: float  # relative spread of C* over the integration domains
    mean_stress: float  # load on the crack plane over that of the uncracked section


def _graded(points: list[float], tips: list[float], finest: float, growth: float) -> Array:
    """Nodes through all of `points`, with a spacing that grows with distance from the tips."""
    out = [points[0]]
    for start, stop in pairwise(points):
        s = np.linspace(start, stop, 20001)
        middle = (s[1:] + s[:-1]) / 2
        away = np.min([np.abs(middle - tip) for tip in tips], axis=0)
        density = np.append(0.0, np.cumsum(np.diff(s) / (finest + growth * away)))
        count = max(2, int(np.ceil(density[-1])))
        out.extend(np.interp(np.linspace(0, density[-1], count + 1), density, s)[1:])
    return np.array(out)


def _shape(xi: float, eta: float) -> tuple[Array, Array]:
    """The eight-node element: derivatives of the shape functions, and the bilinear ones."""
    corner = np.array([[-1, -1], [1, -1], [1, 1], [-1, 1]])
    d = np.zeros((8, 2))
    for i, (a, b) in enumerate(corner):
        d[i, 0] = a * (1 + b * eta) * (2 * a * xi + b * eta) / 4
        d[i, 1] = b * (1 + a * xi) * (a * xi + 2 * b * eta) / 4
    d[4] = -xi * (1 - eta), -(1 - xi**2) / 2
    d[5] = (1 - eta**2) / 2, -eta * (1 + xi)
    d[6] = -xi * (1 + eta), (1 - xi**2) / 2
    d[7] = -(1 - eta**2) / 2, -eta * (1 - xi)
    q = np.array([[a * (1 + b * eta), b * (1 + a * xi)] for a, b in corner]) / 4
    return d, q


class _Mesh:
    def __init__(self, crack: Crack, finest: float, growth: float) -> None:
        fixed = sorted({0.0, 1.0, crack.width} | ({crack.layer, crack.neighbour} - {0.0}))
        second = crack.neighbour > 0
        self.x = _graded(fixed, [1.0, crack.neighbour] if second else [1.0], finest, growth)
        ends = [0.0, crack.height]
        self.y = _graded(ends, ends if second else [0.0], finest, growth)
        nx, ny = len(self.x) - 1, len(self.y) - 1
        fine_x, fine_y = (
            np.insert(v, np.arange(1, len(v)), (v[1:] + v[:-1]) / 2) for v in (self.x, self.y)
        )
        number = np.full((2 * nx + 1, 2 * ny + 1), -1)
        used = np.ones_like(number, dtype=bool)
        used[1::2, 1::2] = False  # an eight-node element has no centre node
        number[used] = np.arange(used.sum())
        i, j = (2 * v.ravel() for v in np.meshgrid(np.arange(nx), np.arange(ny), indexing="ij"))
        steps = [(0, 0), (2, 0), (2, 2), (0, 2), (1, 0), (2, 1), (1, 2), (0, 1)]
        self.nodes = np.stack([number[i + a, j + b] for a, b in steps], axis=1)
        gx, gy = np.meshgrid(fine_x, fine_y, indexing="ij")
        self.px, self.py = gx[used], gy[used]
        self.dx, self.dy = np.diff(self.x)[i // 2], np.diff(self.y)[j // 2]
        self.centre = self.x[i // 2] + self.dx / 2
        self.corners = (i // 2, j // 2)
        self.dofs = np.stack([2 * self.nodes, 2 * self.nodes + 1], axis=2).reshape(len(i), 16)
        g = 1 / np.sqrt(3)
        self.gradients = []
        for xi in (-g, g):
            for eta in (-g, g):
                d, q = _shape(xi, eta)
                scale = np.stack([2 / self.dx, 2 / self.dy], axis=1)[:, None, :]
                self.gradients.append((d * scale, q * scale))
        self.area = self.dx * self.dy / 4


def _strain_matrix(gradient: Array) -> Array:
    b = np.zeros((len(gradient), 3, 16))
    b[:, 0, 0::2] = b[:, 2, 1::2] = gradient[:, :, 0]
    b[:, 1, 1::2] = b[:, 2, 0::2] = gradient[:, :, 1]
    return b


def _respond(strain: Array, strength: Array, n: float, along: float) -> tuple[Array, Array, Array]:
    """Work rate density, stress and tangent of the power-law material at the strain rates."""
    out = 2 / 9 * along * TRACE  # half the gradient of the terms in the strain along the front
    a = strain @ SHAPE - out
    equivalent = np.sqrt(np.einsum("ei,ei->e", a - out, strain) + 4 / 9 * along**2 + FLOOR**2)
    volume = strain @ TRACE + along
    flow = strength * equivalent ** (1 / n)
    density = n / (n + 1) * flow * equivalent + BULK_MODULUS / 2 * volume**2
    secant = flow / equivalent
    stress = secant[:, None] * a + BULK_MODULUS * volume[:, None] * TRACE
    tangent = (
        secant[:, None, None] * SHAPE
        + ((1 / n - 1) * secant / equivalent**2)[:, None, None] * a[:, :, None] * a[:, None, :]
        + BULK_MODULUS * np.outer(TRACE, TRACE)
    )
    return density, stress, tangent


def _solve(crack: Crack, mesh: _Mesh) -> Array:
    size = 2 * len(mesh.px)
    strength = np.where(mesh.centre < crack.layer, crack.strength, 1.0)
    u = np.zeros(size)
    u[1::2] = mesh.py
    u[0::2] = (1 + crack.along) * (crack.width - mesh.px)  # incompressible
    fixed = np.zeros(size, dtype=bool)
    fixed[1::2] = ((mesh.py == crack.height) & (mesh.px >= crack.neighbour)) | (
        (mesh.py == 0) & (mesh.px >= 1.0)
    )
    fixed[0::2] = (mesh.px == crack.width) & ((not crack.free_back) | (mesh.py == crack.height))
    free = np.flatnonzero(~fixed)
    rows = np.repeat(mesh.dofs, 16, axis=1).ravel()
    cols = np.tile(mesh.dofs, (1, 16)).ravel()
    matrices = [_strain_matrix(g) for g, _ in mesh.gradients]

    def assemble(v: Array, n: float, tangent: bool) -> tuple[float, Array, Array]:
        energy, force = 0.0, np.zeros((len(mesh.nodes), 16))
        stiffness = np.zeros((len(mesh.nodes), 16, 16))
        for b in matrices:
            density, stress, modulus = _respond(
                np.einsum("eij,ej->ei", b, v[mesh.dofs]), strength, n, crack.along
            )
            energy += float(density @ mesh.area)
            force += np.einsum("eji,ej,e->ei", b, stress, mesh.area)
            if tangent:
                stiffness += np.swapaxes(b, 1, 2) @ (modulus * mesh.area[:, None, None]) @ b
        total = np.bincount(mesh.dofs.ravel(), force.ravel(), minlength=size)
        return energy, total, stiffness

    # The exponent rises in steps, each solution being the start of the next. A much stronger layer
    # needs smaller steps.
    steps = [1.2**i for i in range(16)] if crack.strength > 1.5 else LADDER
    for n in [*(m for m in steps if m < crack.exponent), crack.exponent]:
        for _ in range(60):
            energy, force, stiffness = assemble(u, n, tangent=True)
            matrix = sparse.csc_matrix((stiffness.ravel(), (rows, cols)), shape=(size, size))
            step = np.zeros(size)
            factor = splu(
                matrix[free][:, free],
                permc_spec="MMD_AT_PLUS_A",
                diag_pivot_thresh=0.0,
                options={"SymmetricMode": True},
            )
            step[free] = -factor.solve(force[free])
            slope, length = float(force @ step), 1.0
            while assemble(u + length * step, n, tangent=False)[0] > energy + 1e-4 * length * slope:
                length /= 2
                if length < 1e-4:
                    break
            u += length * step
            if -slope < (1e-11 if n == crack.exponent else 1e-5) * energy:
                break
        else:
            if n == crack.exponent:
                raise RuntimeError(f"no convergence for {crack}")
    return u


def _room(crack: Crack) -> float:
    """How far the tip is from the nearest boundary or interface."""
    room = min(1.0, crack.height, crack.width - 1.0)
    if crack.layer > 0 and crack.layer != 1.0:
        room = min(room, abs(crack.layer - 1.0))
    return room


@cache
def solve(crack: Crack, finest: float = 5e-3, growth: float = 0.3) -> Solution:
    """Solve one crack problem and evaluate C* by the domain integral. The elements at the tip
    have the size `finest`, or that fraction of the distance to the nearest interface."""
    room = _room(crack)
    mesh = _Mesh(crack, finest * room, growth)
    n, u = crack.exponent, _solve(crack, mesh)
    strength = np.where(mesh.centre < crack.layer, crack.strength, 1.0)
    values = []
    for outer in (0.9 * room, 0.6 * room, 0.35 * room):
        reach = np.maximum(np.abs(mesh.x - 1.0)[:, None], mesh.y[None, :]) / outer
        q = np.clip(2 * (1 - reach), 0, 1)  # one inside half of the domain, zero outside it
        i, j = mesh.corners
        nodal = np.stack([q[i, j], q[i + 1, j], q[i + 1, j + 1], q[i, j + 1]], axis=1)
        total = 0.0
        for gradient, bilinear in mesh.gradients:
            slope = np.einsum("eia,ei->ea", bilinear, nodal)
            strain = np.einsum("eij,ej->ei", _strain_matrix(gradient), u[mesh.dofs])
            density, stress, _ = _respond(strain, strength, n, crack.along)
            along = np.stack(
                [
                    np.einsum("ei,ei->e", gradient[:, :, 0], u[2 * mesh.nodes]),
                    np.einsum("ei,ei->e", gradient[:, :, 0], u[2 * mesh.nodes + 1]),
                ],
                axis=1,
            )
            flux_x = stress[:, 0] * along[:, 0] + stress[:, 2] * along[:, 1] - density
            flux_y = stress[:, 2] * along[:, 0] + stress[:, 1] * along[:, 1]
            total += float(((flux_x * slope[:, 0] + flux_y * slope[:, 1]) * mesh.area).sum())
        values.append(2 * total)  # the model is half of the body
    far = np.sqrt(4 / 3 * (1 + crack.along + crack.along**2))  # its equivalent strain rate
    plain = 2 / 3 * (2 + crack.along) * far ** (1 / n - 1)  # stress across the crack = creep power
    at_tip = plain * (crack.strength if crack.layer > 1.0 else 1.0)
    load = 0.0
    for gradient, _ in mesh.gradients:
        strain = np.einsum("eij,ej->ei", _strain_matrix(gradient), u[mesh.dofs])
        load += (
            float(_respond(strain, strength, n, crack.along)[1][:, 1] @ mesh.area) / crack.height
        )
    uncracked = plain * (crack.width + (crack.strength - 1) * crack.layer)
    mean = float(np.mean(values))
    return Solution(mean / at_tip, float(np.ptp(values)) / mean, load / uncracked)
