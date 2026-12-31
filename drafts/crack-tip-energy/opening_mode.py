"""Numbers for T3 of the draft: the energy that reaches the tip in the opening mode.

Units: E = A = v = K = 1. Plane strain, nu = 0.3.

1. identity: the algebra that removes the rotation from the flux, derived again with sympy.
2. elastic_flux: elastic fields (A = 0), which show what the conditions of T3 allow.
3. solve: a crack with equilibrium, compatibility and the flow rule, by finite elements.

`python opening_mode.py --write` puts the table into README.md. It needs numpy, scipy and sympy
and less than two minutes on 4 cores.
"""

import os
import re
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
from itertools import pairwise
from multiprocessing import Pool
from pathlib import Path

import numpy as np
import scipy.linalg as la
import sympy as sy

NU = 0.3
Q = 1 / np.sqrt(3)
GAUSS = [(-Q, -Q), (-Q, Q), (Q, -Q), (Q, Q)]
SX, SY = np.array([-1, 1, 1, -1]), np.array([-1, -1, 1, 1])  # corners of a cell
WT = np.array([1, 1, 1, 2.0])  # xx, yy, zz, xy (tensor component, counted twice)
ONE = np.array([1, 1, 1, 0.0])


# --- 1. the identity
def identity():
    """weight * flux - (terms with strains only) + (divergence), for any functions. Must be zero"""
    x, y = sy.symbols("x y")
    psi, a, u, v, sxx, U = (sy.Function(f)(x, y) for f in ("psi", "a", "u", "v", "sxx", "U"))
    syy, sxy = psi.diff(x), -psi.diff(y)  # the vertical forces are in equilibrium
    w1, w2 = a.diff(x), a.diff(y)  # w = 2 kappa(r^2) (x, y) is a gradient
    exx, eyy, exy = u.diff(x), v.diff(y), (u.diff(y) + v.diff(x)) / 2
    flux = w1 * (U - sxx * exx - sxy * v.diff(x)) - w2 * (sxy * exx + syy * v.diff(x))
    P, S = w2 * psi, w1 * psi
    strains = (
        w1 * U
        - (w1 * sxx + w2 * sxy) * exx
        - 2 * P.diff(x) * exy
        + P.diff(y) * exx
        + S.diff(x) * eyy
    )
    div = (P.diff(y) * u - S.diff(y) * v).diff(x) + (S.diff(x) * v - P.diff(x) * u).diff(y)
    return sy.simplify(sy.expand(flux - strains + div))


# --- 2. elastic fields without creep. Kolosov functions a z^m and b z^m, plane strain
def elastic_flux(a, b, m, r):
    """energy flux through the circle of radius r, after a check of the conditions of T3"""

    def fields(z):
        p, d = a * z**m, a * m * z ** (m - 1)
        total = 4 * d.real
        half = np.conj(z) * a * m * (m - 1) * z ** (m - 2) + b * m * z ** (m - 1)
        u = (1 + NU) * ((3 - 4 * NU) * p - z * np.conj(d) - np.conj(b * z**m))
        return total / 2 - half.real, total / 2 + half.real, half.imag, u

    face, ahead = fields(np.array([-r + 1e-9j * r, -r - 1e-9j * r])), fields(np.array([r + 0j]))
    size = np.abs(fields(np.array([1j * r]))[1]).max()
    assert np.abs(face[1]).max() < 1e-6 * size, "traction on the faces"
    assert abs(ahead[3].imag[0]) < 1e-12, "the displacement jumps ahead of the tip"
    x, w = np.polynomial.legendre.leggauss(400)
    z, c, s = r * np.exp(1j * np.pi * x), np.cos(np.pi * x), np.sin(np.pi * x)
    h = 1e-5 * r
    sx, sy_, t, _ = fields(z)
    ux = (fields(z + h)[3] - fields(z - h)[3]) / (2 * h)
    uy = (fields(z + 1j * h)[3] - fields(z - 1j * h)[3]) / (2 * h)
    sz = NU * (sx + sy_)
    strain = sx - NU * (sy_ + sz), sy_ - NU * (sx + sz), 2 * (1 + NU) * t
    for given, found in zip(strain, (ux.real, uy.imag, ux.imag + uy.real), strict=True):
        assert np.abs(given - found).max() < 1e-6 * size, "Hooke's law"
    U = (sx * strain[0] + sy_ * strain[1] + t * strain[2]) / 2
    return np.pi * r * (w @ (U * c - (sx * c + t * s) * ux.real - (t * c + sy_ * s) * ux.imag))


def elastic_table():
    k = 1 / np.sqrt(2 * np.pi)
    radii = (1e-1, 1e-2, 1e-3, 1e-4)
    lines = [
        "**Table 5. Fields without creep**, A = 0, plane strain, Poisson's ratio 0.3. Energy flux "
        "through a circle of radius r.",
        "",
        "| field | conditions 1 to 6 hold for | r = 0.1 | r = 0.01 | r = 1e-3 | r = 1e-4 |",
        "|---|---|---|---|---|---|",
    ]
    for name, a, b, m in (
        ("crack in the opening mode, K = 1, stress as r^-0.5", k, k / 2, 0.5),
        ("no normal traction on the faces, stress as r^-0.3", 1.0, -1.7, 0.7),
    ):
        flux = " | ".join(f"{elastic_flux(a, b, m, r):.3g}" for r in radii)
        lines.append(f"| {name} | n < {2 / (1 - m) - 1:.3g} | {flux} |")
    return "\n".join(lines)


# --- 3. the crack. Upper half of a square of half width R, symmetry ahead of the tip, no traction
# on the face, displacement of the elastic field on the outer edges
def mesh(R, rmin, nx):
    a = np.geomspace(rmin, R / 2, nx - 9)
    g = np.concatenate([[0], a, R - np.geomspace(R / 2, R / 50, 9)[1:], [R]])
    return np.concatenate([-g[::-1], g[1:]]), g


def elastic_field(xs, ys):
    """displacement of the elastic field with K = 1, plane strain"""
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    r, th = np.hypot(X, Y), np.arctan2(Y, X)
    f = (1 + NU) * np.sqrt(r / (2 * np.pi)) * (3 - 4 * NU - np.cos(th))
    return np.stack([f * np.cos(th / 2), f * np.sin(th / 2)], 2).ravel()


def relax(trial, k, n):
    """von Mises stress z with z + k z^n = trial"""
    z = np.minimum(trial, (trial / k) ** (1 / n))
    for _ in range(60):
        h = (z + k * z**n - trial) / (1 + k * n * z ** (n - 1))
        z = z - h
        if np.all(np.abs(h) <= 1e-13 * (z + 1e-300)):
            break
    return z


def refine(field, old, xs, ys):
    """displacement on a finer mesh, to start from"""
    ox, oy = old
    u = field.reshape(len(ox), len(oy), 2)
    u = np.stack([[np.interp(xs, ox, u[:, j, c]) for j in range(len(oy))] for c in (0, 1)], 2)
    return np.stack(
        [[np.interp(ys, oy, u[:, i, c]) for i in range(len(xs))] for c in (0, 1)], 2
    ).ravel()


def solve(n, R, rmin, nx, start=None, tol=1e-9, itmax=40):
    """(displacement, mesh) and rows: half width r of a square, energy flux through it,
    dissipation inside, largest stress outside. Flux and dissipation are means over the cells
    between two squares, and belong to the square in the middle."""
    G, bulk = 1 / (2 * (1 + NU)), 1 / (3 * (1 - 2 * NU))
    xs, ys = mesh(R, rmin, nx)
    NX, NY = len(xs), len(ys)
    ex, ey = NX - 1, NY - 1
    ne, N, L = ex * ey, 2 * NX * NY, 2 * NX
    i, j = (a.ravel() for a in np.meshgrid(np.arange(ex), np.arange(ey), indexing="ij"))
    node = np.stack([i * NY + j, (i + 1) * NY + j, (i + 1) * NY + j + 1, i * NY + j + 1], 1)
    dof = np.stack([2 * node, 2 * node + 1], 2).reshape(ne, 8)
    hx, hy = np.diff(xs)[i], np.diff(ys)[j]
    area = hx * hy / 4  # of one of the four integration points

    # strain from displacement, with the mean dilatation of the cell (creep keeps the volume)
    DX = np.stack([SX * (1 + SY * b) / 4 for _, b in GAUSS])[None] * 2 / hx[:, None, None]
    DY = np.stack([SY * (1 + SX * a) / 4 for a, _ in GAUSS])[None] * 2 / hy[:, None, None]
    B = np.zeros((ne, 4, 4, 8))
    B[:, :, 0, 0::2], B[:, :, 1, 1::2] = DX, DY
    B[:, :, 3, 0::2], B[:, :, 3, 1::2] = DY / 2, DX / 2
    dil = B[:, :, 0] + B[:, :, 1]
    B[:, :, :3] += ((dil.mean(1)[:, None] - dil) / 3)[:, :, None]
    DEV = np.eye(4) - np.outer(ONE, ONE) / 3
    HOOKE = 2 * G * DEV + bulk * np.outer(ONE, ONE)
    force = np.einsum("egai,a,ab,e->egib", B, WT, HOOKE, area, optimize=True)  # from elastic strain

    given = elastic_field(xs, ys)
    fix = np.zeros((NX, NY, 2), bool)
    fix[0] = fix[-1] = True
    fix[:, -1] = True
    fix[xs >= 0, 0, 1] = True
    gx = (((xs[:-1] + xs[1:]) / 2)[:, None] + np.diff(xs)[:, None] * np.array([-Q, Q]) / 2).ravel()

    def response(u):
        """Elastic strain and forces on the nodes. The creep strain follows from implicit steps
        along the lines y = const, from the edge ahead. keep and turn: derivative of one step."""
        eps = np.einsum("egai,ei->ega", B, u[dof], optimize=True)
        d = (eps @ DEV).reshape(ex, ey, 2, 2, 4).transpose(0, 2, 1, 3, 4).reshape(2 * ex, ey, 2, 4)
        c, p = np.zeros_like(d), np.zeros((ey, 2, 4))
        keep, turn = np.zeros((2 * ex, ey, 2)), np.zeros_like(d)
        for m in range(2 * ex - 1, -1, -1):
            s = 2 * G * (d[m] - p)
            trial = np.sqrt(1.5 * (s**2 @ WT)) + 1e-300
            k = 3 * G * (gx[m + 1] - gx[m] if m < 2 * ex - 1 else xs[-1] - gx[m])
            z = relax(trial, k, n)
            c[m] = p = p + (1 - z / trial)[..., None] * s / (2 * G)
            keep[m] = z / trial
            fall = np.maximum(z / trial - 1 / (1 + k * n * z ** (n - 1)), 0)
            turn[m] = np.sqrt(1.5 * fall)[..., None] * s / trial[..., None]
        el = eps - c.reshape(ex, 2, ey, 2, 4).transpose(0, 2, 1, 3, 4).reshape(ne, 4, 4)
        load = np.einsum("egib,egb->ei", force, el, optimize=True)
        F = np.bincount(dof.ravel(), load.ravel(), N)
        F[fix.ravel()] = 0
        return el, F, keep, turn

    def derivative(keep, turn):
        """Solver for the full derivative. A strip of cells couples all its nodes, because the
        creep strain remembers the line. The equations are block tridiagonal in these lines."""
        K = np.zeros((ey, 2 * L, 2 * L))
        P = np.zeros((ey, 2, 4, 2 * L))  # derivative of the creep strain
        for m in range(2 * ex - 1, -1, -1):
            k, a = divmod(m, 2)
            cell, g = slice(k * ey, (k + 1) * ey), slice(2 * a, 2 * a + 2)
            at = np.array([2 * k, 2 * k + 2, L + 2 * k + 2, L + 2 * k])
            at = np.stack([at, at + 1], 1).ravel()
            A = (
                keep[m][..., None, None] * np.eye(4)
                - turn[m][..., None] * (turn[m] * WT)[..., None, :]
            )
            P[..., 2 * k : L] = A @ P[..., 2 * k : L]
            P[..., L + 2 * k :] = A @ P[..., L + 2 * k :]
            P[..., at] += (np.eye(4) - A) @ (DEV @ B[cell, g])
            K[:, at] -= (force[cell, g] @ P).sum(1)
            K[np.ix_(np.arange(ey), at, at)] += (force[cell, g] @ B[cell, g]).sum(1)
        held = fix.transpose(1, 0, 2).reshape(NY, L)
        low, up = K[:, L:, :L], K[:, :L, L:]
        factor = []
        for r in range(ey):  # the line r = ey is held
            D = K[r, :L, :L] + (K[r - 1, L:, L:] if r else 0)
            up[r][held[r]] = 0
            D[held[r]] = 0
            D[:, held[r]] = 0
            D[held[r], held[r]] = np.abs(D.diagonal()).max()
            if r:
                low[r - 1][held[r]] = 0
                low[r - 1][:, held[r - 1]] = 0
                D = D - low[r - 1] @ factor[-1][1]
            if r < ey - 1:
                up[r][:, held[r + 1]] = 0
            lu = la.lu_factor(D, check_finite=False)
            factor.append((lu, la.lu_solve(lu, up[r])))

        def step(F):
            x = -F.reshape(NX, NY, 2).transpose(1, 0, 2).reshape(NY, L)
            x[ey] = 0
            for r in range(ey):
                if r:
                    x[r] -= low[r - 1] @ x[r - 1]
                x[r] = la.lu_solve(factor[r][0], x[r])
            for r in range(ey - 2, -1, -1):
                x[r] -= factor[r][1] @ x[r + 1]
            return x.reshape(NY, NX, 2).transpose(1, 0, 2).ravel()

        return step

    def stress(el):
        return el @ HOOKE

    # Newton's method. A step is halved until the next correction, with the same derivative, is
    # smaller. Displacements count in relation to the root of the distance from the tip
    dist = np.maximum(np.abs(xs)[:, None], ys[None])
    scale = (
        np.repeat(1 / np.sqrt(dist + rmin), 2, axis=0).reshape(NX, 2, NY).transpose(0, 2, 1).ravel()
    )
    u = given.copy() if start is None else np.where(fix.ravel(), given, refine(*start, xs, ys))
    el, F, keep, turn = response(u)
    for _ in range(itmax):
        step = derivative(keep, turn)
        du = step(F)
        size, part = np.linalg.norm(scale * du), 1.0
        while True:
            new = response(u + part * du)
            if np.linalg.norm(scale * step(new[1])) < (1 - part / 4) * size or part < 1e-3:
                break
            part /= 2
        u = u + part * du
        el, F, keep, turn = new
        res = np.abs(scale * du).max() / np.abs(scale * u).max()
        if res < tol:
            break
    else:
        raise RuntimeError(f"no solution for n = {n}, R = {R}: residual {res:.1e}")

    sig = stress(el)
    U = (sig * el) @ WT / 2
    dev = sig - (sig @ ONE / 3)[..., None] * ONE
    diss = np.sqrt(1.5 * (dev**2 @ WT)) ** (n + 1)
    ue = u[dof]
    ux = np.einsum("egi,ei->eg", DX, ue[:, 0::2])
    vx = np.einsum("egi,ei->eg", DX, ue[:, 1::2])
    V1 = U - sig[..., 0] * ux - sig[..., 3] * vx
    V2 = -sig[..., 3] * ux - sig[..., 1] * vx
    dist = dist.ravel()
    far, big = dist[node].max(1), np.abs(sig).max((1, 2))
    shape = np.stack([(1 + SX * a) * (1 + SY * b) / 4 for a, b in GAUSS])
    out = []
    for r, beyond in pairwise(ys[3:]):
        q = (dist <= r * (1 + 1e-9)).astype(float)[node]  # 1 inside, 0 outside, one cell between
        g1, g2 = np.einsum("egi,ei->eg", DX, q), np.einsum("egi,ei->eg", DY, q)
        flux = -2 * ((V1 * g1 + V2 * g2) * area[:, None]).sum()
        inside = 2 * (diss * (q @ shape.T) * area[:, None]).sum()
        out.append(((r + beyond) / 2, flux, inside, big[far > r * (1 + 1e-9)].max()))
    return ((u, (xs, ys)), np.array(out))


MESHES = (45, 90)
EXPONENTS = (2.0, 2.5, 3.0, 4.0, 6.0, 9.82)
CLOSER = [(n, 1.0, 1e-9, MESHES) for n in (3.0, 4.0)]
CASES = [(n, R, 1e-6, MESHES) for n in reversed(EXPONENTS) for R in (100.0, 1.0)]


def crack_case(a):
    """The flux near the tip, and the balance of energy inside the half width R/2. At the edge
    itself the given displacement does not fit the material that has crept, and the flux depends
    on the mesh."""
    n, R, rmin, meshes = a
    rows, last = [], None
    near = 10 * rmin
    for m in (4.0, 6.0):  # a high exponent starts from the solution for a lower one
        if m < n:
            last, _ = solve(m, R, rmin, meshes[0], last)
    for nx in meshes:
        last, o = solve(n, R, rmin, nx, last)

        def at(r, k, o=o):
            return float(np.exp(np.interp(np.log(r), np.log(o[:, 0]), np.log(np.abs(o[:, k])))))

        flux = [at(near * 10.0**k, 1) for k in (4, 3, 2, 1, 0)]
        slope = np.log(flux[2] / flux[4]) / np.log(100)
        stress = -np.log(at(100 * near, 3) / at(near, 3)) / np.log(100)
        supply = at(R / 2, 1)
        gap = (flux[4] + at(R / 2, 2) - at(near, 2)) / supply - 1
        rows.append((n, R, 2 * nx**2, flux, slope, stress, supply, gap))
    return rows


def tables():
    zero = identity()
    assert zero == 0, zero
    with Pool(4) as pool:
        *chains, (_, three), (_, four) = pool.map(crack_case, [*CASES, *CLOSER], 1)
    found = sorted((row for rows in chains for row in rows), key=lambda c: c[:3])
    lines = [
        "**Table 4. Opening mode**, plane strain, Poisson's ratio 0.3. "
        "Energy flux through a square of half width r around the tip.",
        "",
        "| n | R | cells | r = 0.1 | r = 0.01 | r = 1e-3 | r = 1e-4 | r = 1e-5 "
        "| exponent of r, 1e-5 to 1e-3 | (n-3)/(n-1) | stress exponent | limit 2/(n+1) "
        "| error of the energy balance |",
        "|" + "---|" * 13,
    ]
    for n, R, cells, flux, slope, stress, _, gap in found:
        known = f"{(n - 3) / (n - 1):.2f}" if n >= 3 else "none"
        lines.append(
            f"| {n:g} | {R:g} | {cells} | "
            + " | ".join(f"{v:.3g}" for v in flux)
            + f" | {slope:.2f} | {known} | {stress:.3f} | {2 / (n + 1):.3f} | {100 * gap:+.1f} % |"
        )
    n3 = next(c[3] for c in found if c[:3] == (3.0, 100.0, 2 * MESHES[-1] ** 2))
    grow = ", ".join(f"{1 / b - 1 / a:.2f}" for a, b in pairwise(n3))
    supply = [c[6] for c in found]

    def worst(k):
        return max(abs(rows[0][3][k] / rows[1][3][k] - 1) for rows in chains)

    lines += [
        "",
        f"At n = 3 and R = 100 the inverse of the flux grows by {grow} "
        "in the four decades from r = 0.1 to r = 1e-5.",
        "",
        *(
            f"At n = {c[0]:g} and R = 1, on a mesh that goes closer to the tip, the flux is "
            f"{c[3][2]:.3g}, {c[3][3]:.3g} and {c[3][4]:.3g} at r = 1e-6, 1e-7 and 1e-8. "
            f"From 1e-8 to 1e-6 its exponent is {c[4]:.2f} and the stress exponent {c[5]:.3f}."
            for c in (three, four)
        ),
        "",
        "Largest difference of the flux between the two meshes: "
        + ", ".join(
            f"{100 * worst(k):.1f} % at r = {r}" for k, r in ((0, "0.1"), (2, "1e-3"), (4, "1e-5"))
        )
        + ".",
        "",
        f"The flux through the square of half width R/2 is {min(supply):.2f} to {max(supply):.2f}. "
        f"The elastic field alone has {1 - NU**2:.2f}.",
    ]
    return "\n".join([*lines, "", elastic_table()])


if __name__ == "__main__":
    text = tables()
    print(text)
    if "--write" in sys.argv:
        page = Path(__file__).with_name("README.md")
        new, count = re.subn(
            r"(<!-- opening mode -->\n).*?(<!-- end of opening mode -->)",
            lambda m: m[1] + text + "\n" + m[2],
            page.read_text(),
            flags=re.S,
        )
        assert count == 1, "the marks for the table are missing in README.md"
        page.write_text(new)
