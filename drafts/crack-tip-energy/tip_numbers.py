"""Numbers for the draft on the energy that reaches the tip of a growing crack.

Units: mu = v = A = 1.

1. random_case: smooth random fields that satisfy conditions 1 to 3 (no equilibrium, no
   compatibility).
2. wake_case: a field with finite dissipation but without an envelope of finite dissipation.
3. solve: a crack with equilibrium, compatibility and the flow rule, by finite elements.

`uv run tip_numbers.py --write` writes the tables into results/. Without --write it compares the
numbers with these files. It needs less than a minute on 4 cores.

The iteration in solve stops at a residual of 1e-6. In the bodies of size 100 this leaves an error
in the last printed digits that depends on the type of the processor. The comparison then fails.
"""

import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
from itertools import pairwise
from multiprocessing import Pool

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from common.results import Table, keep

EXPONENTS = (2, 2.5, 3, 4, 6, 9.82)
FIELDS = (1, 4, 7, 10)  # the radii of random_case are 10^-k
WAKE = (3, 6, 9, 12, 15)  # those of wake_case
CRACK = (1, 2, 3, 4, 5)  # those of the crack
BODIES = ((100, 72), (1, 72), (1, 50))  # size of the body, and cells along the radius


# --- 1. random fields: tau = r^-s f(theta) with a smooth |f| < 1.
# The creep strain is integrated along y = const
def field(s, rng):
    c = rng.normal(size=(2, 9))
    k = np.arange(4)

    def ang(th):
        B = np.stack(
            [np.ones_like(th)]
            + [np.cos((j + 1) * th / 2) for j in k]
            + [np.sin((j + 1) * th / 2) for j in k]
        )
        g = np.tensordot(c, B, 1)
        return g / (1 + np.sqrt((g**2).sum(0)))  # |f| < 1

    def tau(x, y):
        r = np.hypot(x, y)
        return ang(np.arctan2(y, x)) * r ** (-s)

    return tau


def creep(tau, n, x, y, c0, m=960):
    """int_x^X |tau|^(n-1) tau dx' with nodes clustered at x'=0 on the scale |y|"""
    X = np.sqrt(np.maximum(1 - y**2, 0))
    a = np.abs(y)
    u0, u1 = np.arcsinh(x / a), np.arcsinh(X / a)
    g, w = np.polynomial.legendre.leggauss(24)
    P = m // 24
    e = np.linspace(0, 1, P + 1)
    t = (e[:-1, None] + np.diff(e)[:, None] * (g + 1) / 2).ravel()
    wt = (np.diff(e)[:, None] * w / 2).ravel()
    u = u0[:, None] + (u1 - u0)[:, None] * t
    xs = a[:, None] * np.sinh(u)
    T = tau(xs, np.broadcast_to(y[:, None], xs.shape))
    q = (T**2).sum(0) ** ((n - 1) / 2) * T
    return c0[:, None] + (q * a[:, None] * np.cosh(u) * (u1 - u0)[:, None] * wt).sum(-1)


def flux(tau, n, r, c0):
    g, w = np.polynomial.legendre.leggauss(24)  # nodes graded to th = 0, +-pi where y -> 0
    e = np.concatenate([[0], np.geomspace(1e-10, 0.5, 14)])
    e = np.concatenate([e, 1 - e[::-1][1:]]) * np.pi
    e = np.concatenate([-e[::-1][:-1], e])
    th = (e[:-1, None] + np.diff(e)[:, None] * (g + 1) / 2).ravel()
    wt = (np.diff(e)[:, None] * w / 2).ravel()
    x, y = r * np.cos(th), r * np.sin(th)
    t = tau(x, y)
    tn = t[0] * np.cos(th) + t[1] * np.sin(th)
    el = ((t**2).sum(0) / 2 * np.cos(th) - tn * t[0]) * r
    gc = creep(tau, n, x, y, c0)
    return (el * wt).sum(), (-tn * gc[0] * r * wt).sum()


def random_case(n):
    rng = np.random.default_rng(int(100 * n))
    s = 0.97 * 2 / (n + 1)
    out = []  # s < 2/(n+1): finite dissipation
    for _ in range(8):
        tau = field(s, rng)
        c0 = rng.normal(size=2) * 3
        out.append([sum(flux(tau, n, 10.0**-k, c0)) for k in FIELDS])
    return n, s, np.abs(np.array(out)).max(0)


def wake_case(_=None):
    """n = 4, tau_x = r^-0.38 sin^2(theta/2) + psi(x) |y|^-0.18, tau_y = 0.

    psi is a smooth bump on 1/4 < x < 3/4. |tau|^5 grows like r^-1.9 at the tip and like |y|^-0.9
    at the line, and both are integrable. The creep strain is zero on entry.
    """

    def tau(x, y):
        psi = np.where((x > 0.25) & (x < 0.75), np.sin(2 * np.pi * (x - 0.25)) ** 2, 0.0)
        return np.stack(
            [
                np.hypot(x, y) ** -0.38 * np.sin(np.arctan2(y, x) / 2) ** 2
                + psi * np.abs(y) ** -0.18,
                0 * x,
            ]
        )

    return [flux(tau, 4, 10.0**-k, np.zeros(2)) for k in WAKE]


# --- 3. the crack: finite elements on a grid graded towards the tip.
# The points of a row of cells lie on one line y = const, along which the material moves
def solve(n, R, rmin, nx, K=1.0, tol=1e-6, itmax=600):
    a = np.geomspace(rmin, R / 2, nx - 9)
    g = np.concatenate([[0], a, R - np.geomspace(R / 2, R / 50, 9)[1:], [R]])
    xs = np.concatenate([-g[::-1], g[1:]])
    ys = g
    NX, NY = len(xs), len(ys)

    def idx(i, j):
        return i * NY + j

    dx, dy = np.diff(xs), np.diff(ys)
    ci, cj = np.meshgrid(np.arange(NX - 1), np.arange(NY - 1), indexing="ij")
    ci, cj = ci.ravel(), cj.ravel()
    nod = np.stack([idx(ci, cj), idx(ci + 1, cj), idx(ci + 1, cj + 1), idx(ci, cj + 1)], 1)
    hx, hy = dx[ci], dy[cj]
    ar = hx * hy
    # one stress point per cell for creep, plus exact elastic stiffness (bilinear, full integration)
    gx = np.stack([-1, 1, 1, -1], 0)[None] / (2 * hx[:, None])
    gy = np.stack([-1, -1, 1, 1], 0)[None] / (2 * hy[:, None])
    kx = np.array([[2, -2, -1, 1], [-2, 2, 1, -1], [-1, 1, 2, -2], [1, -1, -2, 2]]) / 6.0
    ky = np.array([[2, 1, -1, -2], [1, 2, -2, -1], [-1, -2, 2, 1], [-2, -1, 1, 2]]) / 6.0
    Ke = (hy / hx)[:, None, None] * kx + (hx / hy)[:, None, None] * ky
    N = NX * NY
    KK = sp.csr_matrix(
        (Ke.ravel(), (np.repeat(nod, 4, 1).ravel(), np.tile(nod, (1, 4)).ravel())), (N, N)
    )
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    r = np.hypot(X, Y)
    th = np.arctan2(Y, X)
    wK = 2 * K * np.sqrt(r / (2 * np.pi)) * np.sin(th / 2)
    fix = np.zeros((NX, NY), bool)
    fix[0] = fix[-1] = fix[:, -1] = True
    fix[xs >= 0, 0] = True
    fix = fix.ravel()
    free = ~fix
    w0 = wK.ravel().copy()
    w0[free] = 0
    lu = sla.splu(KK[free][:, free].tocsc())
    rhs0 = -KK[free] @ w0

    def strain(w):
        W = w[nod]
        return (gx * W).sum(1), (gy * W).sum(1)

    shp = (NX - 1, NY - 1)

    def creep(ex, ey):
        """March along y = const from ahead of the crack into the wake by backward Euler."""
        ex, ey = ex.reshape(shp), ey.reshape(shp)
        cx = np.zeros(shp)
        cy = np.zeros(shp)
        px = np.zeros(NY - 1)
        py = np.zeros(NY - 1)
        for i in range(NX - 2, -1, -1):
            tx, ty = ex[i] - px, ey[i] - py
            t = np.hypot(tx, ty)
            dt = dx[i]
            s = np.minimum(
                t, (t / dt) ** (1 / n)
            )  # solve s + dt s^n = t (mu = A = 1), Newton from above: convex, monotone
            for _ in range(60):
                f = s + dt * s**n - t
                d = f / (1 + dt * n * s ** (n - 1))
                s = s - d
                if np.all(np.abs(d) <= 1e-13 * (s + 1e-300)):
                    break
            q = np.where(t > 0, 1 - s / np.where(t > 0, t, 1), 0)
            px = px + q * tx
            py = py + q * ty
            cx[i], cy[i] = px, py
        return cx.ravel(), cy.ravel()

    def step(w):
        ex, ey = strain(w)
        cx, cy = creep(ex, ey)
        F = np.bincount(
            nod.ravel(), ((gx * cx[:, None] + gy * cy[:, None]) * ar[:, None]).ravel(), N
        )
        v = w0.copy()
        v[free] = lu.solve(rhs0 + F[free])
        return v

    D = np.sqrt(KK.diagonal()[free])
    w = np.where(fix, w0, wK.ravel())
    Ws, Gs = [], []
    for _ in range(itmax):  # Anderson acceleration
        gw = step(w)
        f = (gw - w)[free]
        res = np.linalg.norm(D * f) / np.linalg.norm(D * gw[free])
        if res < tol:
            break
        Ws.append(gw[free])
        Gs.append(f)
        Ws, Gs = Ws[-25:], Gs[-25:]
        if len(Gs) > 1:
            dF = np.diff(np.array(Gs), axis=0).T
            dG = np.diff(np.array(Ws), axis=0).T
            c = np.linalg.lstsq(D[:, None] * dF, D * f, rcond=1e-12)[0]
            w = w.copy()
            w[free] = gw[free] - dG @ c
        else:
            w = gw
    ex, ey = strain(w)
    cx, cy = creep(ex, ey)
    tx, ty = (ex - cx).reshape(shp), (ey - cy).reshape(shp)
    ex = ex.reshape(shp)
    xm, ym = (xs[:-1] + xs[1:]) / 2, (ys[:-1] + ys[1:]) / 2
    dist = np.maximum(np.abs(xm)[:, None], ym[None])
    S = np.hypot(tx, ty)
    U = (tx**2 + ty**2) / 2
    A2 = (tx**2 + ty**2) ** ((n + 1) / 2) * ar.reshape(shp)

    def av(q, i):
        return (q[i - 1] + q[i]) / 2

    out = []
    o = NX // 2
    for k in range(2, nx - 1):  # square contours of half width g[k], both halves (factor 2)
        a, b, j = o + k, o - k, k
        right = ((av(U, a) - av(tx * ex, a)) * dy)[:j].sum()
        left = -((av(U, b) - av(tx * ex, b)) * dy)[:j].sum()
        q = -(ty * ex)
        top = (((q[:, j - 1] + q[:, j]) / 2) * dx)[b:a].sum()
        out.append((g[k], 2 * (right + left + top), 2 * A2[b:a, :j].sum(), S[dist > g[k]].max()))
    return np.array(out), res


def crack_case(a):
    o, res = solve(*a)
    assert res < 1e-5, (a, res)
    lr = np.log(o[:, 0])

    def at(r, k):
        return float(np.exp(np.interp(np.log(r), lr, np.log(o[:, k]))))

    def slope(k):
        return np.log(at(1e-3, k) / at(1e-5, k)) / np.log(100)

    G = [at(r, 1) for r in (10.0**-k for k in CRACK)]
    supply = o[-1, 1]
    lost = o[-1, 2] - at(1e-5, 2)
    return a, G, slope(1), -slope(3), supply, (G[4] + lost) / supply - 1


def radii(powers):
    """The columns of the energy flux at the radii 10^-k."""
    return {f"flux at r = 1e-{k}": "none" for k in powers}


def crack_columns():
    """The columns of a table of crack_case, here and in opening_mode.py."""
    return {
        "n": "none",
        "R": "none",
        "cells": "none",
        **radii(CRACK),
        "exponent of r in the flux, 1e-5 to 1e-3": "none",
        "stress exponent, 1e-5 to 1e-3": "none",
        "error of the energy balance": "none",
    }


def tables(fields, wake, cracks):
    return {
        "random-fields": Table(
            "Largest size of the energy flux among 8 smooth random fields within conditions 1 to "
            "3, stress r^-s f(θ), R = 1",
            {"n": "none", "s": "none", **radii(FIELDS)},
            [[n, s, *flux] for n, s, flux in fields],
        ),
        "wake-field": Table(
            "Energy flux of a field with finite dissipation but without an envelope of finite "
            "dissipation, n = 4, R = 1",
            {"part of the flux": "", **radii(WAKE)},
            [
                [name, *part]
                for name, part in zip(("elastic", "creep"), zip(*wake, strict=True), strict=True)
            ],
        ),
        "antiplane-crack": Table(
            "Crack in anti-plane shear with equilibrium and compatibility: energy flux through a "
            "square of half width r around the tip",
            crack_columns(),
            [
                [n, size, 2 * across**2, *flux, slope, stress, gap]
                for (n, size, _, across), flux, slope, stress, _, gap in cracks
            ],
        ),
    }


def remarks(cracks):
    """What the record of the work says about the crack beside the table."""
    near = next(flux for (n, size, *_), flux, *_ in cracks if (n, size) == (3, 100))
    rise = ", ".join(f"{1 / y - 1 / x:.2f}" for x, y in pairwise(near))
    supply = [case[4] for case in cracks]
    return (
        f"At n = 3 and R = 100 the inverse of the flux grows by {rise} in the four decades from "
        "r = 0.1 to r = 1e-5.\nThe energy supplied through the outermost contour is "
        f"{min(supply):.2f} to {max(supply):.2f}. The elastic field alone supplies 0.5."
    )


def main():
    cases = [(n, size, 1e-6, across) for n in EXPONENTS[::-1] for size, across in BODIES]
    with Pool(4) as pool:
        fields = pool.map_async(random_case, EXPONENTS, 1)
        wake = pool.apply_async(wake_case)
        cracks = sorted(pool.map(crack_case, cases, 1))
        found = tables(fields.get(), wake.get(), cracks)
    print(remarks(cracks), "\n")
    keep(__file__, found, "--write" in sys.argv)


if __name__ == "__main__":
    main()
