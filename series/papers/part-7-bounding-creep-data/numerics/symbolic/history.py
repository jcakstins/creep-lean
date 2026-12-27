"""Computer algebra for the history of a structure (statements R in `lean/Part7/Existence.lean`).

Model. Three fibres at the depths 1, 0, -1 stretch and bend. The displacements are the stretch u and
the turn w, and the strain of fibre i is u + y_i w. Fibre i has the compliance S_i, the share W_i of
the area, the stress s_i and the creep strain c_i:

    S_i s_i + c_i = u + y_i w,        sum_i W_i s_i = N,        sum_i W_i y_i s_i = M.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/history.py
"""

import sympy as sp

FIBRES = range(3)
DEPTHS = (1, 0, -1)
t = sp.symbols("t", real=True)
S = sp.symbols("S_1:4", positive=True)
W = sp.symbols("W_1:4", positive=True)
N, M = (sp.Function(name)(t) for name in ("N", "M"))


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


def stresses(creep: tuple) -> list[sp.Expr]:
    """The stresses for given creep strains under the load N, M, from the three equations."""
    u, w = sp.symbols("u w", real=True)
    s = [(u + y * w - c) / S[i] for i, (y, c) in enumerate(zip(DEPTHS, creep, strict=True))]
    solved = sp.solve(
        [
            sum(W[i] * s[i] for i in FIBRES) - N,
            sum(W[i] * y * s[i] for i, y in enumerate(DEPTHS)) - M,
        ],
        (u, w),
    )
    return [x.subs(solved) for x in s]


# 1. Two histories under the same load, with the creep strains c and g. The energy of the difference
#    x of their stresses changes by the work of x on the difference of the creep rates (R2). For
#    g = 0 the second is the elastic stress, which gives the first step of the existence (R1).
c = tuple(sp.Function(f"c_{i}")(t) for i in range(1, 4))
g = tuple(sp.Function(f"g_{i}")(t) for i in range(1, 4))
x = [one - other for one, other in zip(stresses(c), stresses(g), strict=True)]
energy = sum(W[i] * S[i] * x[i] ** 2 for i in FIBRES) / 2
work = -sum(W[i] * x[i] * sp.diff(c[i] - g[i], t) for i in FIBRES)
step(
    "two histories: d/dt energy = - sum W x (dc/dt - dg/dt)",
    is_zero(sp.together(sp.diff(energy, t) - work)),
)

# 2. Norton creep never slows down with more stress (R3). Two deviators have the sizes p and q and
#    the angle z between them. The rates have the sizes p^n and q^n in the same directions.
p, q, n = sp.symbols("p q n", positive=True)
z = sp.symbols("z", real=True)
one, other = sp.Matrix([p, 0]), q * sp.Matrix([sp.cos(z), sp.sin(z)])
product = (p ** (n - 1) * one - q ** (n - 1) * other).dot(one - other)
split = (p**n - q**n) * (p - q) + (p**n * q + q**n * p) * (1 - sp.cos(z))
step(
    "Norton: (f(x) - f(y)) : (x - y) = (p^n - q^n)(p - q) + (p^n q + q^n p)(1 - cos z)",
    is_zero(sp.powsimp(sp.expand(product - split))),
)

print("all steps hold")
