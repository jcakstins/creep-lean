"""Computer algebra for structures with one displacement and for finite element models
(statements B, C, G and I in `lean/Part7/`), carried out for three points with symbolic parameters.

Model. Point i has the modulus E_i, the share phi_i of the volume, the stress s_i, the creep strain
c_i and a mismatch strain m_i. All strains are multiples b_i of one displacement w, and Q is the
load that does work on w:

    s_i / E_i + c_i + m_i = b_i w,        sum_i phi_i b_i s_i = Q.

A finite element model has several displacements, with a matrix Y in place of the column b.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/one_displacement.py
"""

import sympy as sp

POINTS = 3
INDEX = range(POINTS)
E = sp.symbols(f"E_1:{POINTS + 1}", positive=True)
phi = sp.symbols(f"phi_1:{POINTS + 1}", positive=True)
b = sp.symbols(f"b_1:{POINTS + 1}", positive=True)
c = sp.symbols(f"c_1:{POINTS + 1}", real=True)  # creep strains of one material
g = sp.symbols(f"g_1:{POINTS + 1}", real=True)  # creep strains of another
m = sp.symbols(f"m_1:{POINTS + 1}", real=True)
Q = sp.symbols("Q", real=True)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


def solve(creep: tuple) -> tuple[sp.Expr, list[sp.Expr]]:
    """Displacement and stresses for given creep strains, from the two model equations."""
    w = sp.symbols("w", real=True)
    stresses = [E[i] * (b[i] * w - creep[i] - m[i]) for i in INDEX]
    (value,) = sp.solve(sum(phi[i] * b[i] * stresses[i] for i in INDEX) - Q, w)
    return value, [s.subs(w, value) for s in stresses]


K = sum(phi[i] * b[i] ** 2 * E[i] for i in INDEX)  # the stiffness
displacement, stress = solve(c)

# 1. The displacement (B, `displacement_eq`): the load plus what the creep strains push, over K.
step(
    "w = (Q + sum phi_j b_j E_j (c_j + m_j)) / K",
    is_zero(displacement - (Q + sum(phi[j] * b[j] * E[j] * (c[j] + m[j]) for j in INDEX)) / K),
)


# 2. The coupling: how much stress a unit of creep strain at point j adds at point i. Between two
#    points it is a product of positive terms, so creep at one point never unloads another.
def coupling(i: int, j: int) -> sp.Expr:
    return E[i] * b[i] * phi[j] * b[j] * E[j] / K - (E[i] if i == j else 0)


step(
    "ds_i / dc_j = E_i b_i phi_j b_j E_j / K, less E_i when i = j",
    all(is_zero(sp.diff(stress[i], c[j]) - coupling(i, j)) for i in INDEX for j in INDEX),
)

# 3. Creep strains in the ratio of the strains b_i fit together, so they add no stress. This is the
#    row condition of A1, with equality.
step(
    "sum_j G_ij b_j = 0",
    all(is_zero(sum(coupling(i, j) * b[j] for j in INDEX)) for i in INDEX),
)

# 4. The step on which the comparison A1 rests. Let d_j = c_j - g_j be the lead of one material
#    over another, and let point 1 have the greatest d_j / b_j. The stress lead at point 1 is then
#    a sum of terms that are positive or zero times (d_j / b_j - d_1 / b_1), so it is not positive:
#    where a material leads most, it carries less stress and cannot gain.
_, stress_other = solve(g)
lead = [c[j] - g[j] for j in INDEX]
step(
    "stress lead at point 1 = sum_j G_1j b_j (d_j / b_j - d_1 / b_1)",
    is_zero(
        stress[0]
        - stress_other[0]
        - sum(coupling(0, j) * b[j] * (lead[j] / b[j] - lead[0] / b[0]) for j in INDEX if j != 0)
    ),
)

# 5. The same step for a continuous body (G1): with D the lead in displacement, the stress lead is
#    E_i (b_i D - d_i), and K D is the weighted sum of the leads in creep strain.
displacement_other, _ = solve(g)
D = displacement - displacement_other
step(
    "stress lead = E_i (b_i D - d_i)",
    all(is_zero(stress[i] - stress_other[i] - E[i] * (b[i] * D - lead[i])) for i in INDEX),
)
step(
    "K D = sum phi_i b_i E_i d_i",
    is_zero(K * D - sum(phi[i] * b[i] * E[i] * lead[i] for i in INDEX)),
)

# 6. The stress between two runs (B3): with creep strains lo_i <= c_i <= hi_i and displacements
#    w_lo <= w, the stress is that of the slow run less E_i (hi_i - lo_i), plus positive terms.
w, w_lo = sp.symbols("w w_lo", real=True)
lo, hi, ci, mi = sp.symbols("lo hi c m", real=True)
step(
    "s - (s_lo - E (hi - lo)) = E (b (w - w_lo) + (hi - c))",
    is_zero(
        E[0] * (b[0] * w - ci - mi)
        - (E[0] * (b[0] * w_lo - lo - mi) - E[0] * (hi - lo))
        - E[0] * (b[0] * (w - w_lo) + (hi - ci))
    ),
)

# 7. A finite element model (I1), here three entries and two displacements. R = Y K^-1 Y^T W with
#    W = E phi is a projection, W R is symmetric, and the stress is the elastic stress plus
#    E_i (sum_j R_ij c_j - c_i).
Y = sp.Matrix(POINTS, 2, sp.symbols("y_1:7", real=True))
W = sp.diag(*[E[i] * phi[i] for i in INDEX])
stiffness = Y.T * W * Y
inverse = stiffness.adjugate() / stiffness.det()
R = Y * inverse * Y.T * W
load = sp.Matrix(sp.symbols("Q_1:3", real=True))
creep, mismatch = sp.Matrix(c), sp.Matrix(m)
u = inverse * (load + Y.T * W * (creep + mismatch))
sigma = sp.diag(*E) * (Y * u - creep - mismatch)
shares = sp.diag(*phi)
step(
    "finite elements: the stresses balance the load",
    all(is_zero(sp.together(x)) for x in Y.T * shares * sigma - load),
)
step("finite elements: R R = R", all(is_zero(sp.together(x)) for x in R * R - R))
step("finite elements: W R is symmetric", all(is_zero(x) for x in W * R - (W * R).T))
elastic = sigma.subs(dict.fromkeys(c, 0))
step(
    "finite elements: stress = elastic stress + E (R c - c)",
    all(is_zero(sp.together(x)) for x in sigma - elastic - sp.diag(*E) * (R * creep - creep)),
)

# 8. Two equal bars with one strain w and no load. A given strain pulls the first with the stress s
#    and pushes the second. They creep at a_1 and a_2 times their stress, E = 1.
time, first, second, pull = sp.symbols("t a_1 a_2 s", positive=True)
crept = [sp.Function(f"c_{i}")(time) for i in (1, 2)]
common = sp.Symbol("w", real=True)
carried = [common - crept[0] + pull, common - crept[1] - pull]
shared = sp.solve(sum(carried), common)[0]
carried = [stress.subs(common, shared) for stress in carried]
laws = [
    sp.Eq(sp.diff(creep_, time), rate * stress)
    for creep_, rate, stress in zip(crept, (first, second), carried, strict=True)
]
solved = sp.dsolve(laws, crept, ics={creep_.subs(time, 0): 0 for creep_ in crept})
step(
    "two bars held against each other: the first creeps by 2 a_1 / (a_1 + a_2) of its first strain",
    is_zero(sp.limit(solved[0].rhs, time, sp.oo) - 2 * first / (first + second) * pull),
)

print("all steps hold")
