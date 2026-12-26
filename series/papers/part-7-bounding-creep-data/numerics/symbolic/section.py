"""Computer algebra for a beam section that can stretch and bend (statement E in
`lean/Part7/Section.lean`), and for the test that two runs need (statement D).

Model. Fibre i has the stiffness W_i (modulus 1) and the depth y_i. The section stays plane: the
strain is a + k y_i. The axial force and the moment are given.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/section.py
"""

import sympy as sp

t, n = sp.symbols("t n", positive=True)
k = sp.symbols("k", nonnegative=True)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The redistribution matrix. Minimising the elastic energy sum W_i (a + k y_i - c_i)^2 over the
#    stretch a and the curvature k gives the strain sum_j R_ij c_j with
#    R_ij = W_j (1 / A + y_i y_j / I), A = sum W, I = sum W y^2, when sum W y = 0.
W = sp.symbols("W_1:4", positive=True)
y_1, y_2 = sp.symbols("y_1 y_2", real=True)
y = (y_1, y_2, -(W[0] * y_1 + W[1] * y_2) / W[2])  # depths from the centroid
c = sp.symbols("c_1:4", real=True)
stretch, curvature = sp.symbols("a kappa", real=True)
energy = sum(W[i] * (stretch + curvature * y[i] - c[i]) ** 2 for i in range(3)) / 2
best = sp.solve([sp.diff(energy, stretch), sp.diff(energy, curvature)], [stretch, curvature])
A, second = sum(W), sum(W[i] * y[i] ** 2 for i in range(3))


def R(i: int, j: int) -> sp.Expr:
    return W[j] * (1 / A + y[i] * y[j] / second)


step(
    "R_ij = W_j (1 / A + y_i y_j / I)",
    all(
        is_zero(
            sp.together(
                best[stretch] + best[curvature] * y[i] - sum(R(i, j) * c[j] for j in range(3))
            )
        )
        for i in range(3)
    ),
)

# 2. Two fibres at different depths always differ from one displacement: the determinant that would
#    vanish if they moved together is W_i W_j (y_i - y_j)^2 / (A I). So a section that two runs
#    bound has R_ij = 0 between different depths, which is y_i y_j = -I / A (E1).
step(
    "R_11 R_22 - R_12 R_21 = W_1 W_2 (y_1 - y_2)^2 / (A I)",
    is_zero(
        sp.together(
            R(0, 0) * R(1, 1) - R(0, 1) * R(1, 0) - W[0] * W[1] * (y[0] - y[1]) ** 2 / (A * second)
        )
    ),
)
# With three depths that would need y_1 y_2 = y_1 y_3 = -I / A, so y_2 = y_3: not three depths.
p, q, r = sp.symbols("p q r", real=True)
step("y_1 y_2 - y_1 y_3 = y_1 (y_2 - y_3)", is_zero(p * q - p * r - p * (q - r)))

# 3. Three equal fibres at depths -1, 0, 1 under a unit stress. Only the part c_1 - 2 c_2 + c_3 of
#    the creep strains does not fit a plane, and it alone sets the stresses.
three = {W[0]: 1, W[1]: 1, W[2]: 1, y_1: -1, y_2: 0}
bend = c[0] - 2 * c[1] + c[2]
stress = [1 + sum(R(i, j).subs(three) * c[j] for j in range(3)) - c[i] for i in range(3)]
step(
    "three fibres: stresses 1 - z/6, 1 + z/3, 1 - z/6 with z = c_1 - 2 c_2 + c_3",
    all(
        is_zero(stress[i] - (1 + s * bend))
        for i, s in enumerate((-sp.Rational(1, 6), sp.Rational(1, 3), -sp.Rational(1, 6)))
    ),
)

# 4. Creep in proportion to stress, the third fibre k times as fast (E2). With x the extra stress
#    of the outer fibres, x' = (1 - k)/6 - (5 + k)/6 x. Its solution, and the creep strains.
rates = [stress[0], stress[1], k * stress[2]]
x = sp.symbols("x", real=True)
extra_rate = -(rates[0] - 2 * rates[1] + rates[2]) / 6
as_x = sp.expand(extra_rate.subs(c[0], 2 * c[1] - c[2] - 6 * x))
step("x' = (1 - k)/6 - (5 + k)/6 x", is_zero(as_x - ((1 - k) / 6 - (5 + k) / 6 * x)))
extra = (1 - k) / (5 + k) * (1 - sp.exp(-(5 + k) / 6 * t))
step(
    "x(t) = (1 - k)/(5 + k) (1 - exp(-(5 + k) t / 6)) solves it, from x(0) = 0",
    is_zero(sp.diff(extra, t) - as_x.subs(x, extra)) and is_zero(extra.subs(t, 0)),
)
strain = (1 - k) / (5 + k) * (t - (1 - sp.exp(-(5 + k) / 6 * t)) / ((5 + k) / 6))
creep = [t + strain, t - 2 * strain, k * (t + strain)]
history = dict(zip(c, creep, strict=True))
step(
    "the closed forms of E2 satisfy the equations",
    all(is_zero(sp.diff(creep[i], t) - rates[i].subs(history)) for i in range(3)),
)
step(
    "the stress of the first fibre tends to 6 / (5 + k)",
    is_zero(1 + (1 - k) / (5 + k) - 6 / (5 + k)),
)
step(
    "that is 12/11 (9 %) for k = 1/2 and 6/5 (20 %) for k = 0",
    (6 / (5 + k)).subs(k, sp.Rational(1, 2)) == sp.Rational(12, 11)
    and (6 / (5 + k)).subs(k, 0) == sp.Rational(6, 5),
)

# 5. Any power law (E3). In the steady state the creep rates lie on a line:
#    (1 + k)(1 + x)^n = 2 (1 - 2x)^n. With q^n = 2 / (1 + k) that is 1 + x = q (1 - 2x).
q = (2 / (1 + k)) ** (1 / n)
steady = (q - 1) / (1 + 2 * q)
step(
    "x = (q - 1)/(1 + 2q) gives 1 + x = q (1 - 2x)",
    is_zero(sp.together(1 + steady - q * (1 - 2 * steady))),
)
step("q^n = 2 / (1 + k), so the creep rates lie on a line", is_zero(q**n - 2 / (1 + k)))
step(
    "for n = 1 this is the limit of E2",
    is_zero(sp.together(steady.subs(n, 1) - (1 - k) / (5 + k))),
)

print("all steps hold")
