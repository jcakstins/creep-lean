"""Computer algebra for the weak form of a body (statement N in `lean/Part7/WeakForm.lean`).

Model. First a body in three dimensions with any stress and any displacement. Then a wall whose
modulus changes through its depth y, with a creep strain that changes with depth and time. It stays
plane, so its strain is a + kappa y. No mesh is used: the sums of `one_run.py` are integrals here.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/weak_form.py
"""

import sympy as sp


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The work of a symmetric stress on the slopes of v is its work on the strain of v, and the
#    divergence of the vector sigma v is that work plus v times the divergence of sigma.
place = sp.symbols("x_1:4", real=True)
stress = sp.Matrix(3, 3, lambda i, j: sp.Function(f"sigma_{min(i, j) + 1}{max(i, j) + 1}")(*place))
v = [sp.Function(f"v_{j}")(*place) for j in range(1, 4)]
strain = sp.Matrix(3, 3, lambda i, j: (sp.diff(v[j], place[i]) + sp.diff(v[i], place[j])) / 2)
work = sum(stress[i, j] * strain[i, j] for i in range(3) for j in range(3))
flux = [sum(stress[i, j] * v[j] for j in range(3)) for i in range(3)]
divergence = sum(sp.diff(flux[i], place[i]) for i in range(3))
unbalanced = [sum(sp.diff(stress[i, j], place[i]) for i in range(3)) for j in range(3)]
step(
    "div (sigma v) = sigma : epsilon(v) + v . div sigma",
    is_zero(divergence - work - sum(v[j] * unbalanced[j] for j in range(3))),
)

# 2. In a block with the sides A and B, with the force f = -div sigma in each unit of volume, the
#    work of the stress is that of f and of the tractions on the four faces (N1). The stress and
#    the displacement are any polynomials of the second degree.
X, Y, A, B = sp.symbols("X Y A B", positive=True)


def polynomial(name: str) -> sp.Expr:
    terms = (1, X, Y, X**2, X * Y, Y**2)
    return sum(c * term for c, term in zip(sp.symbols(f"{name}_0:6"), terms, strict=True))


xx, xy, yy, v_1, v_2 = (polynomial(name) for name in ("p", "q", "r", "u", "w"))
force = (-sp.diff(xx, X) - sp.diff(xy, Y), -sp.diff(xy, X) - sp.diff(yy, Y))
inside = xx * sp.diff(v_1, X) + yy * sp.diff(v_2, Y) + xy * (sp.diff(v_1, Y) + sp.diff(v_2, X))


def over_block(field: sp.Expr) -> sp.Expr:
    return sp.integrate(sp.expand(field), (X, 0, A), (Y, 0, B))


def ends(field: sp.Expr, across: sp.Symbol, side: sp.Symbol) -> sp.Expr:
    return field.subs(across, side) - field.subs(across, 0)


faces = sp.integrate(sp.expand(ends(xx * v_1 + xy * v_2, X, A)), (Y, 0, B))
faces += sp.integrate(sp.expand(ends(xy * v_1 + yy * v_2, Y, B)), (X, 0, A))
step(
    "in a block: work of the stress = work of the forces and tractions",
    is_zero(over_block(inside) - over_block(force[0] * v_1 + force[1] * v_2) - faces),
)

#    A second block, from A to 2 A, is a layer on the first (N5). Its stress is another polynomial,
#    but the two tractions on the face between them agree. The displacement is one field. The stress
#    along the face may jump. The work of both blocks is that of the forces and of the tractions on
#    the outer faces alone.
xx_2, xy_2, yy_2 = (polynomial(name) for name in ("a", "b", "c"))
xx_2, xy_2 = (
    there - there.subs(X, A) + here.subs(X, A) for there, here in ((xx_2, xx), (xy_2, xy))
)
force_2 = (-sp.diff(xx_2, X) - sp.diff(xy_2, Y), -sp.diff(xy_2, X) - sp.diff(yy_2, Y))
inside_2 = xx_2 * sp.diff(v_1, X) + yy_2 * sp.diff(v_2, Y)
inside_2 += xy_2 * (sp.diff(v_1, Y) + sp.diff(v_2, X))


def over_layer(field: sp.Expr) -> sp.Expr:
    return sp.integrate(sp.expand(field), (X, A, 2 * A), (Y, 0, B))


outer = (xx_2 * v_1 + xy_2 * v_2).subs(X, 2 * A) - (xx * v_1 + xy * v_2).subs(X, 0)
outer = sp.integrate(sp.expand(outer), (Y, 0, B))
outer += sp.integrate(sp.expand(ends(xy * v_1 + yy * v_2, Y, B)), (X, 0, A))
outer += sp.integrate(sp.expand(ends(xy_2 * v_1 + yy_2 * v_2, Y, B)), (X, A, 2 * A))
forces = over_block(force[0] * v_1 + force[1] * v_2)
forces += over_layer(force_2[0] * v_1 + force_2[1] * v_2)
step(
    "a block and a layer on it: the face between them does no work",
    is_zero(over_block(inside) + over_layer(inside_2) - forces - outer),
)
jump = (yy_2 - yy).subs(X, A)
step("though the stress along that face jumps", not is_zero(jump))

# 3. The difference x of the stresses of trial and truth carries no load in the question of damage,
#    and x / E + e = a + kappa y, where e is the difference of the creep strains. Solve for a and
#    kappa in a wall with the modulus E = 1 + g y.
t = sp.symbols("t", nonnegative=True)
y = sp.symbols("y", nonnegative=True)
g = sp.symbols("g", positive=True)
modulus = 1 + g * y
crept = sum(sp.Function(f"e_{i}")(t) * y**i for i in range(3))
a, kappa = sp.symbols("a kappa", real=True)
left = modulus * (a + kappa * y - crept)


def through_wall(field: sp.Expr) -> sp.Expr:
    return sp.integrate(sp.expand(field), (y, 0, 1))


answer = sp.solve([through_wall(left), through_wall(y * left)], [a, kappa], dict=True)[0]
x = left.subs(answer)

# 4. Its elastic energy W = 1/2 int x^2 / E changes at the rate - int x de/dt and nothing else. This
#    is the step in which the stress of the true material drops out of the balance.
energy = through_wall(sp.cancel(sp.together(x / modulus)) * x) / 2
rate = -through_wall(x * sp.diff(crept, t))
step("d/dt W(x) = - int x de/dt dV", is_zero(sp.together(sp.diff(energy, t) - rate)))

# 5. The weak form of damage. The rate of damage is any function of place and time. Its integral
#    over the body with a weight, summed over time, is that of the damage with the same weight.
T = sp.symbols("T", positive=True)
speeds = sp.symbols("m_0:9", real=True)
speed = sum(speeds[3 * i + j] * y**i * t**j for i in range(3) for j in range(3))
weight = sum(c * y**i for i, c in enumerate(sp.symbols("b_0:3", real=True)))
damage = sp.integrate(speed, (t, 0, T))
step(
    "int w omega dV = int int w (rate of damage) dV dt",
    is_zero(through_wall(weight * damage) - sp.integrate(through_wall(weight * speed), (t, 0, T))),
)

print("all steps hold")
