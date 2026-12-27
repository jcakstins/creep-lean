"""Computer algebra for a bar and for a body whose modulus grows (statements W2, W6, W8 and W17 in
`lean/Part8`).

Model. The bar has the compliance S(t), one over its modulus, which falls. The strain that the
elastic law leaves has the rate c'. New stiffness forms free of stress, so

    S sigma' + c' = eps'            (rate form)

and not   sigma = (eps - c) / S     (total form).

Each step ends in an assertion that an expression simplifies to zero.

Run from numerics/:   uv run python symbolic/stiffness.py
"""

import sympy as sp

t = sp.symbols("t", real=True)
E, E2, x, y, s0 = sp.symbols("E E_2 x y s_0", positive=True)
S, sigma, c, f = (sp.Function(name)(t) for name in ("S", "sigma", "c", "f"))


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The rate form is the total form with one more strain f, whose rate is -S' sigma. So a program
#    that only knows the total form gives the right answer if this rate is added to the creep rate.
strain = S * sigma + c + f
rate = sp.diff(strain, t).subs(sp.diff(f, t), -sp.diff(S, t) * sigma)
step(
    "eps = S sigma + c + f, f' = -S' sigma  gives  S sigma' + c' = eps'",
    is_zero(rate - (S * sp.diff(sigma, t) + sp.diff(c, t))),
)

# 2. The elastic energy of a difference x of two stresses with two parts. The compliance is any
#    symmetric matrix. The energy changes by the work of x on S x', and by the growth of the
#    stiffness, which can only lower it.
X = sp.Matrix([sp.Function(f"x_{i}")(t) for i in (1, 2)])
S_ = {name: sp.Function(f"S_{name}")(t) for name in ("11", "12", "22")}
C = sp.Matrix([[S_["11"], S_["12"]], [S_["12"], S_["22"]]])
energy = X.dot(C * X) / 2
step(
    "(x S x / 2)' = x S x' + x S' x / 2",
    is_zero(sp.diff(energy, t) - X.dot(C * sp.diff(X, t)) - X.dot(sp.diff(C, t) * X) / 2),
)

# 3. Two runs of one body: S x' = Y v' - d, with v the difference of the displacements, Y v its
#    strain and d the difference of the rates of the inelastic strains. The stress x balances the
#    load k P, which stays the same: Y^T x = k P.
V = sp.Matrix([sp.Function(f"v_{i}")(t) for i in (1, 2)])
Y = sp.Matrix(2, 2, sp.symbols("Y_11 Y_12 Y_21 Y_22", real=True))
d = sp.Matrix(sp.symbols("d_1 d_2", real=True))
of_the_load = (Y.T * X).dot(sp.diff(V, t))
found = X.dot(Y * sp.diff(V, t) - d) + X.dot(sp.diff(C, t) * X) / 2 - of_the_load
step(
    "(x S x / 2 - k P(v))' = -x d + x S' x / 2",
    is_zero(found - (-X.dot(d) + X.dot(sp.diff(C, t) * X) / 2)),
)

#    At the start and at the end the energy is compared with that of the elastic answer to the load:
#    with the displacement u_1 the stress sigma_1 = S^-1 Y u_1 balances P. Of all stresses that
#    balance k P, k sigma_1 stores the least.
kk = sp.symbols("k", positive=True)
C1 = sp.Matrix([[*sp.symbols("S_a S_b")], [*sp.symbols("S_b S_c")]])
shape = sp.Matrix(sp.symbols("Y_1 Y_2", real=True))
u1 = 1 / (shape.T * C1.inv() * shape)[0]  # the load P has the size 1
answer = C1.inv() * shape * u1
other = sp.symbols("q", real=True)
balances = kk * answer + other * sp.Matrix([-shape[1], shape[0]])
rest = balances - kk * answer
step(
    "W(x) = k^2 P(u_1) / 2 + W(x - k sigma_1) for every x that balances k P",
    is_zero(balances.dot(C1 * balances) / 2 - kk**2 * u1 / 2 - rest.dot(C1 * rest) / 2),
)

# 4. The loop: strain to x with E, let the modulus grow to E2 with the strain held, let the bar go.
#    Total form: the stress jumps from E x to E2 x, and the bar gives out more than was put in.
put_in = sp.integrate(E * y, (y, 0, x))
total = put_in - sp.integrate(E2 * y, (y, 0, x))
step("total form: work put in = -(E2 - E) x^2 / 2", is_zero(total + (E2 - E) * x**2 / 2))
#    Rate form: the stress stays E x. It falls to zero with the slope E2 before the strain is back.
left = x - E * x / E2
back = sp.integrate(E * x - E2 * (x - y), (y, left, x))
step("rate form: the strain left is (1 - E / E2) x", is_zero(E * x - E2 * (x - left)))
step(
    "rate form: work put in = E x^2 / 2 (1 - E / E2), which is not negative",
    is_zero(put_in - back - E * x**2 / 2 * (1 - E / E2)),
)

# 5. Another course of the stiffness, S2(t): the same stresses and strains are a run of the bar with
#    S(t) if the rate (S2 - S) sigma' counts as creep.
S2 = sp.Function("S_2")(t)
other = S2 * sp.diff(sigma, t) + sp.diff(c, t)
own = S * sp.diff(sigma, t) + sp.diff(c, t) + (S2 - S) * sp.diff(sigma, t)
step("S2 sigma' + c' = S sigma' + (c' + (S2 - S) sigma')", is_zero(other - own))

# 6. Hooke's law in three dimensions: the energy of a stress is a fixed form over the modulus, so it
#    falls as the modulus grows with one Poisson's ratio.
nu = sp.symbols("nu", real=True)
a = sp.Matrix(3, 3, sp.symbols("a_1:10", real=True))
strain = ((1 + nu) * a - nu * a.trace() * sp.eye(3)) / E
form = E * (a.T * strain).trace()
deviator = a - a.trace() / 3 * sp.eye(3)
step(
    "Hooke: E (S a : a) = (1 + nu) |dev a|^2 + (1 - 2 nu) (tr a)^2 / 3, without E",
    is_zero(form - (1 + nu) * (deviator.T * deviator).trace() - (1 - 2 * nu) * a.trace() ** 2 / 3),
)

print("all steps hold")
