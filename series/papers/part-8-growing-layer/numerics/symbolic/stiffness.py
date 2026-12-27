"""Computer algebra for a bar whose modulus grows (statements W2, W8 and W17 in `lean/Part8`).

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

# 2. The elastic energy of a difference x of stress, S x^2 / 2, changes by the work of x on the
#    difference of the rates, and by the growth of the stiffness, which can only lower it.
X = sp.Function("x")(t)
energy = S * X**2 / 2
step(
    "(S x^2 / 2)' = x (S x') + S' x^2 / 2",
    is_zero(sp.diff(energy, t) - X * S * sp.diff(X, t) - sp.diff(S, t) * X**2 / 2),
)

# 3. Two runs of one bar under the same load: eps' - eps2' does no work on x if x balances no load,
#    so S x' = -d with d the difference of the creep rates, and the energy grows by at most -x d.
d = sp.symbols("d", real=True)
step(
    "(S x^2 / 2)' = -x d + S' x^2 / 2",
    is_zero(sp.diff(energy, t).subs(sp.diff(X, t), -d / S) - (-X * d + sp.diff(S, t) * X**2 / 2)),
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

print("all steps hold")
