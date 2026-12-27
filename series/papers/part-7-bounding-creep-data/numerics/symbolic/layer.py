"""Computer algebra for a wall with a layer (statement O in `lean/Part7/Layer.lean`).

Model. The depth z runs from the face of the layer, 0, to the far face, 1. The layer takes the share
phi. Stresses are over the mean stress and creep rates over that of the metal at that stress. The
metal carries the stress r^(1/n) at the creep rate r, the layer m r^(1/n) with m = s^(1/n).

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/layer.py
"""

import sympy as sp

phi, s, n, r = sp.symbols("phi s n r", positive=True)
z = sp.symbols("z", nonnegative=True)
m = s ** (1 / n)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The straight wall (O1): one creep rate r, and the stresses balance the mean stress 1.
metal = 1 / (1 + phi * (m - 1))
step(
    "straight: the stresses balance", is_zero(sp.together((1 - phi) * metal + phi * m * metal - 1))
)
step("straight: the layer has the rate of the metal", is_zero((m * metal) ** n / s - metal**n))
change = sp.diff(metal**n, phi).subs(phi, 0)
step("straight: the rate starts to fall by n (m - 1) phi", is_zero(change + n * (m - 1)))
R = sp.symbols("R", positive=True)  # how many times slower the whole bar creeps than the metal
found = (1 + (R ** (1 / n) - 1) / phi) ** n
whole = (1 + phi * (found ** (1 / n) - 1)) ** n
step(
    "straight: solved for the layer, from a test of a bar",
    is_zero(sp.powdenest(whole, force=True) - R),
)

# 2. The wall that can bend (O2): the mean stress 1 acts at the depth 1/2, so about the end of the
#    layer it has the moment 1/2 - phi. Metal under an even stress has the moment (1 - phi)^2 / 2.
moment = sp.integrate(z - phi, (z, phi, 1))
step("bends: the arm of the metal is (1 - phi)^2 / 2", is_zero(moment - (1 - phi) ** 2 / 2))
top = (sp.Rational(1, 2) - phi) / moment
step(
    "bends: that stress is 1 - (phi / (1 - phi))^2",
    is_zero(sp.together(top - 1 + (phi / (1 - phi)) ** 2)),
)

# 3. The wall that can bend, first order (O3). The rate is alpha + kappa z, with alpha = 1 + a phi
#    and kappa = b phi. The force and the moment keep their values, so their slopes in phi vanish.
a, b, M = sp.symbols("a b M", real=True)
slope = sp.diff(r ** (1 / n), r).subs(r, 1)  # of the stress of the metal at the rate 1


def slope_of_balance(arm: sp.Expr) -> sp.Expr:
    in_metal = sp.integrate(arm * slope * (a + b * z), (z, 0, 1))
    return in_metal + arm.subs(z, 0) * (M - 1)  # the layer adds M - 1 at the depth 0


rates = sp.solve([slope_of_balance(sp.Integer(1)), slope_of_balance(z)], [a, b], dict=True)[0]
at = {depth: (a + b * depth).subs(rates) for depth in (0, 1, sp.Rational(11, 12))}
step("bends: the far face creeps faster by 2 n (m - 1) phi", is_zero(at[1] - 2 * n * (M - 1)))
step("bends: the layer creeps more slowly by 4 n (m - 1) phi", is_zero(at[0] + 4 * n * (M - 1)))
step(
    "bends: the mean over the last sixth grows by 3/2 n (m - 1) phi",
    is_zero(at[sp.Rational(11, 12)] - sp.Rational(3, 2) * n * (M - 1)),
)

# 4. The same by the exact solution for n = 1, where the balance is linear for any share. With m the
#    ratio of the moduli this is also the elastic wall.
alpha, kappa = sp.symbols("alpha kappa", real=True)


def balance(arm: sp.Expr) -> sp.Expr:
    rate = alpha + kappa * z
    return sp.integrate(arm * rate, (z, 0, 1)) + (M - 1) * sp.integrate(arm * rate, (z, 0, phi))


exact = sp.solve([balance(sp.Integer(1)) - 1, balance(z) - sp.Rational(1, 2)], [alpha, kappa])
far = sp.diff(exact[alpha] + exact[kappa], phi).subs(phi, 0)
step("bends: the exact solution for n = 1 starts alike", is_zero(far - 2 * (M - 1)))

# 5. For a large exponent n (m - 1) tends to log s, so the rule hardly depends on n.
step("n (s^(1/n) - 1) tends to log s", sp.limit(n * (m - 1), n, sp.oo) - sp.log(s) == 0)

# 6. A plate that can stretch but not bend, with a temperature that goes on a straight line from
#    one face to the other. Its in-plane strain is the same everywhere, and its mean stress is zero.
E, nu, expansion, difference = sp.symbols("E nu alpha dT", positive=True)
strain, across = sp.symbols("epsilon sigma", real=True)
warm = expansion * difference * (z - sp.Rational(1, 2))
in_plane = sp.solve(across / E * (1 - nu) + warm - strain, across)[0]  # the same both ways
held = in_plane.subs(strain, sp.solve(sp.integrate(in_plane, (z, 0, 1)), strain)[0])
step(
    "a heated plate: the cold face has the stress E alpha dT / (2 (1 - nu))",
    is_zero(held.subs(z, 0) - E * expansion * difference / (2 * (1 - nu))),
)

print("all steps hold")
