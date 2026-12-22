"""Symbolic derivations of the fracture results. Each block derives a formula that Lean proves or
the paper quotes, and stops with an error if the two disagree.

    uv run python symbolic/fracture.py
"""

import sympy as sp

a, t, T, M, sigma, delta, u, x, q = sp.symbols("a t T M sigma delta u x q", positive=True)
a0, a1, a2, Y, sy = sp.symbols("a_0 a_1 a_2 Y sigma_y", positive=True)


def check(name: str, difference: sp.Expr) -> None:
    if sp.simplify(difference) != 0:
        raise AssertionError(f"{name}: {sp.simplify(difference)}")
    print(f"ok  {name}")


# F1 on a crack in an infinite body, whose weight function is known in closed form. The share of
# K that comes from the stress on 0 < x < u·a is arcsin(u)·2/π. It starts below u, because the
# weight at the middle of the crack is 2/π of the mean, and it is convex with the value 1 at u = 1.
weight = 2 / (sp.pi * sp.sqrt(1 - x**2))
share = sp.integrate(weight, (x, 0, u))
check("F1 centre crack", share - 2 * sp.asin(u) / sp.pi)
check("F1 ends at one", share.subs(u, 1) - 1)
check("F1 convex", sp.diff(share, u, 2) - 2 * u / (sp.pi * (1 - u**2) ** sp.Rational(3, 2)))

# F2: a crack of depth a with 1 + δ/a times the intensity is a crack of depth (a + δ)²/a
check(
    "F2 extra depth", (Y * sigma) ** 2 * sp.pi * (a * (1 + delta / a) ** 2 - (a + delta) ** 2 / a)
)
check("F2 sharp layer", sp.integrate((M - 1) * sigma, (x, 0, t)) / sigma - (M - 1) * t)

# F3: limit load of the ligament a < x < T of a wall with a layer x < t
ligament = sp.integrate(M * sigma, (x, a, t)) + sp.integrate(sigma, (x, t, T))
check("F3 limit load", ligament / (sigma * (T - a)) - (1 + (M - 1) * (t - a) / (T - a)))

# F6: beyond the edge. With y² the depth over the layer, K over its value at the edge times M is
# y + (M - 1)/y, which is at most M between y = 1 and y = M - 1.
y = sp.symbols("y", positive=True)
check("F6 after the edge", M - y * (1 + (M - 1) / y**2) - (y - 1) * (M - 1 - y) / y)

# F7: the share of life for g = c·a^q, and its ends for q = 0 and q = 1
life = (a2 ** (1 - q) - a1 ** (1 - q)) / (a2 ** (1 - q) - a0 ** (1 - q))
check("F7 growth load of one step of depth", sp.diff(x ** (1 - q) / (1 - q), x) - x ** (-q))
check("F7 row of cracks", life.subs(q, 0) - (a2 - a1) / (a2 - a0))
check("F7 growth in proportion to depth", sp.limit(life, q, 1) - sp.log(a2 / a1) / sp.log(a2 / a0))

# F8: K at the stress that the ligament can just carry, against depth over wall
square = u * (1 - u) ** 2
check(
    "F8 distance to the greatest value",
    sp.Rational(4, 27) - square - (u - sp.Rational(1, 3)) ** 2 * (sp.Rational(4, 3) - u),
)
check("F8 greatest value", sp.sqrt(sp.Rational(4, 27)) - 2 / (3 * sp.sqrt(3)))

# F9: the wall for which that greatest K is f(1) times the toughness, and the wall in terms of J
Km, f1, J, E, nu, wall = sp.symbols("K_mat f_1 J E nu T_w", positive=True)
greatest = 2 / (3 * sp.sqrt(3)) * Y * sigma * sp.sqrt(sp.pi * wall)
limit = sp.solve(sp.Eq(greatest, f1 * Km), wall)[0]
check("F9 limit wall", limit - 27 / (4 * sp.pi) * (f1 * Km / (Y * sigma)) ** 2)
check(
    "F9 limit wall from J",
    limit.subs(Km, sp.sqrt(E * J / (1 - nu**2)))
    - 27 * f1**2 * E * J / (4 * sp.pi * (1 - nu**2) * (Y * sigma) ** 2),
)

# F10: with a factor that depends on the depth over the wall, m is the greatest Y(x)(1 - x)sqrt(x)
m = sp.symbols("m", positive=True)
general = sp.solve(sp.Eq(m * sigma * sp.sqrt(sp.pi * wall), f1 * Km), wall)[0]
check("F10 limit wall", general - (f1 * Km / (m * sigma)) ** 2 / sp.pi)
check("F10 constant factor", general.subs(m, 2 * Y / (3 * sp.sqrt(3))) - limit)

# F11: where the tabulated factor of a tube, a straight line from 0.2 to 0.5 of the wall, is worst
z = sp.symbols("z", positive=True)
factor = sp.Rational(1062, 1000) + sp.Rational(297, 300) * (z - sp.Rational(1, 5))
worst = [v for v in sp.solve(sp.diff(factor * (1 - z) * sp.sqrt(z), z), z) if v.is_positive]
value = float((factor * (1 - z) * sp.sqrt(z)).subs(z, worst[0]))
if len(worst) != 1 or not 0.4832 < value < 0.4834 or abs(float(worst[0]) - 0.4577) > 1e-4:
    raise AssertionError(f"F11 greatest value: {worst}, {value}")
print("ok  F11 greatest value for a tube")

# F13: a tube with a crack round it, as a beam on an elastic foundation loaded by a moment
beta, xi = sp.symbols("beta xi", positive=True)
C1, C2 = sp.symbols("C_1 C_2", real=True)
dies = sp.exp(-beta * xi) * (C1 * sp.cos(beta * xi) + C2 * sp.sin(beta * xi))
check("F13 beam equation", sp.diff(dies, xi, 4) + 4 * beta**4 * dies)
no_shear = dies.subs(C2, sp.solve(sp.diff(dies, xi, 3).subs(xi, 0), C2)[0])
turn, bend = (sp.diff(no_shear, xi, k).subs(xi, 0) for k in (1, 2))
check("F13 length 1/beta", -turn / bend - 1 / beta)

# F14: a tube with a crack along it, as a ring with a moment and a hoop force at the crack
theta, moment, hoop = sp.symbols("theta M N", real=True)
along = moment + hoop * (1 - sp.cos(theta))
free = sp.solve(sp.integrate(sp.expand(along * (1 - sp.cos(theta))), (theta, 0, sp.pi)), hoop)[0]
half_ring = sp.integrate(along.subs(hoop, free), (theta, 0, sp.pi))
check("F14 length pi R/3", half_ring - sp.pi / 3 * moment)

print("all steps hold")
