"""Computer algebra for a pressurised cylinder whose creep strength varies through the wall
(statements C1 to C8 in `lean/Part4/`).

Model. A long cylinder with closed ends, inner radius a and outer radius b, under internal
and external pressure. Radial, hoop and axial stresses s_r, s_t, s_z. Equilibrium:
r s_r' = s_t - s_r. Creep is incompressible, follows the von Mises stress s_e by the
Levy-Mises flow rule, and obeys Norton's law A(r) s_e^n with one exponent; the creep strength
is k(r) = A(r)^(-1/n). In the steady state the axial strain rate is zero.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/cylinder.py
"""

import sympy as sp

r, a, b, n, c, k0, m = sp.symbols("r a b n c k_0 m", positive=True)
sr, st, x, p, q, dp = sp.symbols("sigma_r sigma_t x p q Delta_p", real=True)
root3 = sp.sqrt(3)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. With no axial creep the axial deviator is zero, so the axial stress is the mean of the
#    other two, and the von Mises stress is sqrt(3)/2 times the difference of those.
sz = (sr + st) / 2
mises_squared = ((sr - st) ** 2 + (st - sz) ** 2 + (sz - sr) ** 2) / 2
step("von Mises stress^2 = (3/4) (s_t - s_r)^2", is_zero(mises_squared - 3 * (st - sr) ** 2 / 4))

# 2. C3: triaxiality and the largest principal stress, over the von Mises stress.
se = sp.symbols("sigma_e", positive=True)
hoop = sr + 2 * se / root3
mean = (sr + hoop + (sr + hoop) / 2) / 3
step("mean stress / s_e = 1/sqrt(3) + s_r / s_e", is_zero(mean / se - (1 / root3 + sr / se)))
step("hoop stress / s_e = 2/sqrt(3) + s_r / s_e", is_zero(hoop / se - (2 / root3 + sr / se)))

# 3. C1: closed ends. d(r^2 s_r)/dr = 2 r s_z, so the axial force over pi is
#    b^2 s_r(b) - a^2 s_r(a), which is the force of the pressures on the end caps.
radial = sp.Function("s")(r)
hoop_of = radial + r * sp.diff(radial, r)  # equilibrium
step(
    "d(r^2 s_r)/dr = 2 r s_z",
    is_zero(sp.diff(r**2 * radial, r) - 2 * r * (radial + hoop_of) / 2),
)

# 4. C2: kinematics. With radial displacement u, hoop strain u/r and radial strain u',
#    d(r u)/dr = r (radial strain + hoop strain). For incompressible creep with no axial
#    strain rate the right side is zero, so r u, and with it r^2 times the hoop strain rate,
#    is the same at every radius.
u = sp.Function("u")(r)
step("d(r u)/dr = r (u' + u / r)", is_zero(sp.diff(r * u, r) - r * (sp.diff(u, r) + u / r)))

# 5. C5: the steady state. Take s_e = c k(r) r^(-2/n). Norton's law then gives an equivalent
#    creep rate c^n / r^2, and the flow rule a hoop rate sqrt(3)/2 times that, which is the
#    1/r^2 that step 4 requires.
strength = sp.Function("k", positive=True)(r)
equivalent = c * strength * r ** (-2 / n)
rate = sp.powdenest(strength ** (-n) * equivalent**n, force=True)
step("Norton rate at s_e = c k r^(-2/n) is c^n / r^2", is_zero(rate - c**n / r**2))
hoop_deviator = equivalent / root3  # (s_t - s_r) / 2
step(
    "hoop creep rate = (sqrt(3)/2) c^n / r^2",
    is_zero(sp.Rational(3, 2) * rate / equivalent * hoop_deviator - root3 * c**n / (2 * r**2)),
)

# 6. C6: a uniform ring. The integral of r^(-1-2/n) from a to b is
#    (n/2) (a^(-2/n) - b^(-2/n)), the share of the ring.
step(
    "d/dr of -(n/2) r^(-2/n) is r^(-1-2/n)",
    is_zero(sp.diff(-n / 2 * r ** (-2 / n), r) - r ** (-1 - 2 / n)),
)

# 7. Against the earlier closed form for a power-law grading A = A_0 (r/a)^m, for which
#    k = k_0 (r/a)^(-m/n). With K = (m + 2)/n the general result
#    s_e = (sqrt(3)/2) Delta_p k r^(-2/n) / integral(k s^(-1-2/n)) must reduce to
#    (sqrt(3)/2) Delta_p K (a/r)^K / (1 - (a/b)^K).
K = (m + 2) / n
graded = k0 * (r / a) ** (-m / n)
antiderivative = -k0 * a ** (m / n) * r ** (-K) / K
step(
    "antiderivative of k r^(-1-2/n) for the power-law grading",
    is_zero(sp.diff(antiderivative, r) - graded * r ** (-1 - 2 / n)),
)
weight = antiderivative.subs(r, b) - antiderivative.subs(r, a)
general = root3 / 2 * dp * graded * r ** (-2 / n) / weight
earlier = root3 / 2 * dp * K * (a / r) ** K / (1 - (a / b) ** K)
step("general steady state reduces to the power-law closed form", is_zero(general - earlier))

# 8. C4: Spindler's multiaxial ductility factor exp(p (1 - s_1/s_e) + q (1/2 - 3 s_m/(2 s_e)))
#    with x = s_r / s_e from step 2.
exponent = p * (1 - (2 / root3 + x)) + q * (sp.Rational(1, 2) - sp.Rational(3, 2) * (1 / root3 + x))
free_surface = -(2 / root3 - 1) * p - (root3 - 1) / 2 * q
step(
    "Spindler exponent = free-surface value - (p + 3 q / 2) s_r / s_e",
    is_zero(exponent - (free_surface - (p + sp.Rational(3, 2) * q) * x)),
)

# 9. A uniform ring that ends at a free outer surface: s_r / s_e depends on r / b and n only,
#    not on the strength of the ring or on anything inside it.
k1 = sp.symbols("k_1", positive=True)
radial_ring = -2 / root3 * c * k1 * (n / 2) * (r ** (-2 / n) - b ** (-2 / n))
step(
    "s_r / s_e in a uniform outer ring = -(n/sqrt(3)) (1 - (r/b)^(2/n))",
    is_zero(
        radial_ring / (c * k1 * r ** (-2 / n)) + n / root3 * (1 - (r / b) ** (2 / n)),
    ),
)

# 10. Time to a given damage at the free surface, over that of the cylinder without a layer,
#     for a ductility of the surface f times lower. The Spindler factor is the same in both
#     (step 8 at x = 0), and the creep rate at a given radius goes as (Delta_p / W)^n, where
#     W is the sum of share times strength over the wall.
W, W0, f = sp.symbols("W W_0 f", positive=True)
surface_rate = (root3 / 2 * dp / W) ** n / b**2
surface_rate_plain = (root3 / 2 * dp / W0) ** n / b**2
step(
    "time ratio at the surface = (W / W_0)^n / f",
    is_zero((1 / (f * surface_rate)) / (1 / surface_rate_plain) - (W / W0) ** n / f),
)

# 11. C5a: the flow rule at one point. With no axial creep s_z = (s_r + s_t)/2, and the hoop rate
#     (3/2) (s_e/k)^n (s_t - s_m)/s_e is sqrt(3)/2 times the equivalent rate (s_e/k)^n.
deviator = hoop - (sr + hoop + (sr + hoop) / 2) / 3
norton_rate = sp.symbols("R", positive=True)
step(
    "hoop rate = (sqrt(3)/2) (s_e/k)^n",
    is_zero(sp.Rational(3, 2) * norton_rate * deviator / se - root3 / 2 * norton_rate),
)
step(
    "sqrt(2/3 (e_r^2 + e_t^2)) with e_r = -e_t is 2 e_t / sqrt(3)",
    is_zero(sp.Rational(2, 3) * (2 * x**2) - (2 * x / root3) ** 2),
)

# 12. C5b: the stresses of the steady state meet equilibrium and both pressures. I(r) is the
#     integral of k s^(-1-2/n) from a to r, so I(a) = 0 and I(b) = W.
partial = sp.Function("I")(r)
radial = -dp + dp / W * partial
von_mises = root3 / 2 * dp * strength * r ** (-2 / n) / W
slope = sp.diff(radial, r).subs(sp.diff(partial, r), strength * r ** (-1 - 2 / n))
step("r s_r' = 2 s_e / sqrt(3)", is_zero(r * slope - 2 * von_mises / root3))
step(
    "s_r(a) = -P and s_r(b) = 0",
    is_zero(radial.subs(partial, 0) + dp) and is_zero(radial.subs(partial, W)),
)

# 13. C2b: the strain of the surface when a depth is damaged. In the steady state the equivalent
#     creep strain at the radius r grows at 2/sqrt(3) (b/r)^2 times the hoop rate h of the surface
#     (steps 4 and 11). Its damage is one when that strain is the multiaxial ductility D.
h, t, depth, ductility = sp.symbols("h t x_d D", positive=True)
grown = 2 / root3 * (b / (b - depth)) ** 2 * h * t
(damaged,) = sp.solve(sp.Eq(grown / ductility, 1), t)
step(
    "the surface has the hoop strain (sqrt(3)/2) ((b-x)/b)^2 D when the depth x has the damage 1",
    is_zero(h * damaged - root3 / 2 * ((b - depth) / b) ** 2 * ductility),
)

# 14. The ratio of step 9 in a thin layer: its first term in the depth over the outer radius.
thin = sp.symbols("y", positive=True)
at_depth = -n / root3 * (1 - (1 - thin) ** (2 / n))
step(
    "s_r / s_e at the depth x of a uniform ring is -2 x / (sqrt(3) b) to first order in x / b",
    is_zero(at_depth.subs(thin, 0)) and is_zero(sp.diff(at_depth, thin).subs(thin, 0) + 2 / root3),
)

print("all steps hold")
