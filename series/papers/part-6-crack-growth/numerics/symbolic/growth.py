"""Symbolic derivations of Part VI. Each block derives a formula that Lean proves or the solver
uses, and stops with an error if the two disagree.

    uv run python symbolic/growth.py
"""

import sympy as sp

sigma, s0, sT, E, Z, T, t, B = sp.symbols("sigma sigma_0 sigma_T E Z T t B", positive=True)
n, q, m, x, a, a0, c, load, r = sp.symbols("n q m x a a_0 c Lambda r", positive=True)
D, eps, s = sp.symbols("D epsilon_f s", positive=True)


def check(name: str, difference: sp.Expr) -> None:
    if sp.simplify(difference) != 0:
        raise AssertionError(f"{name}: {sp.simplify(difference)}")
    print(f"ok  {name}")


# W2: creep work of a relaxation dwell. The creep strain is (Z/E) times the stress drop.
work = sp.integrate(sigma * Z / E, (sigma, sT, s0))
check("W2 creep work of a dwell", work - Z * (s0**2 - sT**2) / (2 * E))

# W4: growth load of the short-time transient c/t, with q = 1 - 1/k to keep the integral elementary
k = sp.symbols("k", positive=True)
transient = sp.integrate((c / t) ** (1 - 1 / k), (t, 0, T), conds="none")
check("W4 transient", transient - c ** (1 - 1 / k) * T ** (1 / k) * k)

# W8: Norton creep. With stress as the variable, dt = -(Z/E) dσ/(Bσⁿ). `loss` is the last factor of
# the dwell time, (x^(1-n) - 1)/(n - 1).
loss = sp.symbols("G", positive=True)
power = q + 1 - n * (1 - q)
norton = B ** (q - 1) * Z / E * s0**power * (1 - x**power) / power
piece = ((sigma ** (n + 1) * B) ** q * Z / (E * B * sigma**n)).subs(sigma, x * s0) * s0
slope = sp.powsimp(sp.expand_power_base(sp.diff(norton, x) / piece, force=True), force=True)
check("W8 growth load over the stress", slope + 1)
coefficient = Z / (E * T) * loss * s0 ** (1 - n)  # B, from the dwell time
curve = loss ** (q - 1) * (1 - x**power) / power
ratio = norton.subs(B, coefficient) / ((Z * s0**2 / E) ** q * T ** (1 - q) * curve)
check("W8 master curve", sp.expand_log(sp.log(ratio), force=True))

# W7: the curve has one maximum. With u = x^(1-n) - 1 and r = q(n+1)/(n-1) the last factor of the
# curve is an integral over v from 0 to u, up to n - 1. The slope is zero where h(u) = 1 - q, and
# 1/h(u) is the integral over y from 0 to 1 of ((1+u)/(1+uy))^r. It rises with u, and h falls below
# 1 - q because r > q.
uu, v, y, gap = sp.symbols("u v y delta", positive=True)
r7 = q * (n + 1) / (n - 1)
over_v = ((1 + uu) ** (1 - r7) - 1) / (1 - r7)
check("W7 integral over v", sp.diff(over_v, uu) - (1 + uu) ** (-r7))
last = (1 - ((1 + uu) ** (-1 / (n - 1))) ** power) / power
check(
    "W7 last factor as that integral", sp.powsimp(sp.powdenest((n - 1) * last - over_v, force=True))
)
check(
    "W7 the fraction rises with u",
    sp.diff((1 + uu) / (1 + uu * y), uu) - (1 - y) / (1 + uu * y) ** 2,
)
check("W7 r above q", (r7 - q).subs(n, 1 + gap) - 2 * q / gap)

# W5: the transient with a driving length R0 of its own, and the follow-up term with R
R, R0 = sp.symbols("R R_0", positive=True)
second = R0**q * (s0**2 / ((n + 1) * E)) ** q * T ** (1 - q) / (1 - q)
first = R**q * (Z * s0**2 / (2 * E)) ** q * T ** (1 - q)
scale = (s0**2 / E) ** q * T ** (1 - q)
for name, part, bracket in (
    ("W5 follow-up term", first, (R * Z / 2) ** q),
    ("W5 transient term", second, R0**q / ((1 - q) * (n + 1) ** q)),
):
    check(name, sp.expand_log(sp.log(part / (scale * bracket)), force=True))

# G8: an error by the factor c in the driving length changes the growth rate by c^q
error = (D * (c * R) ** q / eps) / (D * R**q / eps)
check("G8 error in the driving length", sp.expand_power_base(error, force=True) - c**q)

# G9: the growth load of a step in depth is linear in the ductility. G10: with a ductility above the
# bound eps by the amount delta, the resistance of the bound is passed at p^q eps/(eps + delta)
p = sp.symbols("p", positive=True)
step = 1 / (D * R**q / eps)
check("G9 linear in the ductility", step - eps * R ** (-q) / D)
speed = D * p**q * R**q / (eps + gap)
check("G10 resistance passed", step * speed - p**q * (1 - gap / (eps + gap)))

# Primary creep, strain ~ t^m: the growth load is T^(mq + 1 - q) times this, and the bound of W1 is
# T^(mq + 1 - q), so this is their ratio
primary = m**q / (m * q + 1 - q)
rate = sp.diff(primary * T ** (m * q + 1 - q), T) / (m * T ** (m - 1)) ** q
check("W1 for primary creep", sp.powsimp(sp.expand_power_base(rate), force=True) - 1)

# L1: single shallow crack, written with u = 1 - q
u = sp.symbols("u", positive=True)
grown = (a0**u + u * c * load) ** (1 / u)
check("L1 rate", sp.powdenest(sp.diff(grown, load) / (c * grown ** (1 - u)), force=True) - 1)

# L6: driving length of deep equal cracks: the crack releases the energy of the strip between them
rate_of_energy = sp.integrate((r / B) ** (1 / n), (r, 0, r))
stress = (r / B) ** (1 / n)
check("L6 crowded driving length", rate_of_energy * s / (stress * r) - n / (n + 1) * s)

# L5: creep strain over ductility when the crack reaches depth b, constant driving length R
b = sp.symbols("b", positive=True)
hours = (b - a0) * eps / (D * R**q * (sigma * r) ** q)
check("L5 ductility drops out", sp.diff(r * hours / eps, eps))

print("all steps hold")
