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

# W7: Norton creep. With stress as the variable, dt = -(Z/E) dσ/(Bσⁿ).
norton = sp.integrate(
    (sigma ** (n + 1) * B) ** q * Z / (E * B * sigma**n), (sigma, x * s0, s0), conds="none"
)
power = q + 1 - n * (1 - q)
coefficient = Z / (E * T) * (x ** (1 - n) - 1) * s0 ** (1 - n) / (n - 1)  # B, from the dwell time
curve = ((x ** (1 - n) - 1) / (n - 1)) ** (q - 1) * (1 - x**power) / power
scaled = norton.subs(B, coefficient) / ((Z * s0**2 / E) ** q * T ** (1 - q)) / curve
values = {n: 9.82, q: 0.85, x: 0.6, s0: 250, E: 1.6e5, Z: 2, T: 1000}
if abs(float(scaled.subs(values)) - 1) > 1e-9:
    raise AssertionError(f"W7 master curve: {float(scaled.subs(values))}")
print("ok  W7 master curve (checked at one set of numbers)")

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

# Primary creep, strain ~ t^m: the growth load is T^(mq + 1 - q) times this, and the bound of W1 is
# T^(mq + 1 - q), so this is their ratio
primary = m**q / (m * q + 1 - q)
rate = sp.diff(primary * T ** (m * q + 1 - q), T) / (m * T ** (m - 1)) ** q
check("W1 for primary creep", sp.powsimp(sp.expand_power_base(rate), force=True) - 1)

# L1: single shallow crack, written with u = 1 - q
u = sp.symbols("u", positive=True)
grown = (a0**u + u * c * load) ** (1 / u)
check("L1 rate", sp.powdenest(sp.diff(grown, load) / (c * grown ** (1 - u)), force=True) - 1)

# Driving length of deep equal cracks: the crack releases the energy of the strip between them
rate_of_energy = sp.integrate((r / B) ** (1 / n), (r, 0, r))
stress = (r / B) ** (1 / n)
check("crowded driving length", rate_of_energy * s / (stress * r) - n / (n + 1) * s)

# L5: creep strain over ductility when the crack reaches depth b, constant driving length R
R, b = sp.symbols("R b", positive=True)
hours = (b - a0) * eps / (D * R**q * (sigma * r) ** q)
check("L5 ductility drops out", sp.diff(r * hours / eps, eps))

print("all steps hold")
