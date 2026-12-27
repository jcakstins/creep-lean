"""Computer algebra for the dwell with a held mean stress (statements H1 to H4).

The division of labour in this project: a computer-algebra system (SymPy) carries out the
manipulations exactly, Lean checks the theorems that are built on them, and floating-point
numerics puts numbers on the results. This script is the first of the three for
`lean/Part1/Constraint.lean`, as dwell.py is for the dwell without a held mean stress. Each step
below ends in an assertion that an expression simplifies to zero for symbolic exponents; nothing
is evaluated in floating point.

Model. Norton creep with coefficient A and exponent n, constant follow-up Z, no primary
load: d(stress)/dt = -(E/Z) * A * stress^n. Ductility
C * rate^n1 * stress^(-m1) * exp(-c / stress), where c is the sensitivity of the multiaxial
ductility times the mean stress that is held while the equivalent stress relaxes.

Run from numerics/:   uv run python symbolic/constrained_dwell.py
"""

import sympy as sp

E, Z, A, C, T, c, s0 = sp.symbols("E Z A C T c sigma_0", positive=True)
n1, m1, a, t = sp.symbols("n_1 m_1 a t", positive=True)
s, x = sp.symbols("s x", positive=True)  # s: stress / start stress; x: its value at the end
# The creep exponent is above 1. Writing it as 1 + k with k positive tells SymPy so, which
# lets it combine powers of the relaxation curve.
k = sp.symbols("k", positive=True)
n = 1 + k
q = 1 + m1 - n * n1


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The relaxation curve solves the relaxation equation and starts at the start stress.
stress = (s0 ** (1 - n) + (n - 1) * (E * A / Z) * t) ** (1 / (1 - n))
step(
    "relaxation curve solves d(stress)/dt = -(E/Z) A stress^n",
    is_zero(sp.diff(stress, t) + (E / Z) * A * stress**n) and is_zero(stress.subs(t, 0) - s0),
)

# 2. Damage as an integral over stress. Along the dwell, dt = -(Z / (E A stress^n)) d(stress),
#    so the damage rate A stress^n / ductility, integrated over time, is (Z/E) / ductility
#    integrated over stress from the end stress to the start stress.
sigma = sp.symbols("sigma", positive=True)
ductility = C * (A * sigma**n) ** n1 * sigma**-m1 * sp.exp(-c / sigma)
per_stress = (Z / E) / ductility

# 3. The master curve. With sigma = s * sigma_0, c = a * sigma_0 and the creep coefficient
#    written through the relaxation ratio x, the integrand is the reference damage times the
#    prefactor of the master curve times s^(q - 1) * exp(a * (1/s - 1)).
#    The ratio is below 1. Writing x^(1 - n) = 1 + y with y positive tells SymPy so.
y = sp.symbols("y", positive=True)
ratio = (1 + y) ** (-1 / k)
coefficient_for_ratio = (Z / (E * T)) * s0 ** (1 - n) * (ratio ** (1 - n) - 1) / (n - 1)
end_stress = stress.subs({t: T, A: coefficient_for_ratio})
step("that creep coefficient relaxes the stress to x * sigma_0", is_zero(end_stress / s0 - ratio))
reference_rate = Z * s0 / (E * T)
reference_damage = (Z * s0 / E) / (C * reference_rate**n1 * s0**-m1 * sp.exp(-a))
prefactor = ((ratio ** (1 - n) - 1) / (n - 1)) ** -n1
integrand = per_stress.subs({sigma: s * s0, c: a * s0, A: coefficient_for_ratio}) * s0
curve_integrand = reference_damage * prefactor * s ** (q - 1) * sp.exp(a * (1 / s - 1))
step(
    "damage = reference damage * prefactor * integral of s^(q-1) exp(a (1/s - 1))",
    is_zero(sp.expand_log(sp.log(integrand / curve_integrand), force=True)),
)

# 4. Where the damage turns. At fixed dwell conditions the damage is K * A^(-n1) * J(x), with
#    J(x) the integral of s^(q-1) exp(a/s) from x to 1, K free of A, and x a function of A.
#    Its derivative with respect to A has the sign of
#        g(x) = x^q exp(a/x) (1 - x^(n-1)) - n1 (n - 1) J(x).
J = sp.Function("J")
x_of_A = (1 + (n - 1) * (E / Z) * s0 ** (n - 1) * A * T) ** (1 / (1 - n))
dx_dA = sp.diff(x_of_A, A)
step(
    "dx/dA = -x (1 - x^(n-1)) / ((n - 1) A)",
    is_zero(dx_dA + x_of_A * (1 - x_of_A ** (n - 1)) / ((n - 1) * A)),
)
dJ_dx = -(x ** (q - 1)) * sp.exp(a / x)
damage_slope = -n1 * J(x) / A + dJ_dx * (-x * (1 - x ** (n - 1)) / ((n - 1) * A))
g = x**q * sp.exp(a / x) * (1 - x ** (n - 1)) - n1 * (n - 1) * J(x)
step("d(A^(-n1) J)/dA = A^(-n1) g / ((n - 1) A)", is_zero(damage_slope - g / ((n - 1) * A)))

# 5. g vanishes at x = 1 and g' = x^(q-2) exp(a/x) h(x), with h free of integrals.
h = (1 - x ** (n - 1)) * ((1 + m1 - n1) * x - a) - (n - 1) * (1 - n1) * x**n
g_slope = sp.diff(g, x).subs(sp.Derivative(J(x), x), dJ_dx)
step("g' = x^(q-2) exp(a/x) h", is_zero(g_slope - x ** (q - 2) * sp.exp(a / x) * h))

# 6. The sufficient condition. h is a sum of three terms, none of them positive on (0, 1)
#    once a >= 1 + m1 - n1 and n1 < 1. Then g falls from x = 0 to g(1) = 0, so g > 0: a
#    faster creep law always adds damage (statement H2).
w = 1 + m1 - n1
three_terms = (
    -w * (1 - x) * (1 - x ** (n - 1)) - (a - w) * (1 - x ** (n - 1)) - (n - 1) * (1 - n1) * x**n
)
step(
    "h = -(1+m1-n1)(1-x)(1-x^(n-1)) - (a-(1+m1-n1))(1-x^(n-1)) - (n-1)(1-n1)x^n",
    is_zero(h - three_terms),
)

# 7. Without constraint h has one sign change, which is the single worst case of the paper:
#    h / x = (1 + m1 - n1)(1 - x^(n-1)) - (n - 1)(1 - n1) x^(n-1) falls with x.
h_over_x = sp.expand(h.subs(a, 0) / x)
step(
    "a = 0: h/x = (1+m1-n1) - (n (1-n1) + m1) x^(n-1), which falls with x",
    is_zero(h_over_x - (w - (n * (1 - n1) + m1) * x ** (n - 1))),
)

# 8. Closed forms of the stress integral where there is one: q = -1 and q = 0.
antiderivative = -sp.exp(a / s) / a
step(
    "q = -1: integral of s^(-2) exp(a/s) from x to 1 is (exp(a/x) - exp(a)) / a",
    is_zero(sp.diff(antiderivative, s) - s**-2 * sp.exp(a / s)),
)
step(
    "q = 0: integral of s^(-1) exp(a/s) from x to 1 is Ei(a/x) - Ei(a)",
    is_zero(sp.diff(-sp.Ei(a / s), s) - sp.exp(a / s) / s),
)
print("\nall symbolic steps hold")
