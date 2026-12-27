"""Computer algebra for the dwell without a held mean stress: the damage in closed form, its
dependence on the creep coefficient, and the one maximum (statements D4a, E1 to E4, F0 to F5,
G3 and G10).

Everything starts from the equations of the model: the relaxation equation
d(stress)/dt = -(E/Z) A stress^n, the ductility C rate^n1 stress^(-m1), and damage as the
integral of creep rate over ductility. Lean proves the statements (`lean/Part1/Damage.lean`,
`CreepScatter.lean`, `PrimaryLoad.lean`, `StrainHardening.lean`); nothing here uses them. Each step
ends in an assertion for symbolic parameters.

Run from numerics/:   uv run python symbolic/dwell.py
"""

import sympy as sp

E, Z, A, C, T, s0 = sp.symbols("E Z A C T sigma_0", positive=True)
s, t, u, v = sp.symbols("s t u v", positive=True)
n1, m1 = sp.symbols("n_1 m_1", real=True)
j = sp.symbols("j", positive=True)
n = 1 + j  # the creep exponent is above 1
p = n * (1 - n1) + m1
q = 1 + m1 - n * n1


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def same(left: sp.Expr, right: sp.Expr) -> bool:
    """Equality of two positive products of powers, compared through their logarithms."""
    return is_zero(sp.expand(sp.expand_log(sp.log(left) - sp.log(right), force=True)))


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The damage rate, and damage per unit of stress lost: dt = -(Z/E) d(stress) / rate.
rate = A * s**n
ductility = C * rate**n1 * s**-m1
step("damage rate = (A^(1 - n1) / C) s^p", same(rate / ductility, A ** (1 - n1) / C * s**p))
per_stress = Z / E / ductility
step(
    "damage per unit stress = Z / (E C A^n1) s^(q - 1)",
    same(per_stress, Z / (E * C * A**n1) * s ** (q - 1)),
)
Q = sp.symbols("Q", real=True, nonzero=True)
step(
    "its integral from the end stress to the start stress is Z / (E C A^n1) (s0^q - sT^q) / q",
    is_zero(sp.diff(s**Q / Q, s) - s ** (Q - 1)) and sp.diff(sp.log(s), s) == s ** (0 - 1),
)

# 2. The clock u = A t: the stress depends on A and t through u alone, and so does the damage up
#    to the factor A^(-n1) / C.
S = (s0 ** (1 - n) + (n - 1) * (E / Z) * u) ** (-1 / (n - 1))
step("the stress on the clock solves dS/du = -(E/Z) S^n", is_zero(sp.diff(S, u) + E / Z * S**n))
step(
    "damage per unit of the clock = S^p / (C A^n1)",
    same(A ** (1 - n1) / C * s**p / A, s**p / (C * A**n1)),
)

# 3. The derivative with respect to A. F(U) is the integral of S^p from 0 to U, whatever S is.
F = sp.Function("F")
rate_power = sp.Function("R")  # R(u) = S(u)^p
damage = A**-n1 / C * F(A * T)
slope = sp.diff(damage, A).doit()
slope = slope.replace(sp.Subs, lambda expr, old, new: rate_power(new[0]))
end_rate = A ** (1 - n1) / C * rate_power(A * T)  # the damage rate at the end of the dwell
step(
    "A d(damage)/dA = T (damage rate at the end) - n1 damage",
    is_zero(sp.expand(A * slope - (T * end_rate - n1 * damage))),
)

# 4. The one maximum. With y = 1 + k A T the damage is K A^(-n1) J(y), J the integral of
#    v^(-b) from 1 to y, and its derivative has the sign of g.
y, b = sp.symbols("y b", positive=True)
k = (n - 1) * (E / Z) * s0 ** (n - 1)
on_y = s0 * v ** (-1 / (n - 1))
step("stress in v = 1 + k u: s0 v^(-1/(n - 1))", same(S.subs(u, (v - 1) / k), on_y))
step(
    "damage per unit of v = K A^(-n1) v^(-p/(n - 1)) with K = s0^p / (k C)",
    same(on_y**p / (C * A**n1) / k, s0**p / (k * C) * A**-n1 * v ** (-p / (n - 1))),
)
J = sp.Function("J")
g = (y - 1) * y**-b - n1 * J(y)
on_A = A**-n1 * J(1 + k * T * A)
slope = sp.diff(on_A, A).doit().replace(sp.Subs, lambda expr, old, new: new[0] ** -b)
step(
    "d(A^(-n1) J(y))/dA = A^(-n1 - 1) ((y - 1) y^(-b) - n1 J(y))",
    is_zero(sp.expand(slope - A ** (-n1 - 1) * g.subs(y, 1 + k * T * A).doit())),
)
g_slope = sp.diff(g, y).subs(sp.Derivative(J(y), y), y**-b)
c = b - 1 + n1
step(
    "g' = y^(-b - 1) ((1 - n1) - c (y - 1)) with c = b - 1 + n1",
    is_zero(sp.expand((g_slope - y ** (-b - 1) * ((1 - n1) - c * (y - 1))) * y ** (b + 1))),
)
step(
    "c = (1 + m1 - n1) / (n - 1) for b = p / (n - 1)",
    is_zero(c.subs(b, p / (n - 1)) - (1 + m1 - n1) / (n - 1)),
)
closed = (y ** (1 - b) - 1) / (1 - b)  # J(y) for b other than 1
step(
    "g = 1 - y^(-b) - c J(y)",
    is_zero(sp.expand((y - 1) * y**-b - n1 * closed - (1 - y**-b - c * closed))),
)
x = sp.symbols("x", positive=True)
step(
    "with y = x^(1 - n): (y - 1) y^(-b) = x^q (1 - x^(n - 1))",
    is_zero(
        sp.expand(((y - 1) * y ** (-p / (n - 1))).subs(y, x ** (1 - n)))
        - sp.expand(x**q * (1 - x ** (n - 1)))
    ),
)

# 5. Primary load: the creep strain is forward creep plus follow-up strain, so a follow-up factor
#    defined on the whole creep strain is larger (D4a).
forward, drop, Zs = sp.symbols("f_ss Delta Z_s", positive=True)
step(
    "whole creep strain / (stress drop / E) = Zs + E f_ss t / (stress drop)",
    is_zero((forward * t + Zs * drop / E) / (drop / E) - (Zs + E * forward * t / drop)),
)

# 6. A separable hardening law a(stress) / c(strain) (G3): the reciprocal of the creep rate.
stress_law, strain_law = sp.Function("a"), sp.Function("c")
e = sp.symbols("e", positive=True)
reciprocal = strain_law(e) / stress_law(s)
creep = 1 / reciprocal
along = sp.diff(reciprocal, e) * creep + sp.diff(reciprocal, s) * (-(E / Z) * creep)
step(
    "separable law: d(c/a)/dt = c'/c + (E/Z) a'/a",
    is_zero(
        along
        - sp.diff(strain_law(e), e) / strain_law(e)
        - E / Z * sp.diff(stress_law(s), s) / stress_law(s)
    ),
)

# 7. A factor on the ductility curve divides the damage and both terms of the bound.
factor, kappa, eL, eU = sp.symbols("c kappa epsilon_L epsilon_U", positive=True)
reference_rate = Z * s0 / (E * T)


def quantities(level: sp.Expr) -> tuple[sp.Expr, ...]:
    """The damage rate, the first and the second term of the bound for a ductility curve times
    `level`."""
    reference = Z * s0 / E / (level * C * reference_rate**n1 * s0**-m1)
    return (
        rate / (level * ductility),
        Z * s0 / (E * level * eL),
        kappa * reference + Z * s0 / (E * level * eU),
    )


step(
    "a ductility curve times c: damage rate and both terms of the bound are divided by c",
    all(
        is_zero(sp.simplify(scaled * factor - plain))
        for scaled, plain in zip(quantities(factor), quantities(sp.Integer(1)), strict=True)
    ),
)

# 8. A ductility at the edge of a shelf for the whole dwell (n n1 = m1): the damage has a corner.
strain = sp.Function("strain")(A)  # the creep strain of the dwell, whatever it is
level = ductility.subs(s, 1)  # C A^n1
step(
    "n n1 = m1: the ductility C A^n1 does not change with stress",
    is_zero(sp.expand(sp.powdenest(ductility.subs(m1, n * n1), force=True)) - level),
)
on_shelf = sp.diff(strain / eL, A)  # slower laws: the ductility is held at the lower shelf
above_shelf = sp.diff(strain / level, A).subs(C, eL / A**n1)  # faster laws, at C A^n1 = eL
step(
    "n n1 = m1 at the lower shelf: the slope in A jumps by -n1 damage / A",
    is_zero(sp.expand(above_shelf - on_shelf + n1 * strain / eL / A)),
)

# 9. The numbers in the proof of the counterexample with a primary load (G10).
clock = sp.symbols("tau", positive=True)
start, length = 201, 240
longest = clock**2 / 2 + 2 * clock  # Z = 1: strain <= clock + 2
step("Z = 1: the time is at most 240 at the clock 20", longest.subs(clock, 20) == length)
least = clock**2 / 2 + 20 * clock - sp.Rational(1, 10) * sp.Rational(start - 1, 2 * 10)  # Z = 10
end, early = sp.Rational(98, 10), sp.Rational(2, 10)
step("Z = 10: the time is above 240 at the clock 9.8", least.subs(clock, end) > length)
decay = sp.Rational(start - 1, start + 1) * sp.exp(-2 * 10 * early)
step(
    "Z = 10: at the clock 0.2 the stress is within 2/15 of 1 and the strain at least 20",
    bool(2 * decay / (1 - decay) < sp.Rational(2, 15))
    and early + 20 - sp.Rational(1, 10) * sp.Rational(2, 15) >= 20,
)
early_time = early**2 / 2 + 20 * early  # the strain is at most clock + 20
step(
    "Z = 10: the damage is at most 4.02 + 29.8 - 0.99 * 20 < 15",
    early_time == sp.Rational(402, 100)
    and early_time + (end + 20) - sp.Rational(99, 100) * 20 < 15,
)
print("\nall symbolic steps hold")
