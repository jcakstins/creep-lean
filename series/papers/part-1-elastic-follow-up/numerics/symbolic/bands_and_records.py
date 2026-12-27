"""Computer algebra for the bands of creep laws, the shelves, the published records and strain
hardening.

The same division of labour as in dwell.py and constrained_dwell.py: SymPy carries out the
manipulations, Lean proves the statements built on them (`lean/Part1/ScatterBand.lean`,
`ScatterShelves.lean`, `Records.lean`, `Constraint.lean` and the files `Hardening*.lean`), and
numerics/checks/ evaluates those at sample values. Each step ends in an assertion for symbolic
parameters.

Run from numerics/:   uv run python symbolic/bands_and_records.py
"""

import sympy as sp

E, Z, A, C, T, R, s0 = sp.symbols("E Z A C T R sigma_0", positive=True)
s, t, k = sp.symbols("sigma t k", positive=True)
n1, m1 = sp.symbols("n_1 m_1", real=True)
j = sp.symbols("j", positive=True)
n = 1 + j  # the creep exponent is above 1


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def same(left: sp.Expr, right: sp.Expr) -> bool:
    """Equality of two positive products of powers, compared through their logarithms."""
    return is_zero(sp.expand(sp.expand_log(sp.log(left) - sp.log(right), force=True)))


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The two terms of the bound for constant shelves (F14). e is the ductility at the reference
#    strain rate and the start stress, kappa the peak of the master curve.
e, eL, eU, kappa = sp.symbols("e epsilon_L epsilon_U kappa", positive=True)
first = Z * s0 / (E * eL)
second = kappa * (Z * s0 / E) / e + Z * s0 / (E * eU)
margin = (e / eL - kappa / (1 - eL / eU)) * (1 - eL / eU)
step(
    "first term - second term = (Z s0 / (E e)) (e/eL - kappa/(1 - eL/eU)) (1 - eL/eU)",
    is_zero(first - second - Z * s0 / (E * e) * margin),
)

# 2. What the damage rate of Norton creep depends on (F17): the ductility constants enter only
#    through C A^n1 and through m1 - n n1, which is q - 1.
rate = A * s**n
damage_rate = rate / (C * rate**n1 * s**-m1)
step(
    "damage rate = A stress^(n + q - 1) / (C A^n1)",
    same(damage_rate, A / (C * A**n1) * s ** (n + (m1 - n * n1))),
)

# 3. The sensitivity with shelves (F18). Between the shelves the ductility grows as k^n1 with
#    the factor k on the creep rate, so its reciprocal has the logarithmic derivative -n1/k.
P = sp.symbols("P", positive=True)
step(
    "d(1/(P k^n1))/dk = -(n1/k) / (P k^n1)",
    is_zero(sp.diff(1 / (P * k**n1), k) * k * P * k**n1 + n1),
)

# 4. The multiaxial factor of a dwell with a held mean stress (H5). d1 is the largest principal
#    value of the deviatoric direction, g sigma + sh the mean stress.
alpha, beta, g, sh, d1 = sp.symbols("alpha beta g sigma_h d_1", real=True)
mean = g * s + sh
exponent = alpha * (1 - (s * d1 + mean) / s) + beta * (sp.Rational(1, 2) - 3 * mean / (2 * s))
constant = alpha * (1 - d1 - g) + beta * (sp.Rational(1, 2) - 3 * g / 2)
step(
    "exponent of the factor = constant - (alpha + 3 beta/2) sigma_h / sigma",
    is_zero(exponent - constant + (alpha + 3 * beta / 2) * sh / s),
)

# 5. A logarithmic relaxation record (R1): the creep rate, and the damage in u = ln(1 + b t).
B, b, u = sp.symbols("B b u", positive=True)
record = s0 * (1 - B * sp.log(1 + b * t))
record_rate = Z * s0 / E * B * b / (1 + b * t)
step(
    "creep rate of the record = -(Z/E) d(stress)/dt",
    is_zero(record_rate + Z / E * sp.diff(record, t)),
)
# w = 1 - B u is positive while the stress is
w = sp.symbols("w", positive=True)
rate_u = Z * s0 / E * B * b * sp.exp(-u)
per_u = rate_u / (C * rate_u**n1 * (s0 * w) ** -m1) * sp.exp(u) / b
reference = (Z * s0 / E) / (C * (Z * s0 / (E * T)) ** n1 * s0**-m1)
curve_integrand = B ** (1 - n1) * (b * T) ** -n1 * sp.exp(n1 * u) * w**m1
step(
    "damage per u = reference damage * B^(1-n1) (b T)^(-n1) exp(n1 u) (1 - B u)^m1",
    same(per_u, reference * curve_integrand),
)
x_end = sp.symbols("x", positive=True)
(length,) = sp.solve(sp.Eq(record.subs(t, T), x_end * s0), T)
step(
    "the record ends at x times the start stress when b T = exp((1 - x)/B) - 1",
    is_zero(sp.expand(b * length) - (sp.exp((1 - x_end) / B) - 1)),
)

# 6. Norton relaxation read as a logarithmic record (R2).
c = (n - 1) * (E * A / Z) * s0 ** (n - 1)
y = sp.log(1 + c * t) / (n - 1)
ratio = (s0 ** (1 - n) + (n - 1) * (E * A / Z) * t) ** (1 / (1 - n)) / s0
step(
    "relaxation ratio of a Norton dwell = exp(-y)",
    is_zero(
        sp.expand_log(sp.log(ratio * s0**0), force=True).subs(
            t, (sp.exp((n - 1) * sp.Symbol("Y", positive=True)) - 1) / c
        )
        + sp.Symbol("Y", positive=True)
    ),
)
v = sp.symbols("v", positive=True)
step(
    "exp(-v) = 1 - v + v^2/2 + O(v^3)",
    sp.series(sp.exp(-v), v, 0, 3).removeO() - (1 - v + v**2 / 2) == 0,
)

# 7. A rupture time R/stress as a pair of exponents (R3).
for label, constants in (
    ("n1 = 1, m1 = 1", (R, 1, 1)),
    ("n1 = (n-1)/n, m1 = 0", (R * A ** (1 / n), (n - 1) / n, 0)),
):
    C_, n1_, m1_ = constants
    step(
        f"{label}: damage rate = stress / R and q = 2 - n",
        same(rate / (C_ * rate**n1_ * s**-m1_), s / R) and is_zero(1 + m1_ - n * n1_ - (2 - n)),
    )

# 8. Primary load with a separable hardening law a(s)/c(e) (G8): along the dwell
#    ds/de = -(E/Z) (a(s) - a_ss) / a(s), so (E/Z) e + (integral of a/(a - a_ss) ds) is constant.
a, a_ss, c_e = sp.symbols("a a_ss c", positive=True)
stress_rate = -(E / Z) * (a - a_ss) / c_e
strain_rate = a / c_e
step(
    "d/dt of (E/Z) strain + integral of a/(a - a_ss) over stress = 0",
    is_zero(sp.simplify(E / Z * strain_rate + a / (a - a_ss) * stress_rate)),
)

# 9. The counterexample with a primary load (G10): rate s^2/e, primary stress 1, and the clock w
#    with dw = dt/e. The stress on the clock is a ratio of exponentials.
g_, w_ = sp.symbols("kappa w", positive=True)  # kappa = E/Z
decay = (s0 - 1) / (s0 + 1) * sp.exp(-2 * g_ * w_)
clock_stress = (1 + decay) / (1 - decay)
step(
    "stress on the clock: ds/dw = -kappa (s^2 - 1)",
    sp.simplify(sp.diff(clock_stress, w_) + g_ * (clock_stress**2 - 1)) == 0,
)
step("and it starts at the start stress", sp.simplify(clock_stress.subs(w_, 0) - s0) == 0)
clock_strain = w_ + (s0 - clock_stress) / g_
step(
    "creep strain on the clock: de/dw = s^2",
    sp.simplify(sp.diff(clock_strain, w_) - clock_stress**2) == 0,
)

# 10. Primary and secondary creep in one law (G11): along a dwell with the creep rate r, the
#     reciprocal p of the primary rate A s^n / e^m grows at the rate r p (m/e + (E/Z) n/s).
strain, m_, r_ = sp.symbols("e m r", positive=True)
slowness = strain**m_ * s**-n / A
growth = sp.diff(slowness, strain) * r_ + sp.diff(slowness, s) * (-(E / Z) * r_)
step(
    "d(e^m s^(-n) / A)/dt = r p (m/e + (E/Z) n/s)",
    is_zero(growth / slowness - r_ * (m_ / strain + E / Z * n / s)),
)

# 11. Primary load and the same law (G12, G12b): stress against creep strain, and the ratio of the
#     primary to the secondary rate, which rises with stress as s^(n - k).
rate, floor_rate, k_, B_ = sp.symbols("F F_ss k B", positive=True)
step(
    "dsigma/de = -(E/Z) (1 - F_ss/F)",
    is_zero(-(E / Z) * (rate - floor_rate) / rate + (E / Z) * (1 - floor_rate / rate)),
)
primary_rate, secondary_rate = A * s**n / strain**m_, B_ * s**k_
step(
    "s d/ds log(primary / secondary rate) = n - k",
    is_zero(s * sp.diff(sp.log(primary_rate / secondary_rate), s) - (n - k_)),
)

# 12. The published RCC-MR law with strain hardening is the law of G11: time is eliminated
#     between the primary creep curve and its rate, and the primary rate at constant stress falls
#     below the secondary one at the time t_p.
a1, a2, a3, a4, a5 = sp.symbols("a_1 a_2 a_3 a_4 a_5", positive=True)
curve = a1 * t**a2 * s**a3
primary_law = a2 * a1 ** (1 / a2) * s ** (a3 / a2) / curve ** ((1 - a2) / a2)
step(
    "RCC-MR primary creep: rate = a2 a1^(1/a2) stress^(a3/a2) / strain^((1 - a2)/a2)",
    same(sp.diff(curve, t), primary_law),
)
secondary_law = a4 * s**a5
t_p = (a1 * a2 * s ** (a3 - a5) / a4) ** (1 / (1 - a2))
step(
    "RCC-MR at constant stress: primary rate / secondary rate = (t / t_p)^(a2 - 1)",
    same(sp.diff(curve, t) / secondary_law, (t / t_p) ** (a2 - 1)),
)
print("\nall symbolic steps hold")
