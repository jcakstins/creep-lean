"""Computer algebra for the scatter that a component passes on (`lean/Part9/Factor.lean`,
`lean/Part9/Scatter.lean`, `lean/Part9/Strength.lean`).

Model. The loads are steady. In the same state a cast creeps e times as fast as the reference metal
and has y times its ductility. Its life in a test at a constant stress is k times that of the
reference metal. D(t) is the damage at a point of the component of the reference metal.

Each step ends in an assertion that an expression simplifies to zero.

Run from numerics/:   uv run python symbolic/scatter.py
"""

import sympy as sp


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


t, T, e, y, k, x, b = sp.symbols("t T e y k x b", positive=True)
E, sigma = sp.symbols("E sigma", positive=True)

# 1. One analysis for every cast. A law is any function of the stress and of the creep strain, here
#    for one stress with the elastic strain s / E and the strain rate sum v (total) and r (creep).
creep, stress, move, law = (sp.Function(name) for name in ("c", "s", "u", "f"))
clock = sp.Symbol("w", positive=True)
rate = sp.diff(creep(e * t), t).doit()
step(
    "read at the time e t, the creep strain grows e times as fast",
    is_zero(rate - e * sp.Subs(sp.diff(creep(clock), clock), clock, e * t).doit()),
)
fits = stress(clock) / E + creep(clock) - move(clock)
step(
    "stress / E + creep strain = total strain holds at the time e t if it holds at every time",
    is_zero((stress(e * t) / E + creep(e * t) - move(e * t)) - fits.subs(clock, e * t)),
)

# 2. The damage of the cast. Checked on damage rates with a free exponent and a free constant.
q, d0, d1 = sp.symbols("q d0 d1", positive=True)
reference_rate = d0 + d1 * t**q
D = sp.integrate(reference_rate, (t, 0, T))
cast = sp.integrate(e * reference_rate.subs(t, e * t) / y, (t, 0, T))
step("damage of the cast = D(e T) / y", is_zero(cast - D.subs(T, e * T) / y))

# 3. The test at a constant stress: creep rate v and ductility w of the reference metal.
v, w = sp.symbols("v w", positive=True)
step("life ratio k = y / e", is_zero((y * w / (e * v)) / (w / v) - y / e))
step("so e = y / k", is_zero(sp.solve(sp.Eq(k, y / e), e)[0] - y / k))
step("creep rate over ductility = 1 / life", is_zero(v / w - 1 / (w / v)))

# 4. The two limits. If the mean damage rate D(t)/t does not rise, D(b x) <= b D(x) for b >= 1; if
#    the damage does not fall, D(x) <= D(b x). For two casts b = (y2/k2) / (y/k).
k2, y2, value = sp.symbols("k2 y2 D_x", positive=True)
b12 = (y2 / k2) / (y / k)
step("upper: b D(x) / y2 over D(x) / y = k / k2", is_zero(b12 * value / y2 / (value / y) - k / k2))
step("lower: D(x) / y2 over D(x) / y = y / y2", is_zero(value / y2 / (value / y) - y / y2))

# 5. A falling damage rate: the slope of D(t)/t is (rate now - mean rate) / t.
G = sp.Function("D")
step(
    "d/dt [D/t] = (D' - D/t) / t",
    is_zero(sp.diff(G(t) / t, t) - (sp.diff(G(t), t) - G(t) / t) / t),
)

# 6. The weights. ln(damage) as a function of a = ln k and c = ln y.
a, c = sp.symbols("a c", real=True)
log_damage = sp.log(G(sp.exp(c - a) * T)) - c
place = sp.exp(c - a) * T
slope = sp.Subs(sp.diff(G(clock), clock), clock, place)
kappa = place * slope / G(place)
step("d ln(damage) / d ln k = -kappa", is_zero((sp.diff(log_damage, a) + kappa).doit()))
step("d ln(damage) / d ln y = -(1 - kappa)", is_zero((sp.diff(log_damage, c) + 1 - kappa).doit()))
faster, tougher, weight = sp.symbols("dlnv dlny kappa", real=True)
longer = tougher - faster  # the ductility ratio is the life ratio times the creep rate ratio
step(
    "with the creep rate: d ln(damage) = kappa d ln v - d ln y",
    is_zero(-weight * longer - (1 - weight) * tougher - (weight * faster - tougher)),
)

# 7. The variance as half the mean square of the difference of two draws, for three outcomes.
p1, p2, X1, X2, X3 = sp.symbols("p1 p2 X1 X2 X3", real=True)
shares, values = (p1, p2, 1 - p1 - p2), (X1, X2, X3)
mean = sum(p * X for p, X in zip(shares, values, strict=True))
variance = sum(p * (X - mean) ** 2 for p, X in zip(shares, values, strict=True))
pairs = sum(
    p * r * (X - Z) ** 2
    for p, X in zip(shares, values, strict=True)
    for r, Z in zip(shares, values, strict=True)
)
step("mean of (X - X')^2 = 2 variance", is_zero(pairs - 2 * variance))

# 8. One strength S for each cast, with the exponents n of the creep rate and m of the life.
S, n, m, A, B = sp.symbols("S n m A B", positive=True)
creep_rate, life = A * (sigma / S) ** n, B * (sigma / S) ** (-m)
curve = B * (creep_rate / A) ** (-m / n)
step(
    "life = B (rate / A)^(-m/n) for every S and stress",
    is_zero(sp.powsimp(sp.expand_log(sp.log(curve) - sp.log(life), force=True))),
)
ratio_rate, ratio_life = S ** (-n), S**m
step("ductility ratio = S^(m-n)", is_zero(sp.powsimp(ratio_rate * ratio_life) - S ** (m - n)))
step(
    "as a power of the creep rate ratio: 1 - m/n",
    is_zero(sp.powsimp(sp.powdenest(ratio_rate ** (1 - m / n), force=True)) - S ** (m - n)),
)

# 9. The slope of ln(damage) with ln S, from the weights.
K = sp.Symbol("kappa", real=True)
total = -K * m - (1 - K) * (m - n)
step("d ln(damage) / d ln S = n (1 - m/n - kappa)", is_zero(total - n * (1 - m / n - K)))

# 10. The two limits of the strength for the damage d of the reference metal.
d = sp.Symbol("d", positive=True)
step("S^m = d at S = d^(1/m)", is_zero(sp.powdenest((d ** (1 / m)) ** m, force=True) - d))
high = sp.powdenest((d ** (-1 / (n - m))) ** (m - n), force=True)
step("S^(m-n) = d at S = d^(-1/(n-m))", is_zero(sp.simplify(sp.log(high) / sp.log(d)) - 1))

# 11. Damage that grows as the power K of time: the scatter.
c0 = sp.Symbol("c0", positive=True)
log_power = sp.expand_log(sp.log(c0 * (sp.exp(c - a) * T) ** K / sp.exp(c)), force=True)
step(
    "ln(damage) = ln(c0 T^kappa) - kappa ln k - (1 - kappa) ln y",
    is_zero(log_power - (sp.log(c0) + K * sp.log(T) - K * a - (1 - K) * c)),
)
Z1, Z2, Z3 = sp.symbols("Z1 Z2 Z3", real=True)


def covariance(first: tuple, second: tuple) -> sp.Expr:
    means = [sum(p * X for p, X in zip(shares, each, strict=True)) for each in (first, second)]
    return sum(
        p * (X - means[0]) * (Z - means[1]) for p, X, Z in zip(shares, first, second, strict=True)
    )


others = (Z1, Z2, Z3)
mixed = tuple(-K * X - (1 - K) * Z for X, Z in zip(values, others, strict=True))
step(
    "variance = kappa^2 V1 + (1 - kappa)^2 V2 + 2 kappa (1 - kappa) C",
    is_zero(
        covariance(mixed, mixed)
        - K**2 * covariance(values, values)
        - (1 - K) ** 2 * covariance(others, others)
        - 2 * K * (1 - K) * covariance(values, others)
    ),
)
step("with one strength: slope n (1 - kappa) - m", is_zero(total - (n * (1 - K) - m)))
step("it is zero at kappa = 1 - m/n", is_zero(sp.solve(n * (1 - K) - m, K)[0] - (1 - m / n)))
V1, V2, C = sp.symbols("V_1 V_2 C", real=True)
quadratic = K**2 * V1 + (1 - K) ** 2 * V2 + 2 * K * (1 - K) * C
least = (V2 - C) / (V1 + V2 - 2 * C)
step(
    "the least variance is at kappa = (V2 - C) / (V1 + V2 - 2 C)",
    is_zero(quadratic - quadratic.subs(K, least) - (V1 + V2 - 2 * C) * (K - least) ** 2),
)
lowest = (V1 * V2 - C**2) / (V1 + V2 - 2 * C)
step(
    "the least variance is (V1 V2 - C^2) / (V1 + V2 - 2 C)",
    is_zero(quadratic.subs(K, least) - lowest),
)
step(
    "V1 less the least variance is (V1 - C)^2 / (V1 + V2 - 2 C), and so for V2",
    all(is_zero(V - lowest - (V - C) ** 2 / (V1 + V2 - 2 * C)) for V in (V1, V2)),
)

# 12. The example of two bars: the damage rate (1 + exp(-2t/3)) / 20 of the first bar.
bar = (1 + sp.exp(-2 * t / 3)) / 20
damage = sp.integrate(bar, (t, 0, T))
step("damage of the bar", is_zero(damage - (T / 20 + 3 * (1 - sp.exp(-2 * T / 3)) / 40)))
now = sp.simplify(T * bar.subs(t, T) / damage)
step("kappa goes to 1 at the start", sp.limit(now, T, 0) == 1)
step("kappa goes to 1 in the steady state", sp.limit(now, T, sp.oo) == 1)

# 13. A bar held after loading to the stress s0. The modulus times the creep rate is q s^n. The
# exponent n is 1 + g, and x stands for the bracket 1 + g q s0^g t, which grows from 1.
g, q, s0, x, p = sp.symbols("g q s0 x p", positive=True)
grows = g * q * s0**g
stress = s0 * x ** (-1 / g)


def is_one(ratio: sp.Expr) -> bool:
    return is_zero(sp.expand_log(sp.log(sp.powsimp(ratio)), force=True))


step("bracket 1 at the start: stress s0", is_zero(stress.subs(x, 1) - s0))
falls = -sp.diff(stress, x) * grows
step("the stress falls at the rate q s^n", is_one(falls / (q * stress ** (1 + g))))
held = s0**m / (B * grows * p) * (x**p - 1)
wear = sp.powsimp((stress**m / B).subs(m, g * (1 - p)))
step(
    "the damage rate is s^m / B, p = 1 - m/(n - 1)",
    is_one(sp.diff(held, x).subs(m, g * (1 - p)) * grows / wear),
)
shape = p * (1 - 1 / x) / (1 - x ** (-p))
now = (x - 1) * sp.diff(held, x) / held
step("kappa = p (1 - 1/x) / (1 - x^-p)", is_zero(sp.simplify(now / shape) - 1))
step(
    "p = 1/9: kappa goes to 1/9",
    sp.limit(shape.subs(p, sp.Rational(1, 9)), x, sp.oo) == sp.Rational(1, 9),
)
step(
    "slope n (1 - m/n - p) = m/(n - 1)",
    is_zero(n * (1 - m / n - (1 - m / (n - 1))) - m / (n - 1)),
)


# 14. Another load. The load is l times, the modulus h times, the creep rate a times and the damage
#     rate b times as high, for a creep rate A s^n and a damage rate s^m / B. The history of the
#     second component is that of the first at the time w = j t.
up, h, a1, b1, s1 = sp.symbols("l h a_1 b_1 s_1", positive=True)
j = up ** (n - 1) * h * a1
step(
    "stress l s and strains (l/h) c, (l/h) u fit the modulus h E if s, c and u fit E",
    is_zero(up * sigma / (h * E) + up / h * x - up / h * (sigma / E + x)),
)
step(
    "the creep strain (l/h) c(j t) grows at the rate a A (l s)^n",
    is_zero(sp.powsimp(sp.expand(up / h * j * A * s1**n - a1 * A * up**n * s1**n))),
)


def redistribution(modulus: sp.Expr, constant: sp.Expr, reference: sp.Expr) -> sp.Expr:
    """The time in which the creep strain at the reference stress equals the elastic strain."""
    return reference / modulus / (constant * reference**n)


both_times = redistribution(E, A, s1) / redistribution(h * E, a1 * A, up * s1)
step("the redistribution time is j times shorter", is_one(both_times / j))
second = sp.integrate(b1 * up**m * reference_rate.subs(t, j * t), (t, 0, T))
step(
    "damage at the other load = b l^m D(j T) / j",
    is_zero(second - b1 * up**m / j * D.subs(T, j * T)),
)
at_load = b1 * up**m / j * G(j * T)
there = j * T * sp.Subs(sp.diff(G(clock), clock), clock, j * T) / G(j * T)
step(
    "the weight of life is that of the first component at the time j T",
    is_zero((T * sp.diff(at_load, T) / at_load - there).doit()),
)

# 15. The reference stress. In the tube at its limit load the hoop stress is 2 / sqrt(3) times the
#     yield stress above the radial one, and the radial stress falls from the pressure to zero.
pressure, tension, y0 = sp.symbols("p sigma_t sigma_y", positive=True)
ri, ro, rad, W, rh = sp.symbols("r_i r_o r W r_h", positive=True)
limit = sp.integrate(2 * y0 / sp.sqrt(3) / rad, (rad, ri, ro))
step(
    "limit pressure of the tube = 2 / sqrt(3) sigma_y ln(r_o / r_i)",
    is_zero(sp.expand_log(limit - 2 / sp.sqrt(3) * y0 * sp.log(ro / ri))),
)
reference = sp.sqrt(3) * pressure / (2 * sp.log(ro / ri))
step(
    "pressure over limit pressure times sigma_y = sqrt(3) p / (2 ln(r_o / r_i))",
    is_zero(sp.expand_log(pressure / limit * y0 - reference)),
)
#     With the steady creep of an incompressible tube the equivalent stress falls as r^(-2/n).
top = sp.Symbol("K", positive=True)
carried = sp.integrate(2 / sp.sqrt(3) * top * rad ** (-2 / n) / rad, (rad, ri, ro))
size = sp.solve(sp.Eq(carried, pressure), top)[0]
step(
    "the steady stress for the exponent n tends to it as n grows",
    is_zero(sp.expand_log(sp.limit(size * rad ** (-2 / n), n, sp.oo) - reference)),
)
step(
    "the reference stress on the net section of the plate carries the tension",
    is_zero(tension * W / (W - rh) * 2 * (W - rh) - tension * 2 * W),
)

print("all steps hold")
