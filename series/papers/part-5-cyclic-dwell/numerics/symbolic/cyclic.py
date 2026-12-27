"""Computer algebra for a layered section in a dwell with follow-up and for the relaxation of
one slice (statements F, H and K of `lean/Part5`).

Model. Slices i with area fraction phi_i, modulus E_i, stress s_i and creep strain c_i share
the strain eps. The section's strain grows as its mean stress S = sum phi_i s_i falls:
eps(t) - eps(0) = (Z - 1) (S0 - S) / Ebar, with Ebar = sum phi_i E_i. Two slices are enough
to check the algebra. A slice in a strain-controlled dwell relaxes by Norton's law.

Each step ends in an assertion that an expression simplifies to zero, or is a limit; nothing is
evaluated in floating point.

Run from numerics/:   uv run python symbolic/cyclic.py
"""

import sympy as sp

E1, E2, p1, p2, Z, n, k, A, E, h = sp.symbols("E_1 E_2 phi_1 phi_2 Z n k A E h", positive=True)
t, s0, sL, sB = sp.symbols("t sigma_0 sigma_L sigma_B", positive=True)
a1, a2, b1, b2, c1, c2, eps0, eps = sp.symbols("a_1 a_2 b_1 b_2 c_1 c_2 eps_0 eps", real=True)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. F1 and F2. a_i are the stresses at the start of the dwell, b_i at a later time. Solve
#    compatibility (twice) and the follow-up relation for the creep strains.
Ebar = p1 * E1 + p2 * E2
S0, S = p1 * a1 + p2 * a2, p1 * b1 + p2 * b2
m1, m2 = eps0 - a1 / E1, eps0 - a2 / E2  # what each slice carries besides elastic strain
solution = sp.solve(
    [
        b1 / E1 + c1 + m1 - eps,
        b2 / E2 + c2 + m2 - eps,
        eps - eps0 - (Z - 1) * (S0 - S) / Ebar,
    ],
    [c1, c2, eps],
    dict=True,
)[0]
follow = (Z - 1) * (S0 - S) / Ebar
step(
    "F1: c_1 = (Z - 1)(S0 - S)/Ebar + (a_1 - b_1)/E_1",
    is_zero(solution[c1] - follow - (a1 - b1) / E1),
)
mean = (p1 * E1 * solution[c1] + p2 * E2 * solution[c2]) / Ebar
step("F2: the mean creep strain is Z (S0 - S)/Ebar", is_zero(mean - Z * (S0 - S) / Ebar))
step(
    "F3: c_1 less the mean is (a_1 - b_1)/E_1 - (S0 - S)/Ebar, with no Z",
    is_zero(solution[c1] - mean - (a1 - b1) / E1 + (S0 - S) / Ebar),
)

# 2. Norton relaxation under strain control, and its scaling (H3).
relaxed = (s0 ** (1 - n) + (n - 1) * E * A * t) ** (1 / (1 - n))
step("the closed form relaxes at -E A s^n", is_zero(sp.diff(relaxed, t) + E * A * relaxed**n))
scaled = h * relaxed.subs(t, t / h)
step(
    "H3: h s(t/h) relaxes by the law A (s/h)^n from h s0",
    is_zero(sp.diff(scaled, t) + E * A * (scaled / h) ** n) and is_zero(scaled.subs(t, 0) - h * s0),
)

# 3. H1a. A slice that creeps k times more slowly matches the bulk's creep rate when its
#    stress is k^(1/n) times the bulk's.
q = k ** (1 / n)
step("H1a: (A/k)(q s)^n = A s^n for q = k^(1/n)", is_zero((A / k) * (q * sB) ** n - A * sB**n))
# With s = q s_B the two stresses then change at the rates -q E_2 A s_B^n and -E_1 A s_B^n. The gap
# between them opens when E_1 <= q E_2.
gap_rate = -E1 * (A / k) * (q * sB) ** n + q * E2 * A * sB**n
step(
    "H1a: at s = q s_B the gap s - q s_B opens at the rate (q E_B - E_L) A s_B^n",
    is_zero(gap_rate - (q * E2 - E1) * A * sB**n),
)

# 4. The crossover of creep rates. By step 2 the slice's stress to the power 1 - n is linear
#    in time, and so is the bulk's. Write u for k^(1/n), so that k = u^n. The rates are equal
#    when the slice's stress is u times the bulk's.
u = sp.symbols("u", positive=True)
layer_power = sL ** (1 - n) + (n - 1) * E * (A / u**n) * t
bulk_power = sB ** (1 - n) + (n - 1) * E * A * t
crossover = (u ** (n - 1) * sL ** (1 - n) - sB ** (1 - n)) / ((n - 1) * E * A * (1 - 1 / u))
difference = (layer_power - u ** (1 - n) * bulk_power).subs(t, crossover)
step("crossover time: the slice's stress is k^(1/n) times the bulk's", is_zero(difference))
# H4a. Let the slice start at w times k^(1/n) times the bulk. As 1 - n < 0, the factor
# w^(1-n) - 1 is positive exactly for w < 1.
w = sp.symbols("w", positive=True)
numerator = u ** (n - 1) * (w * u * sB) ** (1 - n) - sB ** (1 - n)
step(
    "H4a: for s_L = w k^(1/n) s_B the numerator of t_r is s_B^(1-n) (w^(1-n) - 1)",
    is_zero(numerator - sB ** (1 - n) * (w ** (1 - n) - 1)),
)

# 5. F0. The section, of length L and area a, is in series with a structure of compliance C and
#    the ends are held: L eps + C a S does not change.
L, a, C, St = sp.symbols("L a C S_t", positive=True)
held = sp.solve(L * eps + C * a * St - L * eps0 - C * a * s0, eps)[0]
factor = 1 + C * a * Ebar / L
step(
    "F0: eps - eps0 = (Z - 1)(S0 - S)/Ebar with Z = 1 + C a Ebar/L",
    is_zero(held - eps0 - (factor - 1) * (s0 - St) / Ebar),
)

# 6. F6 and F6a. Differentiate compatibility and the follow-up relation in time and solve for
#    the rates. f_i are the creep rates.
f1, f2, r1, r2, rate = sp.symbols("f_1 f_2 r_1 r_2 rate")
rates = sp.solve(
    [r1 / E1 + f1 - rate, r2 / E2 + f2 - rate, rate + (Z - 1) * (p1 * r1 + p2 * r2) / Ebar],
    [r1, r2, rate],
    dict=True,
)[0]
fbar = (p1 * E1 * f1 + p2 * E2 * f2) / Ebar
step(
    "F6: the stress rate is E_1 ((1 - 1/Z) fbar - f_1)",
    is_zero(rates[r1] - E1 * ((1 - 1 / Z) * fbar - f1)),
)
g = sp.symbols("g", positive=True)  # the mean creep rate
own = f1 / (f1 - (1 - 1 / Z) * g)
step(
    "F6a: with Z_1 = f_1/(f_1 - (1 - 1/Z) g) the stress rate is -E_1 f_1/Z_1",
    is_zero(E1 * ((1 - 1 / Z) * g - f1) + E1 * f1 / own),
)
step(
    "F6a: Z_1 - 1 and Z_1 - Z have the signs of g and g - f_1 while the stress falls",
    is_zero((own - 1) - (1 - 1 / Z) * g / (f1 - (1 - 1 / Z) * g))
    and is_zero((own - Z) - (Z - 1) * (g - f1) / (f1 - (1 - 1 / Z) * g)),
)

# 7. H4b and H4c. The creep strain (s0 - s)/E grows at the creep rate, and the stress of a long
#    dwell tends to zero because the closed form is a negative power of a growing base.
power, base = sp.symbols("p x", positive=True)
step(
    "H4b: the creep strain grows at A s^n", is_zero(sp.diff((s0 - relaxed) / E, t) - A * relaxed**n)
)
step("H4c: x^(-p) tends to zero", sp.limit(base ** (-power), base, sp.oo) == 0)

# 8. K3d and K5a. The steady start-of-dwell stress, and the plastic strain on unloading.
sy, rng, drop = sp.symbols("sigma_y R rho", positive=True)
smaller = sp.Min(sy, rng - sy).rewrite(sp.Abs)
step("K3d: min(sy, R - sy) = R/2 - |sy - R/2|", is_zero(smaller - rng / 2 + sp.Abs(sy - rng / 2)))
trial = (rng - sy - drop) - rng
step(
    "K5a: the trial stress is rho beyond yield, and the mean stress is -(sy - R/2)",
    is_zero(trial + sy + drop) and is_zero((rng - sy - sy) / 2 + sy - rng / 2),
)

# 9. A layer m times as stiff as the bulk, E the bulk's modulus. Its stress over m is the stress
#    of a slice with the modulus of the bulk that creeps k/m^n times more slowly.
m = sp.symbols("m", positive=True)
over_m = sp.symbols("s", positive=True)
stiff_rate = -m * E * (A / k) * (m * over_m) ** n
step(
    "K6: the stress over m of a layer m times as stiff relaxes at -E A m^n s^n / k",
    is_zero(stiff_rate / m + E * A / (k / m**n) * over_m**n),
)
step(
    "K6: for that slice sy/m = R - k'^(1/n) with k' = k/m^n is R = (sy + k^(1/n))/m",
    is_zero((sy + q) / m - (k / m**n) ** (1 / n) - sy / m),
)

print("all steps hold")
