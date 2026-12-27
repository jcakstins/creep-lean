"""Computer algebra for two bars of different materials that share one strain
(statements R, S, N and L in `lean/Part2/TwoBar.lean`, `Approach.lean` and `Mirror.lean`).

The division of labour in this project: a computer-algebra system (SymPy) carries out the
manipulations exactly, Lean checks the theorems that are built on them, and floating-point
numerics puts numbers on the results. Each step below ends in an assertion that an expression
simplifies to zero for symbolic parameters; nothing is evaluated in floating point.

Model. Bar i has Young's modulus E_i, a share phi_i of the cross-section, stress s_i and creep
strain c_i. The bars carry the mean stress P between them and have the same total strain,
apart from a mismatch strain m (zero after elastic loading):

    phi_1 s_1 + phi_2 s_2 = P,        s_1 / E_1 + c_1 = s_2 / E_2 + c_2 + m.

Run from numerics/:   uv run python symbolic/two_bar.py
"""

import sympy as sp

E1, E2, phi1, phi2, P = sp.symbols("E_1 E_2 phi_1 phi_2 P", positive=True)
A1, C = sp.symbols("A_1 C", positive=True)
m, t = sp.symbols("m t", real=True)
n1, m1 = sp.symbols("n_1 m_1", positive=True)
# The creep exponent is above 1. Writing it as 1 + k with k positive tells SymPy so.
k = sp.symbols("k", positive=True)
n = 1 + k


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. Reduction to one equation (R1, R2). Solve equilibrium and compatibility for the two
#    stresses in terms of the creep strains, then differentiate.
c1, c2 = sp.Function("c_1")(t), sp.Function("c_2")(t)
s1, s2 = sp.symbols("s_1 s_2", real=True)
stresses = sp.solve(
    [phi1 * s1 + phi2 * s2 - P, s1 / E1 + c1 - s2 / E2 - c2 - m], [s1, s2], dict=True
)[0]
Z = 1 + phi2 * E2 / (phi1 * E1)
start = (E2 / Z) * (P / (phi1 * E1) - m)
step(
    "stress in bar 2 = start stress - (E2/Z) (c2 - c1),  Z = 1 + phi2 E2 / (phi1 E1)",
    is_zero(stresses[s2] - (start - (E2 / Z) * (c2 - c1))),
)
rate1, rate2 = sp.symbols("f_1 f_2", real=True)  # the creep rates of the bars at this instant
stress_rate = sp.diff(stresses[s2], t).subs({sp.diff(c1, t): rate1, sp.diff(c2, t): rate2})
step("d(s2)/dt = -(E2/Z) (f2 - f1)", is_zero(stress_rate + (E2 / Z) * (rate2 - rate1)))
step(
    "elastic loading (m = 0): start stress = E2 P / (phi1 E1 + phi2 E2)",
    is_zero(start.subs(m, 0) - E2 * P / (phi1 * E1 + phi2 * E2)),
)

# 2. Steady state for Norton creep with a common exponent (N1, N2). Write the ratio of the
#    creep coefficients as A2 = A1 r^n, so r = (A2/A1)^(1/n) and (A1/A2)^(1/n) = 1/r.
r = sp.symbols("r", positive=True)
A2 = A1 * r**n
steady2 = P / (phi1 * r + phi2)
steady1 = (P - phi2 * steady2) / phi1


def same(left: sp.Expr, right: sp.Expr) -> bool:
    """Whether two positive expressions are equal, compared through their logarithms."""
    return is_zero(sp.expand_log(sp.log(sp.factor(left)) - sp.log(sp.factor(right)), force=True))


step("steady state: both bars creep at the same rate", same(A2 * steady2**n, A1 * steady1**n))
step(
    "steady stress of bar 1 = P / (phi1 + phi2 (A1/A2)^(1/n))",
    is_zero(steady1 - P / (phi1 + phi2 / r)),
)

# 3. The matching condition (N3): the elastic start is above the steady state exactly when
#    E2/E1 exceeds (A1/A2)^(1/n), because start/steady = (phi1 r + phi2) / (phi1 E1/E2 + phi2).
step(
    "elastic start / steady stress = (phi1 (A2/A1)^(1/n) + phi2) / (phi1 E1/E2 + phi2)",
    is_zero(start.subs(m, 0) / steady2 - (phi1 * r + phi2) / (phi1 * E1 / E2 + phi2)),
)

# 4. How fast the steady state is approached. Near it the stress in bar 2 obeys
#    d(s2 - steady)/dt = -(E2/Z) F'(steady) (s2 - steady), F(s) = A2 s^n - A1 ((P - phi2 s)/phi1)^n.
#    The steady creep strain accumulated in one time constant contains no creep coefficient:
#    it is the product of the two steady stresses over n P, times (phi1/E2 + phi2/E1).
s = sp.symbols("s", positive=True)
law = A2 * s**n - A1 * ((P - phi2 * s) / phi1) ** n
slope = sp.diff(law, s).subs(s, steady2)
steady_rate = A2 * steady2**n
time_constant = Z / (E2 * slope)
step(
    "steady creep strain in one time constant = (phi1/E2 + phi2/E1) s1* s2* / (n P)",
    same(steady_rate * time_constant, (phi1 / E2 + phi2 / E1) * steady1 * steady2 / (n * P)),
)

# 5. Displacement control (no load, N4). Bar 1 is then in compression at (phi2/phi1) s, and with
#    the odd extension of Norton's law the redistribution law is Norton's law with the
#    coefficient A2 + A1 (phi2/phi1)^n.
rho = phi2 / phi1
effective = A2 + A1 * rho**n
step(
    "no load: f2(s) - f1(-(phi2/phi1) s) = (A2 + A1 (phi2/phi1)^n) s^n",
    is_zero(A2 * s**n + A1 * (rho * s) ** n - effective * s**n),
)
top, coefficient = sp.symbols("s_0 A_eff", positive=True)
time = sp.symbols("time", nonnegative=True)
relaxed = (top ** (1 - n) + (n - 1) * E2 * coefficient / Z * time) ** (1 / (1 - n))
step(
    "no load: (s0^(1-n) + (n-1) (E2 A_eff/Z) t)^(-1/(n-1)) solves ds/dt = -(E2/Z) A_eff s^n",
    is_zero(relaxed.subs(time, 0) - top)
    and is_zero(sp.diff(relaxed, time) / (E2 / Z * coefficient * relaxed**n) + 1),
)

# 6. Damage of bar 2 under displacement control (N5). Its damage rate at stress s is
#    (A2 s^n)^(1 - n1) s^m1 / C. That is (A2/A_eff)^(1 - n1) times the damage rate of a single
#    point whose creep coefficient is A_eff, and the stress history is that single point's.
Ae = sp.symbols("A_e", positive=True)
own = (A2 * s**n) ** (1 - n1) * s**m1 / C
single = (Ae * s**n) ** (1 - n1) * s**m1 / C
step(
    "damage rate of bar 2 = (A2/A_eff)^(1-n1) * damage rate of a single point with A_eff",
    is_zero(sp.expand_log(sp.log(own / single) - (1 - n1) * sp.log(A2 / Ae), force=True)),
)

# 7. A partner that creeps faster lowers the damage of bar 2 under displacement control (N9).
#    The damage rate of bar 2 is a constant without A_1 times s^(n (1 - n1) + m1), and its
#    stress falls at every instant when A_1 rises.
step(
    "s d/ds log(damage rate of bar 2) = n (1 - n1) + m1",
    is_zero(sp.expand_log(sp.log(own), force=True).diff(s) * s - (n * (1 - n1) + m1)),
)

# 8. A thin layer on a thick substrate (phi2 -> 0). The substrate creeps at the steady rate
#    and stretches the layer at that rate. With y = s2 / steady stress and
#    tau = E2 * (steady rate) * time / steady stress, the layer obeys dy/dtau = 1 - y^n, so
#    tau(y) - tau(y0) = H(y) - H(y0), H(y) = y * 2F1(1, 1/n; 1 + 1/n; y^n) for y < 1.
#    Term by term: 1/(1 - y^n) = sum y^(j n), and the j-th coefficient of H is 1/(j n + 1).
j = sp.symbols("j", integer=True, nonnegative=True)
N = sp.symbols("N", positive=True)  # the exponent, for this step
coefficient = sp.rf(1, j) * sp.rf(1 / N, j) / (sp.rf(1 + 1 / N, j) * sp.factorial(j))
step(
    "thin layer: series of y 2F1(1, 1/n; 1+1/n; y^n) is the integral of 1/(1 - y^n)",
    sp.simplify(sp.gammasimp(coefficient.rewrite(sp.gamma)) - 1 / (j * N + 1)) == 0,
)

# 9. Start of the dwell given by a tensile ratio: the layer at tau times the stress of the
#    bulk when loading ends, against rho times in the steady state (Norton creep). The
#    redistribution allowance Z (s2(0) - s2*) / E2 tends to P (tau - rho) / E2 as the layer
#    becomes thin.
tau, rho = sp.symbols("tau rho", positive=True)
start_2 = tau * P / (1 - phi2 + phi2 * tau)
steady_2 = rho * P / (1 - phi2 + phi2 * rho)
allowance = (1 + phi2 * E2 / ((1 - phi2) * E1)) * (start_2 - steady_2) / E2
step(
    "thin layer: allowance -> P (tau - rho) / E2",
    is_zero(sp.limit(allowance, phi2, 0) - P * (tau - rho) / E2),
)

step(
    "allowance = Z P phi1 (tau - rho) / (E2 (phi1 + phi2 tau) (phi1 + phi2 rho))",
    is_zero(
        allowance
        - (1 + phi2 * E2 / ((1 - phi2) * E1))
        * P
        * (1 - phi2)
        * (tau - rho)
        / (E2 * (1 - phi2 + phi2 * tau) * (1 - phi2 + phi2 * rho))
    ),
)

# 10. The layer lowers the creep rate of the bulk alone, A1 P^n, by (phi1 + phi2 rho)^n with
#     rho = (A1/A2)^(1/n) = 1/r (L1).
step(
    "bulk alone / steady rate = (phi1 + phi2 rho)^n",
    same(A1 * P**n / steady_rate, (phi1 + phi2 / r) ** n),
)

# 11. The strength ratio behind a measured reduction of the creep rate (L1a), with the shares
#     1 - phi2 and phi2: solve R = (1 - phi2 + phi2 rho)^n for rho.
reduction = sp.symbols("R", positive=True)
(needed,) = sp.solve(reduction ** (1 / N) - (1 - phi2 + phi2 * rho), rho)
step(
    "strength ratio from the reduction: rho - 1 = (R^(1/n) - 1) / phi2",
    is_zero(needed - 1 - (reduction ** (1 / N) - 1) / phi2),
)

# 12. The tensile ratio behind the proof stress of a specimen with a layer. When the specimen is at
#     its proof stress, let the bulk carry the proof stress of the metal as received and the layer
#     tau times that. The specimen carries their mean over the section.
metal, specimen = sp.symbols("Y Y_s", positive=True)
(tensile,) = sp.solve((1 - phi2) * metal + phi2 * tau * metal - specimen, tau)
step(
    "tensile ratio from the proof stresses: tau - 1 = (Y_s / Y - 1) / phi2",
    is_zero(tensile - 1 - (specimen / metal - 1) / phi2),
)

# 13. The time constant of a thin layer (N8b): the steady creep strain of one time constant of
#     step 4, for the shares 1 - phi2 and phi2, as phi2 tends to zero.
steady_1 = P / (1 - phi2 + phi2 * rho)
per_constant = ((1 - phi2) / E2 + phi2 / E1) * steady_1 * steady_2 / (n * P)
step(
    "thin layer: steady creep strain in one time constant -> (rho P / E2) / n",
    is_zero(sp.limit(per_constant, phi2, 0) - rho * P / (n * E2)),
)

# 14. The mirror image (S8, S9, S2c, S5b). Change the sign of the load, the mismatch strain, the
#     stresses and the creep strains: the two model equations keep their form.
model = [phi1 * s1 + phi2 * s2 - P, s1 / E1 + c1 - s2 / E2 - c2 - m]
mirror = {s1: -s1, s2: -s2, c1: -c1, c2: -c2, P: -P, m: -m}
step(
    "mirror image: both model equations change sign and nothing else",
    all(is_zero(e.subs(mirror, simultaneous=True) + e) for e in model),
)

# 15. The single point beside the two bars (S3, S8). With f the creep rate of bar 2 as a
#     function of stress and f* the steady rate, the stress rate of the two bars at the stress s
#     differs from that of the single point at the same stress by the partner's shortfall.
own_rate, partner_rate, common_rate = sp.symbols("f_2 f_1 f_s", real=True)
two_bars = -(E2 / Z) * (own_rate - partner_rate)
point = -(E2 / Z) * (own_rate - common_rate)
step(
    "at one stress: rate of the two bars - rate of the single point = -(E2/Z) (f* - f1)",
    is_zero(two_bars - point + (E2 / Z) * (common_rate - partner_rate)),
)

# 16. The allowance is the same number for either bar (S2, S2c): exchange the labels in
#     Z (s2(0) - s2*) / E2, and use that the start and the steady state carry the same load.
drop = sp.symbols("Delta", real=True)  # what bar 2 sheds, so that bar 1 gains phi2 Delta / phi1
gain = phi2 * drop / phi1
Z_1 = 1 + phi1 * E1 / (phi2 * E2)
step(
    "the allowance is the same for either bar: Z_1 (s1* - s1(0)) / E1 = Z (s2(0) - s2*) / E2",
    is_zero(Z_1 * gain / E1 - Z * drop / E2),
)

print("\nall symbolic steps hold")
