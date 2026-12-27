"""Computer algebra for any number of bars that share one strain (statements M and U in
`lean/Part2/Bars.lean` and `Energy.lean`), carried out for three bars with symbolic parameters.

Model. Bar i has Young's modulus E_i, a share phi_i of the cross-section, stress s_i, creep
strain c_i and a mismatch strain m_i. All bars have the total strain e and together carry the
mean stress P:

    s_i / E_i + c_i + m_i = e,        sum_i phi_i s_i = P.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/bars.py
"""

import sympy as sp

BARS = 3
E = sp.symbols(f"E_1:{BARS + 1}", positive=True)
phi = sp.symbols(f"phi_1:{BARS + 1}", positive=True)
A = sp.symbols(f"A_1:{BARS + 1}", positive=True)
P, r, t = sp.symbols("P r t", positive=True)
m = sp.symbols(f"m_1:{BARS + 1}", real=True)
c = sp.symbols(f"c_1:{BARS + 1}", real=True)  # creep strains at time t; zero at time 0
star = sp.symbols(f"s_1:{BARS + 1}", real=True)  # steady-state stresses
k = sp.symbols("k", positive=True)
n = 1 + k  # the creep exponent is above 1


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


def solve(creep: tuple) -> tuple[sp.Expr, list[sp.Expr]]:
    """Total strain and stresses for given creep strains, from the two model equations."""
    strain = sp.symbols("e", real=True)
    stresses = [E[i] * (strain - creep[i] - m[i]) for i in range(BARS)]
    (value,) = sp.solve(sum(phi[i] * stresses[i] for i in range(BARS)) - P, strain)
    return value, [s.subs(strain, value) for s in stresses]


strain_0, stress_0 = solve((0,) * BARS)
strain_t, stress_t = solve(c)
over = [(stress_0[i] - star[i]) / E[i] for i in range(BARS)]  # elastic over-strains at the start

# 1. The identity behind M1 to M3: a bar's over-strain now is its over-strain at the start,
#    less its creep strain beyond the steady-state line, plus the total strain beyond it.
step(
    "over-strain now = over-strain at start - (c_i - r t) + (e(t) - e(0) - r t)",
    all(
        is_zero(
            (stress_t[i] - star[i]) / E[i]
            - (over[i] - (c[i] - r * t) + (strain_t - strain_0 - r * t))
        )
        for i in range(BARS)
    ),
)

# 2. Two bars: the spread of the over-strains is the redistribution allowance of S2,
#    Z (s_2(0) - s_2*) / E_2 with Z = 1 + phi_2 E_2 / (phi_1 E_1), when both sets of stresses
#    carry the same load.
start_2, steady_2 = sp.symbols("sigma_2 s_2", real=True)
start_1 = (P - phi[1] * start_2) / phi[0]
steady_1 = (P - phi[1] * steady_2) / phi[0]
spread = (start_2 - steady_2) / E[1] - (start_1 - steady_1) / E[0]
follow_up = 1 + phi[1] * E[1] / (phi[0] * E[0])
step(
    "two bars: spread of the over-strains = Z (s_2(0) - s_2*) / E_2",
    is_zero(spread - follow_up * (start_2 - steady_2) / E[1]),
)

# 3. Norton creep with one exponent (M4): the stresses P kappa_i / sum_j phi_j kappa_j with
#    kappa_i = A_i^(-1/n) carry the load, and every bar creeps at (P / sum_j phi_j kappa_j)^n.
kappa = [A[i] ** (-1 / n) for i in range(BARS)]
weighted = sum(phi[i] * kappa[i] for i in range(BARS))
steady = [P * kappa[i] / weighted for i in range(BARS)]
step(
    "Norton steady state carries the load",
    is_zero(sum(phi[i] * steady[i] for i in range(BARS)) - P),
)
step(
    "Norton steady state: every bar creeps at (P / sum phi kappa)^n",
    all(is_zero(A[i] * steady[i] ** n / (P / weighted) ** n - 1) for i in range(BARS)),
)

# 4. Against the section in the material of bar 3 alone (shares adding to one), the steady
#    creep rate is lower by (sum_j phi_j kappa_j / kappa_3)^n.
alone = A[BARS - 1] * P**n
step(
    "reduction of the steady rate = (area mean of creep strength / bulk strength)^n",
    is_zero(alone / (P / weighted) ** n / (weighted / kappa[BARS - 1]) ** n - 1),
)

# 5. The energy of the difference (U1). With the total strain rate fixed by the load, its
#    derivative is -sum_i phi_i (s_i - s_i*) (f_i(s_i) - r), a sum of terms that are not
#    positive for creep laws that do not decrease with stress. The last steady-state stress and
#    the last stress follow from the load.
rate = sp.symbols(f"f_1:{BARS + 1}", real=True)
free = sp.symbols(f"x_1:{BARS}", real=True)
stress = (*free, (P - sum(phi[i] * free[i] for i in range(BARS - 1))) / phi[-1])
state = (*star[:-1], (P - sum(phi[i] * star[i] for i in range(BARS - 1))) / phi[-1])
strain_rate = sum(phi[i] * E[i] * rate[i] for i in range(BARS)) / sum(
    phi[i] * E[i] for i in range(BARS)
)
energy_rate = sum(
    phi[i] * (stress[i] - state[i]) / E[i] * E[i] * (strain_rate - rate[i]) for i in range(BARS)
)
step(
    "energy rate = -sum phi_i (s_i - s_i*) (f_i - r)",
    is_zero(
        energy_rate + sum(phi[i] * (stress[i] - state[i]) * (rate[i] - r) for i in range(BARS))
    ),
)

# 6. After elastic loading to the strain e the energy of the steady state exceeds that of the
#    start by sum_i phi_i E_i q_i^2 / 2 (U3). The load fixes the last steady-state stress.
elastic = sp.symbols("e_0", positive=True)
begin = [E[i] * elastic for i in range(BARS)]
load = sum(phi[i] * begin[i] for i in range(BARS))
end = (*star[:-1], (load - sum(phi[i] * star[i] for i in range(BARS - 1))) / phi[-1])
step(
    "elastic start: U(s*) - U(s(0)) = sum phi_i E_i q_i^2 / 2",
    is_zero(
        sum(phi[i] * (end[i] ** 2 - begin[i] ** 2) / (2 * E[i]) for i in range(BARS))
        - sum(phi[i] * (begin[i] - end[i]) ** 2 / (2 * E[i]) for i in range(BARS))
    ),
)

# 7. Two bars after elastic loading (U4, U5): q_1 from phi_1 E_1 q_1 + phi_2 E_2 q_2 = 0, and
#    S = phi_2 E_2 Z q_2^2 / (2 P).
q2 = sp.symbols("q_2", real=True)
q1 = -phi[1] * E[1] / (phi[0] * E[0]) * q2
extra = (phi[0] * E[0] * q1**2 + phi[1] * E[1] * q2**2) / (2 * P)
step(
    "two bars: S = phi_2 E_2 Z q_2^2 / (2 P)",
    is_zero(extra - phi[1] * E[1] * follow_up * q2**2 / (2 * P)),
)
start_energy = (phi[0] * E[0] * q1**2 + phi[1] * E[1] * q2**2) / 2  # U_0 = P S
step(
    "two bars: the stress bound of the energy, squared: 2 E_2 U_0 / phi_2 = Z (E_2 q_2)^2",
    is_zero(2 * E[1] * start_energy / phi[1] - follow_up * (E[1] * q2) ** 2),
)
total = phi[0] * E[0] + phi[1] * E[1]
step(
    "two bars: (n + 2) S + q_1 has the sign of q_2 ((n + 2) (phi_1 E_1 + phi_2 E_2) q_2 - 2 P)",
    is_zero(
        (n + 2) * extra
        + q1
        - phi[1] * E[1] * q2 / (2 * P * phi[0] * E[0]) * ((n + 2) * total * q2 - 2 * P)
    ),
)

# 8. Norton creep after elastic loading, a layer of share x on a bulk of share 1 - x (U5a): the
#    steady-state and the start stress of the layer stay bounded as x -> 0, and the factor of U5
#    tends to zero.
x, ratio = sp.symbols("x rho", positive=True)
steady_layer = ratio * P / (1 - x + x * ratio)
start_layer = E[1] * P / ((1 - x) * E[0] + x * E[1])
thin_follow_up = follow_up.subs({phi[0]: 1 - x, phi[1]: x})
factor = (n + 2) * x * thin_follow_up * (steady_layer - start_layer) / (2 * P)
step(
    "thin layer: s_2* -> rho P, s_2(0) -> E_2 P/E_1, (n + 2) phi_2 Z (s_2* - s_2(0))/(2 P) -> 0",
    is_zero(sp.limit(steady_layer, x, 0) - ratio * P)
    and is_zero(sp.limit(start_layer, x, 0) - E[1] * P / E[0])
    and is_zero(sp.limit(factor, x, 0)),
)

print("all steps hold")
