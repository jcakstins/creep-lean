"""Computer algebra for creep damage in each bar (statements D1 and D4 to D6 in
`lean/Part3/Damage.lean`) and for a layer that hardens under load or was hard before loading (S1 to
S4 in `lean/Part3/Service.lean`).

Model. Bars in parallel share the total strain eps. Bar i has modulus E_i, stress sigma_i,
creep strain c_i and a fixed mismatch strain m_i: sigma_i / E_i + c_i + m_i = eps. With Norton
creep A_i sigma^n the creep strength is k_i = A_i^(-1/n) and the steady-state stress is r k_i
for one reference stress r. The stress-modified ductility is C rate^n1 sigma^(-m1), and the
damage rate is the creep rate over the ductility.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/damage.py
"""

import sympy as sp

E, m, s0, s, e0, e = sp.symbols("E m sigma_0 sigma epsilon_0 epsilon", real=True)
n, n1, m1, r, C, C2 = sp.symbols("n n_1 m_1 r C C_2", positive=True)
A1, A2 = sp.symbols("A_1 A_2", positive=True)
phi, rho, P = sp.symbols("phi rho P", positive=True)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. D1: compatibility at the start (no creep strain yet) and later gives the creep strain of
#    a bar from the strain of the specimen and the stress the bar has shed.
creep = sp.solve(sp.Eq(s / E + sp.Symbol("c") + m, e), sp.Symbol("c"))[0]
start = sp.solve(sp.Eq(s0 / E + m, e0), m)[0]
step(
    "c = (eps - eps_0) - (sigma - sigma_0) / E",
    is_zero(creep.subs(m, start) - ((e - e0) - (s - s0) / E)),
)


# 2. D4: the damage rate of a bar in the steady state.
def damage_rate(coefficient: sp.Expr, constant: sp.Expr) -> sp.Expr:
    stress = r * coefficient ** (-1 / n)
    rate = sp.powdenest(coefficient * stress**n, force=True)
    return rate / (constant * rate**n1 * stress ** (-m1))


k1, k2 = A1 ** (-1 / n), A2 ** (-1 / n)
step(
    "damage rate = (r^n)^(1 - n_1) r^m_1 k^m_1 / C",
    is_zero(damage_rate(A1, C) - r ** (n * (1 - n1)) * r**m1 * k1**m1 / C),
)
step(
    "ratio of the damage rates of two bars = (C_2 / C) (k_1 / k_2)^m_1",
    is_zero(damage_rate(A1, C) / damage_rate(A2, C2) - (C2 / C) * (k1 / k2) ** m1),
)

# 3. D5: against the uniform layer with the mean strength k_bar and the same constant.
k_bar = sp.symbols("k_bar", positive=True)
step(
    "slice over equivalent uniform layer = (k / k_bar)^m_1",
    is_zero(damage_rate(A1, C) / damage_rate(k_bar ** (-n), C) - (k1 / k_bar) ** m1),
)

# 4. A layer of share phi that hardens under load to rho times the strength of the bulk.
#    Loaded while alike it starts at the mean stress P; in the steady state it carries
#    rho P / (1 + phi (rho - 1)). By D1 its creep strain ends below that of the specimen by
#    the elastic strain of the stress it has gained.
steady = rho * P / (1 + phi * (rho - 1))
step(
    "lag = P (rho - 1) (1 - phi) / (E (1 + phi (rho - 1)))",
    is_zero((steady - P) / E - P * (rho - 1) * (1 - phi) / (E * (1 + phi * (rho - 1)))),
)

# 5. S1: the stress of the layer from the two creep strains, for any creep laws. Its rate is
#    -(1 - phi) E times the difference of the creep rates.
sL, sB, cL, cB, modulus = sp.symbols("sigma_L sigma_B c_L c_B E_0", real=True)
held = sp.solve(
    [
        sp.Eq((1 - phi) * sB + phi * sL, P),
        sp.Eq(sB / modulus + cB, sL / modulus + cL),
    ],
    [sL, sB],
    dict=True,
)[0]
step(
    "sigma_L = P - (1 - phi) E (c_L - c_B)",
    is_zero(held[sL] - (P - (1 - phi) * modulus * (cL - cB))),
)
step(
    "the finished layer creeps at the rate of the bulk at rho P / (1 + phi (rho - 1))",
    is_zero(steady * rho**-1 - (P - phi * steady) / (1 - phi)),
)

# 6. S4: one section with a layer that hardens under load (creep strain c_L, stress s_L, start
#    stress P) and one with a layer that was hard before loading (c_S, s_S, start stress s_S0).
#    D1 for each layer, at instants at which both sections have gained the same strain.
gained, s_layer, s_hard, s_hard0 = sp.symbols("gained sigma_L sigma_S sigma_S0", real=True)
c_layer = gained - (s_layer - P) / modulus
c_hard = gained - (s_hard - s_hard0) / modulus
step(
    "c_S - c_L = (sigma_S(0) - sigma_S) / E + (sigma_L - P) / E",
    is_zero(c_hard - c_layer - (s_hard0 - s_hard) / modulus - (s_layer - P) / modulus),
)
step(
    "with both layers at the final steady state, c_S - c_L = (sigma_S(0) - P) / E",
    is_zero((c_hard - c_layer).subs({s_layer: steady, s_hard: steady}) - (s_hard0 - P) / modulus),
)

# 7. D6: a bulk of share phi_B carries a layer of two slices. Bars at one creep rate r^n are at r
#    times their creep strengths, and equilibrium fixes r. It is the same with the uniform layer
#    of mean strength in place of the slices.
phi_b, phi_1, phi_2, A_b = sp.symbols("phi_B phi_1 phi_2 A_B", positive=True)
step("a bar at r k creeps at r^n", is_zero(A1 * (r * k1) ** n - r**n))


def reference_stress(bars: list[tuple[sp.Expr, sp.Expr]]) -> sp.Expr:
    """The reference stress at which bars, each given by share and creep coefficient, carry P."""
    return sp.solve(sp.Eq(sum(phi * r * A ** (-1 / n) for phi, A in bars), P), r)[0]


mean = (phi_1 * k1 + phi_2 * k2) / (phi_1 + phi_2)
sliced = reference_stress([(phi_b, A_b), (phi_1, A1), (phi_2, A2)])
uniform = reference_stress([(phi_b, A_b), (phi_1 + phi_2, mean**-n)])
step(
    "slices at one creep rate carry P at r = P / sum phi_i k_i",
    is_zero(sliced - P / (phi_b * A_b ** (-1 / n) + phi_1 * k1 + phi_2 * k2)),
)
step("with the uniform layer of mean strength r is the same", is_zero(uniform - sliced))

print("all steps hold")
