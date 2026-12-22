"""Computer algebra for creep damage in each bar (statements D1 and D4 to D6 in
`lean/Part3/Damage.lean`) and for a layer that hardens under load (S1 to S3 in
`lean/Part3/Service.lean`).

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

# 6. D6: a bulk of share phi_B carries a layer of two slices. With R = P over the summed
#    strength, the slices and the uniform layer of mean strength carry the same load.
phi_b, phi_1, phi_2, k_b = sp.symbols("phi_B phi_1 phi_2 k_B", positive=True)
mean = (phi_1 * k1 + phi_2 * k2) / (phi_1 + phi_2)
reference = P / (phi_b * k_b + phi_1 * k1 + phi_2 * k2)
step(
    "bulk and slices carry P",
    is_zero(reference * (phi_b * k_b + phi_1 * k1 + phi_2 * k2) - P),
)
step(
    "bulk and uniform layer carry P at the same reference stress",
    is_zero(reference * (phi_b * k_b + (phi_1 + phi_2) * mean) - P),
)

print("all steps hold")
