"""Computer algebra for a section in tension with a layer (statements W10 to W16 in
`lean/Part8/Layer.lean`).

Model. The metal has the share 1 - phi of the area, the modulus E_B and the creep rate r_B. The
layer has the share phi, the modulus E_L and the creep rate r_L. Both have the strain rate e, and
together they carry the mean stress P.

Each step ends in an assertion that an expression simplifies to zero.

Run from numerics/:   uv run python symbolic/layer.py
"""

import sympy as sp

phi, EB, EL, P, n, A, S = sp.symbols("phi E_B E_L P n A S", positive=True)
v, e, rB, rL, sL, y, x, y0 = sp.symbols("v e r_B r_L sigma_L y x y_0", real=True)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The metal's stress and its rate follow from the balance of forces.
sB = (P - phi * sL) / (1 - phi)
vB = -phi * v / (1 - phi)
step("(1 - phi) sigma_B + phi sigma_L = P", is_zero((1 - phi) * sB + phi * sL - P))

# 2. One strain rate for both gives the stress rate of the layer.
K = 1 / EL + phi / ((1 - phi) * EB)
found = sp.solve(sp.Eq(vB / EB + rB, v / EL + rL), v)[0]
step("sigma_L' = (r_B - r_L) / K", is_zero(found - (rB - rL) / K))

# 3. The lag: the section gains more strain than the layer creeps, by the elastic strain rate.
step("e - r_L = sigma_L' / E_L", is_zero((v / EL + rL) - rL - v / EL))

# 4. Loaded together, with the layer there from the start, the layer carries more. The excess over P
#    times K is the difference of two elastic strains.
start = EL * P / (phi * EL + (1 - phi) * EB)
step("the elastic start balances P", is_zero(phi * start + (1 - phi) * (start * EB / EL) - P))
step("K (sigma_L(0) - P) = P / E_B - P / E_L", is_zero(K * (start - P) - P * (1 / EB - 1 / EL)))

# 5. Over the whole life the cost of being there before the load is K (sigma_L(0) - P) for the start
#    and (1 / E_B - 1 / E_L) (s - P) for a modulus that grows while the stress climbs to s.
s = sp.symbols("s", positive=True)
step(
    "K (sigma_L(0) - P) + (1 / E_B - 1 / E_L) (s - P) = s (1 / E_B - 1 / E_L)",
    is_zero(K * (start - P) + (1 / EB - 1 / EL) * (s - P) - s * (1 / EB - 1 / EL)),
)

# 6. Unloading after the layer has formed: every part loses the elastic answer to P. What is left in
#    a layer that still carries P is a compression, and in one that was there before it is nothing.
step(
    "left in the layer: P - sigma_L(0) = -(1 - phi) (E_L - E_B) P / (phi E_L + (1 - phi) E_B)",
    is_zero(P - start + (1 - phi) * (EL - EB) * P / (phi * EL + (1 - phi) * EB)),
)

# 7. A thin layer. The metal keeps P and creeps at A P^n. In units: y = sigma_L / P, and x is the
#    creep strain of the section without a layer over P / E_B, so x' = A P^n E_B / P.
crept = A * P**n * EB / P
slope = sp.limit((A * P**n - A * (y * P) ** n / S) / K, phi, 0) / P / crept
step(
    "dy/dx = E_L / E_B (1 - y^n / S)",
    is_zero(sp.powsimp(sp.expand_power_base(slope, force=True)) - EL / EB * (1 - y**n / S)),
)

# 8. Its creep strain over P / E_B is x less the elastic strain that it has gained.
m = EL / EB
Y = sp.Function("y")(x)
gained = sp.diff(x - (Y - y0) / m, x).subs(sp.diff(Y, x), m * (1 - Y**n / S))
step("d/dx [x - (y - y_0) E_B / E_L] = y^n / S", is_zero(gained - Y**n / S))

# 9. At the start the layer creeps at y_0^n / S times the rate of the metal: 1 / S if it formed
#    under load, m^n / S if it was there before. In the end both creep at the rate of the metal.
step(
    "the ratio of the two rates at the start is (E_L / E_B)^n",
    is_zero(sp.powsimp((m**n / S) / (1**n / S)) - m**n),
)
steady = S ** (1 / n)
step("y^n / S = 1 at y = S^(1/n)", is_zero(sp.powsimp(steady**n) / S - 1))
step(
    "the two creep strains then differ by P / E_B - P / E_L",
    is_zero((P / EB) * ((m - 1) / m) - (P / EB - P / EL)),
)

# 10. An inward-growing layer with one modulus: a fibre has more stress by just the elastic strain
#    that it lacks in creep.
cj, cl, eps, E = sp.symbols("c_j c_l epsilon E", positive=True)
step("sigma_j - sigma_l = E (c_l - c_j)", is_zero(E * (eps - cj) - E * (eps - cl) - E * (cl - cj)))

print("all steps hold")
