"""Computer algebra for a metal that creeps, yields and hardens (statement P in
`lean/Part7/Hardening.lean`).

Model. A wall whose modulus changes through its depth y. It stays plane, so its strain is
a + kappa y. The creep strain and the plastic strain change with depth and time. The metal hardens
with the modulus H: its yield surface moves by the back stress H p.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/yielding.py
"""

import sympy as sp


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The difference x of the stresses of trial and truth carries no load, and x / E + e + p = a +
#    kappa y, where e and p are the differences of the creep and plastic strains. Solve for a and
#    kappa in a wall with the modulus E = 1 + g y.
t, y = sp.symbols("t y", nonnegative=True)
g, H = sp.symbols("g H", positive=True)
a, kappa = sp.symbols("a kappa", real=True)
modulus = 1 + g * y
crept = sum(sp.Function(f"e_{i}")(t) * y**i for i in range(2))
flowed = sum(sp.Function(f"p_{i}")(t) * y**i for i in range(3))


def through_wall(field: sp.Expr) -> sp.Expr:
    return sp.integrate(sp.expand(field), (y, 0, 1))


left = modulus * (a + kappa * y - crept - flowed)
answer = sp.solve([through_wall(left), through_wall(y * left)], [a, kappa], dict=True)[0]
x = left.subs(answer)

# 2. The internal strain alpha = sqrt(H) p stores the energy alpha^2 / 2 = H p^2 / 2 in each unit of
#    volume. The energy of the difference, elastic and stored, changes only by the work of x on the
#    creep and by the work of x less the back stress, x - H p, on the plastic flow (P1).
alpha = sp.sqrt(H) * flowed
energy = through_wall(sp.cancel(sp.together(x / modulus)) * x) / 2 + through_wall(alpha**2) / 2
rate = -through_wall(x * sp.diff(crept, t)) - through_wall((x - H * flowed) * sp.diff(flowed, t))
step(
    "d/dt (W(x) + int H p^2 / 2 dV) = - int x de/dt dV - int (x - H p) dp/dt dV",
    is_zero(sp.together(sp.diff(energy, t) - rate)),
)

# 3. The true flow only helps (P3). The deviator of the true stress less its back stress has the
#    size s and the flow has the size l along it. The same stress of the trial has a deviator of the
#    size q at the angle z to it. The work of the trial falls short of that of the truth by two
#    terms that are not negative for q <= R <= s.
s, q, flow, limit = sp.symbols("s q l R", nonnegative=True)
z = sp.symbols("z", real=True)
short = flow * s - flow * q * sp.cos(z)
step(
    "l s - l q cos z = l (s - q) + l q (1 - cos z)",
    is_zero(short - flow * (s - q) - flow * q * (1 - sp.cos(z))),
)

# 4. What the flow of the trial costs (P3a). It has the size l at the angle z to the true stress of
#    the size s <= R. The work of the true stress on it is below R l by two terms that are not
#    negative.
step(
    "R l - l s cos z = l (R - s) + l s (1 - cos z)",
    is_zero(limit * flow - flow * s * sp.cos(z) - flow * (limit - s) - flow * s * (1 - sp.cos(z))),
)

# 5. A trial that yields at R' as a metal does has its flow along its own stress, of the size R'.
#    Its flow is l times the unit vector along that stress. The cost R |dp| - x' : dp is then the
#    scatter in yield stress times the flow.
own = sp.symbols("R'", nonnegative=True)
across, around = sp.symbols("a_1 a_2", real=True)
along = sp.Matrix(
    [sp.cos(across), sp.sin(across) * sp.cos(around), sp.sin(across) * sp.sin(around)]
)
its_stress, its_flow = own * along, flow * along
size_of_flow = sp.sqrt(sp.trigsimp(sp.expand(its_flow.dot(its_flow))))
step(
    "a trial that yields at R' costs R |dp| - x' : dp = (R - R') |dp|",
    is_zero(limit * size_of_flow - its_stress.dot(its_flow) - (limit - own) * flow),
)

# 6. Within a time step the stress and the plastic strain of the trial change on straight lines. The
#    cost over the step is then exactly that of the mean stress.
share = sp.symbols("theta", nonnegative=True)
first, last, change = (sp.symbols(f"{name}_1:4", real=True) for name in ("x", "z", "d"))
now = [i + share * (j - i) for i, j in zip(first, last, strict=True)]
work = sp.integrate(sum(i * j for i, j in zip(now, change, strict=True)), (share, 0, 1))
mean = sum((i + j) / 2 * k for i, j, k in zip(first, last, change, strict=True))
step("the work over a step is that of the mean stress", is_zero(work - mean))

print("all steps hold")
