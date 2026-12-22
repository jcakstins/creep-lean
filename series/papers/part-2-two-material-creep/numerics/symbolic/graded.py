"""Computer algebra for a graded layer against the uniform layer that replaces it (statements
G1 to G4 in `lean/Part2/Graded.lean`).

Model. A layer is cut into slices with shares phi_i and Norton creep coefficients A_i, with a
common exponent n. The creep strength of a slice is k_i = A_i^(-1/n), the stress it needs for a
unit creep rate; in the steady state of statement M4 the stress of every slice is r k_i for
one reference stress r. The uniform layer has the share Phi = sum phi_i and a single strength.

Each step ends in an assertion that an expression simplifies to zero, or that an explicit
expression for a difference is a ratio of positive terms; nothing is evaluated in floating
point.

Run from numerics/:   uv run python symbolic/graded.py
"""

import sympy as sp

SLICES = 3
phi = sp.symbols(f"phi_1:{SLICES + 1}", positive=True)
A = sp.symbols(f"A_1:{SLICES + 1}", positive=True)
n, r = sp.symbols("n r", positive=True)

strength = [a ** (-1 / n) for a in A]
total = sum(phi)
mean_strength = sum(p * k for p, k in zip(phi, strength, strict=True)) / total
equivalent = mean_strength ** (-n)  # the creep coefficient of the equivalent uniform layer


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. G1: the equivalent layer has the same sum of share times strength, the only way in which
#    the layer enters the steady state.
step(
    "Phi (A_eq)^(-1/n) = sum phi_i A_i^(-1/n)",
    is_zero(
        total * sp.powdenest(equivalent ** (-1 / n), force=True)
        - sum(p * k for p, k in zip(phi, strength, strict=True))
    ),
)

# 2. G1: at its stress r (mean strength) the equivalent layer creeps at the common rate r^n.
step(
    "A_eq (r mean k)^n = r^n",
    is_zero(equivalent * sp.powdenest((r * mean_strength) ** n, force=True) - r**n),
)

# 3. G2: the stress of a slice over the stress of the equivalent layer is k_i / mean k.
step(
    "r k_i = (k_i / mean k) (r mean k)",
    all(is_zero(r * k - k / mean_strength * (r * mean_strength)) for k in strength),
)

# 4. G3 for two slices and n = 1, where the gap is explicit: the mean strength less the
#    strength of the layer with the mean coefficient is a ratio of positive terms times
#    (A_1 - A_2)^2, so it is zero only for a uniform layer.
two = phi[0] + phi[1]
gap = (phi[0] / A[0] + phi[1] / A[1]) / two - two / (phi[0] * A[0] + phi[1] * A[1])
explicit = (
    phi[0] * phi[1] * (A[0] - A[1]) ** 2 / (A[0] * A[1] * two * (phi[0] * A[0] + phi[1] * A[1]))
)
step(
    "n = 1, two slices: mean k - (mean A)^(-1) = phi_1 phi_2 (A_1 - A_2)^2 / (...)",
    is_zero(gap - explicit),
)

# 5. G4 for two slices and n = 2: the mean of k^2 less the square of the mean of k is the
#    variance of k, which is not negative.
k1, k2 = sp.symbols("k_1 k_2", positive=True)
variance = (phi[0] * k1**2 + phi[1] * k2**2) / two - ((phi[0] * k1 + phi[1] * k2) / two) ** 2
step(
    "n = 2, two slices: mean k^2 - (mean k)^2 = phi_1 phi_2 (k_1 - k_2)^2 / Phi^2",
    is_zero(variance - phi[0] * phi[1] * (k1 - k2) ** 2 / two**2),
)

print("all steps hold")
