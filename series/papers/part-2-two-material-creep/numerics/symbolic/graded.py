"""Computer algebra for a graded layer against the uniform layer that replaces it (statements
G1 to G5 in `lean/Part2/Graded.lean`).

Model. A layer is cut into slices with shares phi_i and Norton creep coefficients A_i, with a
common exponent n. The creep strength of a slice is k_i = A_i^(-1/n), the stress it needs for a
unit creep rate; in the steady state of statement M4 the stress of every slice is r k_i for
one reference stress r. The uniform layer has the share Phi = sum phi_i and a single strength.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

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

# 3. G2: at one creep rate the stress of a slice over the stress of the equivalent layer is
#    k_i / mean k. Both stresses come from inverting Norton's law, A s^n = rate.
rate = sp.symbols("rate", positive=True)
uniform_stress = (rate / equivalent) ** (1 / n)
step(
    "at one creep rate: stress of slice i / stress of the uniform layer = k_i / mean k",
    all(
        is_zero(
            sp.expand_log(
                sp.log((rate / a) ** (1 / n)) - sp.log(uniform_stress) - sp.log(k / mean_strength),
                force=True,
            )
        )
        for a, k in zip(A, strength, strict=True)
    ),
)

# 4. G5: beside any other bar (share psi, strength k_b) the sum over the section that fixes the
#    steady creep rate (statement M4) is the same with the slices and with the uniform layer.
psi, other = sp.symbols("psi k_b", positive=True)
sliced = sum(p * k for p, k in zip(phi, strength, strict=True)) + psi * other
uniform = total * mean_strength + psi * other
load = sp.symbols("P", positive=True)
step(
    "section with another bar: P / sum(share * strength) is the same for slices and uniform layer",
    is_zero(load / sliced - load / uniform),
)

# 5. G3 and G4 rest on Jensen's inequality for two convex functions of a positive number:
#    A^(-1/n), whose mean over the slices is mean k, and k^n, whose mean is that of 1/A. The
#    second is convex for n >= 1; write n = 1 + j with j >= 0.
x = sp.symbols("x", positive=True)
j = sp.symbols("j", nonnegative=True)
step(
    "x^(-1/n) is convex: its second derivative is (n + 1)/n^2 x^(-1/n - 2)",
    is_zero(sp.diff(x ** (-1 / n), x, 2) - (n + 1) / n**2 * x ** (-1 / n - 2)),
)
step(
    "x^(1 + j) is convex for j >= 0: its second derivative is (1 + j) j x^(j - 1)",
    is_zero(sp.diff(x ** (1 + j), x, 2) - (1 + j) * j * x ** (j - 1)),
)
step(
    "the n-th power of the strength is the reduction of the creep rate: k^n = 1/A",
    all(is_zero(k**n - 1 / a) for k, a in zip(strength, A, strict=True)),
)

print("all steps hold")
