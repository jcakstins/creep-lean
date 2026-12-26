"""Computer algebra for the bound from one run (statements J, K and M in `lean/Part7/OneRun.lean`,
`lean/Part7/Tensor.lean` and `lean/Part7/Damage.lean`).

Model. Fibre i has the share W_i, the modulus 1 and the depth y_i. The section stays plane, so its
strain is a + kappa y_i. A load is an axial force and a moment. The true history carries the load Q
and the trial Q + k P. A prime marks the trial.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/one_run.py
"""

import sympy as sp

t = sp.symbols("t", nonnegative=True)
k = sp.symbols("k", positive=True)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The difference x = sigma' - sigma of the two stresses, e = c' - c of the creep strains and
#    v = u' - u of the displacements satisfy x_i + e_i = v_1 + v_2 y_i and carry the load k P alone.
#    Solve these for x and v in three fibres with creep strains that are any functions of time.
W = sp.symbols("W_1:4", positive=True)
y = sp.symbols("y_1:4", real=True)
P = sp.symbols("P_1 P_2", real=True)
e = [sp.Function(f"e_{i}")(t) for i in range(1, 4)]
v_1, v_2 = sp.symbols("v_1 v_2", real=True)
stress = [v_1 + v_2 * y[i] - e[i] for i in range(3)]
balance = [
    sum(W[i] * stress[i] for i in range(3)) - k * P[0],
    sum(W[i] * y[i] * stress[i] for i in range(3)) - k * P[1],
]
answer = sp.solve(balance, [v_1, v_2], dict=True)[0]
v = [sp.together(answer[v_1]), sp.together(answer[v_2])]
x = [v[0] + v[1] * y[i] - e[i] for i in range(3)]
work = P[0] * v[0] + P[1] * v[1]

# 2. The energy of the difference, less the work of the extra load, changes at the rate
#    -sum W_i x_i e_i' and nothing else.
psi = sum(W[i] * x[i] ** 2 for i in range(3)) / 2 - k * work
rate = -sum(W[i] * x[i] * sp.diff(e[i], t) for i in range(3))
step("d/dt (energy - k P v) = - sum W x de/dt", is_zero(sp.together(sp.diff(psi, t) - rate)))

# 3. Without creep it is -k^2 f / 2, where f is the displacement P under its own unit load.
no_creep = dict.fromkeys(e, 0)
f = sp.together(work.subs(no_creep) / k)
step("it starts from - k^2 f / 2", is_zero(sp.together(psi.subs(no_creep) + k**2 * f / 2)))

# 4. The energy is never below k^2 f / 2: the rest is the energy of x less its elastic part.
elastic = [x[i].subs(no_creep) for i in range(3)]
left = sum(W[i] * x[i] ** 2 for i in range(3)) / 2 - k**2 * f / 2
square = sum(W[i] * (x[i] - elastic[i]) ** 2 for i in range(3)) / 2
step("energy - k^2 f / 2 is a sum of squares", is_zero(sp.together(left - square)))

# 5. So with G the total gap, k^2 f / 2 - k P v <= psi(T) <= G - k^2 f / 2. Solved for the true
#    displacement P u = P u' - P v this is the bound of J1.
G, trial, change, own = sp.symbols("G U_trial Pv f", real=True)
slack = (G - k**2 * own / 2) - (k**2 * own / 2 - k * change)
bound = trial - k * own + G / k
step("P u <= P u' - k f + G / k", is_zero(slack / k - (bound - (trial - change))))

# 6. The gap of linear creep, y = a x: the most of (s - x)(a x - r) over x is (a s - r)^2 / (4 a),
#    which is zero only when the trial follows the law, r = a s (J2).
s, r, trial_x = sp.symbols("s r x", real=True)
a = sp.symbols("a", positive=True)
product = (s - trial_x) * (a * trial_x - r)
step(
    "the gap of linear creep is (a s - r)^2 / (4 a)",
    is_zero((a * s - r) ** 2 / (4 * a) - product - a * (trial_x - (a * s + r) / (2 * a)) ** 2),
)

# 7. One bar under the load q in linear creep of rate a stretches to q + a q T. For a trial with
#    the extra load k and the rate r, the bound is above that by T (a (q - k) - r)^2 / (4 a k).
#    It is exact for r = a (q - k): the bound cannot be improved in general.
q, T = sp.symbols("q T", positive=True)
one_bar = q + k + r * T - k + T * (a * (q + k) - r) ** 2 / (4 * a) / k
excess = T * (a * (q - k) - r) ** 2 / (4 * a * k)
step("one bar: bound - truth is a square", is_zero(one_bar - (q + a * q * T) - excess))

# 8. For the band from a / F to a F and that trial at the fast edge, r = a F (q - k), the gap of the
#    fast edge is the larger one from k = q (F - 1) / (F + 1): there the two gaps are equal.
F = sp.symbols("F", positive=True)
edge = q * (F - 1) / (F + 1)
speed = a * F * (q - k)
gap_fast = (a * F * (q + k) - speed) ** 2 / (4 * a * F)
gap_slow = (a / F * (q + k) - speed) ** 2 / (4 * a / F)
equal = is_zero(sp.factor((gap_fast - gap_slow).subs(k, edge)))
step("one bar: the band is bounded exactly", equal)

# 9. Hooke's law (K1). With m the trace and D^2 the size of the deviator, |sigma|^2 = D^2 + m^2 / d,
#    and the energy (1 + nu) |sigma|^2 - nu m^2 is (1 + nu) D^2 + (1 - (d - 1) nu) m^2 / d.
nu, m, size, d = sp.symbols("nu m D d", real=True)
energy = (1 + nu) * (size**2 + m**2 / d) - nu * m**2
split = (1 + nu) * size**2 + (1 - (d - 1) * nu) * m**2 / d
step("Hooke's law is positive for -1 < nu < 1 / (d - 1)", is_zero(energy - split))

# 10. A trial may start with creep strains e. Then the start of step 3 becomes
#     energy(rho) - k sum W sigma_P e - k^2 f / 2, where rho is the stress that e leaves without
#     load and sigma_P the stress under the load P alone.
left_by_creep = [part.subs(k, 0) for part in x]
sigma_p = [sp.together(part / k) for part in elastic]
energy_left = sum(W[i] * left_by_creep[i] ** 2 for i in range(3)) / 2
on_start = sum(W[i] * sigma_p[i] * e[i] for i in range(3))
start = energy_left - k * on_start - k**2 * f / 2
step("a start with creep adds energy - k sum W s_P e", is_zero(sp.together(psi - start)))

# 11. For one linear creep law of rates J_i the best trial is the truth plus k times the backward
#     run de/dt = -J a, e(T) = 0, where a is its stress under the load P. Its bound is exact. The
#     gap is k^2 sum W J a^2, by step 6. Step 2 integrates that to k^2 times the change of
#     energy(a) - P v, which is -f / 2 at the end and g at the start.
g = sp.symbols("g", real=True)
gap_total = k**2 * (-own / 2 - g)
truth = sp.symbols("truth", real=True)
recipe = (truth + k * own) - k * own / 2 + (gap_total + k**2 * g) / k
step("one linear law: the bound is exact in any structure", is_zero(recipe - truth))

# 12. Damage (J4). Trial and truth carry the same load, so step 2 with P = 0 is the change of the
#     energy of x. Each point obeys  x (c' - e') + k g <= Phi  with e' the rate of the trial and c'
#     that of the truth, and e = trial - truth. So d(energy)/dt <= sum W Phi - k sum W g.
no_load = {P[0]: 0, P[1]: 0}
energy_x = sum(W[i] * x[i].subs(no_load) ** 2 for i in range(3)) / 2
change_x = -sum(W[i] * x[i].subs(no_load) * sp.diff(e[i], t) for i in range(3))
step(
    "d/dt energy = - sum W x de/dt under one load",
    is_zero(sp.together(sp.diff(energy_x, t) - change_x)),
)
#     The energy starts at energy(rho) and is never negative, so 0 <= energy(rho) + G - k H.
H, stored, final = sp.symbols("H E_rho E_end", nonnegative=True)
harm = sp.solve(sp.Eq(final, stored + G - k * H), H)[0]
step("k H = energy(rho) + G - energy at the end", is_zero(k * harm - (stored + G - final)))

# 13. The damage of one bar in linear creep of rate a, with the ductility D: the truth is a q T / D.
#     For a trial at the rate r under the load q itself, the gap (q - x)(a x - r) + k a x / D is
#     most at one x, and with r = a (q - k / D) the bound is exact.
D = sp.symbols("D", positive=True)
gap_harm = (q - trial_x) * (a * trial_x - r) + k * a * trial_x / D
at = sp.solve(sp.diff(gap_harm, trial_x), trial_x)[0]
most = gap_harm.subs(trial_x, at)
step(
    "the gap with harm is that of the stress q + k / D, less k r / D",
    is_zero(most - ((a * (q + k / D) - r) ** 2 / (4 * a) + k * r / D)),
)
step(
    "one bar: the damage is bounded exactly",
    is_zero(most.subs(r, a * (q - k / D)) * T / k - a * q * T / D),
)

# 14. A slice with the modulus m (in units of that of the metal below the layer) and the creep law
#     B s^n. In the variables s / sqrt(m) and strain * sqrt(m) its modulus is 1, its law has the
#     factor B m^((n + 1) / 2), and the work of stress on strain is unchanged.
m, B, n, z, strain = sp.symbols("m B n z epsilon", positive=True)
rate_z = sp.sqrt(m) * B * (sp.sqrt(m) * z) ** n
step(
    "a slice of another modulus creeps like B m^((n + 1) / 2) z^n",
    is_zero(
        sp.powsimp(sp.expand_power_base(rate_z / z**n / m ** ((n + 1) / 2) / B, force=True)) - 1
    ),
)
step("its modulus is 1", is_zero((m * strain / sp.sqrt(m)) / (sp.sqrt(m) * strain) - 1))
step(
    "its work is the same",
    is_zero((m * strain / sp.sqrt(m)) * (sp.sqrt(m) * strain) - m * strain**2),
)

# 15. A closed tube of the radii A < C under the pressure p (Lame), with K = p A^2 / (C^2 - A^2).
#     The hoop, radial and axial stresses are K (1 + C^2 / R^2), K (1 - C^2 / R^2) and K. The mean
#     of the hoop strain over the wall is the number that the elastic pipe is compared with.
A, C, R, p, E_, v = sp.symbols("A C R p E nu", positive=True)
K = p * A**2 / (C**2 - A**2)
hoop, radial, axial = K * (1 + C**2 / R**2), K * (1 - C**2 / R**2), K
step("Lame: the stresses balance", is_zero(sp.diff(R * radial, R) - hoop))
step("Lame: the bore carries the pressure", is_zero(radial.subs(R, A) + p))
step("Lame: the outside is free", is_zero(radial.subs(R, C)))
strain_hoop = (hoop - v * (radial + axial)) / E_
displacement = R * strain_hoop
strain_radial = (radial - v * (hoop + axial)) / E_
step("Lame: the strains fit together", is_zero(sp.diff(displacement, R) - strain_radial))
total = sp.integrate(sp.expand(strain_hoop * 2 * R), R)
mean = (total.subs(R, C) - total.subs(R, A)) / (C**2 - A**2)
form = K / E_ * (1 - 2 * v + (1 + v) * C**2 * 2 * sp.log(C / A) / (C**2 - A**2))
step("Lame: the mean hoop strain of the wall", is_zero(sp.expand_log(mean - form, force=True)))

print("all steps hold")
