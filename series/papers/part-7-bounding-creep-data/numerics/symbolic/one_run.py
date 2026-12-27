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
#    fast edge is a F k^2. It is the larger one of the two for q (F - 1) / (F + 1) <= k <= q, as
#    every factor of the difference is then positive or zero. So the band is bounded exactly.
F = sp.symbols("F", positive=True)
edge = q * (F - 1) / (F + 1)
speed = a * F * (q - k)
gap_fast = (a * F * (q + k) - speed) ** 2 / (4 * a * F)
gap_slow = (a / F * (q + k) - speed) ** 2 / (4 * a / F)
step("one bar: the gap of the fast edge is a F k^2", is_zero(gap_fast - a * F * k**2))
factors = (F + 1) ** 2 * (k - edge) * (F - 1) * (q * (F + 1) - k * (F - 1))
step(
    "one bar: the gap of the slow edge is smaller from k = q (F - 1) / (F + 1) on",
    is_zero(gap_fast - gap_slow - a / (4 * F) * factors),
)
largest = q + a * F * q * T
step(
    "one bar: the bound is the strain of the fastest material",
    is_zero(q + k + speed * T - k + T * gap_fast / k - largest),
)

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

# 11. One linear creep law of the rates J_i in three fibres. The trial is the truth plus k times the
#     backward run de/dt = -J a, e(T) = 0, where a is its stress under the load P. The gap of step 6
#     is then k^2 J a^2 at each fibre, whatever the true stress s is.
J = sp.symbols("J_1:4", positive=True)
true = sp.symbols("s_1:4", real=True)
backward = [part.subs(k, 1) for part in x]
gaps = []
for i in range(3):
    of_trial, rate_of_trial = true[i] + k * backward[i], J[i] * true[i] - k * J[i] * backward[i]
    gaps.append(W[i] * (J[i] * of_trial - rate_of_trial) ** 2 / (4 * J[i]))
runs_back = {sp.diff(e[i], t): -J[i] * backward[i] for i in range(3)}
alone = psi.subs(k, 1)
step(
    "one linear law: the gap is k^2 times the change of the energy of the backward run",
    is_zero(sp.together(sum(gaps) - k**2 * sp.diff(alone, t).subs(runs_back))),
)
#     So its integral over time is known from the two ends. The backward run ends without creep and
#     starts with the creep strains h_i. The trial starts with k h_i (step 10), ends k f above the
#     truth. The bound of J1 with that start is the truth.
h = sp.symbols("h_1:4", real=True)
begins = dict(zip(e, h, strict=True))
total_gap = k**2 * (alone.subs(no_creep) - alone.subs(begins))
rests = {e[i]: k * h[i] for i in range(3)}
own_end = work.subs(no_creep)
of_start = (energy_left - k * on_start).subs(rests, simultaneous=True)
step(
    "one linear law: the bound is exact in any structure",
    is_zero(sp.together(own_end - k * f + (total_gap + of_start) / k)),
)

# 12. Damage (J4). Trial and truth carry the same load, so x is that of step 1 with P = 0. Let the
#     harm grow at the rate g_i at fibre i. The brackets x (y - r) + k g of the harm gap, where y is
#     the creep rate of the truth and r that of the trial, r - y = de/dt, add up to the change of
#     the energy of x plus k times the harm. The energy starts at energy(rho) and is never negative.
no_load = {P[0]: 0, P[1]: 0}
grows = [sp.Function(f"g_{i}")(t) for i in range(1, 4)]
free = [part.subs(no_load) for part in x]
brackets = sum(W[i] * (free[i] * -sp.diff(e[i], t) + k * grows[i]) for i in range(3))
energy_x = sum(W[i] * free[i] ** 2 for i in range(3)) / 2
step(
    "sum W (x (y - r) + k g) = d/dt (energy + k harm) under one load",
    is_zero(
        sp.together(brackets - sp.diff(energy_x, t) - k * sum(W[i] * grows[i] for i in range(3)))
    ),
)
#     The displacement is a harm too (J8). Creep strains c_i move it by sum W s_P c, where s_P is
#     the stress under the unit load alone.
Q = sp.symbols("Q_1 Q_2", real=True)
crept = sp.symbols("c_1:4", real=True)
under = [
    sum(W[i] * (v_1 + v_2 * y[i] - crept[i]) for i in range(3)) - Q[0],
    sum(W[i] * y[i] * (v_1 + v_2 * y[i] - crept[i]) for i in range(3)) - Q[1],
]
moved = sp.solve(under, [v_1, v_2], dict=True)[0]
displaced = P[0] * moved[v_1] + P[1] * moved[v_2]
step(
    "creep moves the displacement by sum W s_P c",
    is_zero(
        sp.together(
            displaced
            - displaced.subs(dict.fromkeys(crept, 0))
            - sum(W[i] * sigma_p[i] * crept[i] for i in range(3))
        )
    ),
)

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
#     In the band from a / F to a F the trial has the rate a F (q - k / D). The slow edge has the
#     smaller gap from k / D = q (F - 1) / (F + 1) on, by the factors of step 8.
speed = a * F * (q - k / D)
harm_fast, harm_slow = (most.subs(a, each).subs(r, speed) for each in (a * F, a / F))
step(
    "one bar: the bound on the damage is that of the fastest material",
    is_zero(harm_fast * T / k - a * F * q * T / D),
)
step(
    "one bar, damage: the gap of the slow edge is smaller from k / D = q (F - 1) / (F + 1) on",
    is_zero(harm_fast - harm_slow - a / (4 * F) * factors.subs(k, k / D)),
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
