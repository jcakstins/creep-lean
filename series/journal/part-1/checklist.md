---
title: Conditions of each claim
subtitle: "Checklist for the author. It is not part of the manuscript"
---

A short sentence is where a true result becomes a false one. After you have edited the text, check every
sentence that repeats a result against this table. S before a number means the supplementary material.

| Claim | Conditions that have to stay | Where proved | What goes wrong without them |
|:------------------|:----------------------|:----------|:----------------------|
| The damage is a reference damage times a master curve | A1 to A4 | S1 | With primary creep or shelves the computed points leave the curve |
| The damage is bounded before a creep coefficient is chosen | A1, A2, A4, constant shelves or none, $0 < n_1 < 1$, $m_1 \geq 0$ | S2, S3 | With primary creep it is an observation in the cases computed. With a held tensile mean stress, an exponential multiaxial factor and no shelves there is no such bound (S6) |
| The highest creep rate is conservative | The ductility depends on stress only, or stays on the same shelf for every law of the band | S4 | False in general for a rate-dependent ductility and for time fraction |
| The lowest creep rate is conservative | The damage rate depends on stress only and does not decrease with it, or $n_1 \geq 1$ and $n(1 - n_1) + m_1 \geq 0$ | S5(iii) | False in general for $0 < n_1 < 1$ and for a ductility that depends on stress only |
| Neither end is conservative | "In general" or "not in every case", with $0 < n_1 < 1$ and $m_1 \geq 0$ | S5(i) | "Never" is false. In many dwells one of the ends is the worst |
| The rule with $x^*\sigma_0$ | A1 to A4, $0 < n_1 < 1$, $m_1 \geq 0$ | S2, S5(i) | Not valid with a primary load, with shelves or with primary creep. In Fig. 4 the maxima move away from $x^*\sigma_0$ |
| $x^* = {{x_star}}$ and $\kappa = {{kappa}}$ | $n = 8.2$, $n_1 = 0.28$, $m_1 = 0$ | computed from S2 | They are values of one example and not of the steel |
| A larger $Z$ is conservative | $n_1 \leq 1 + m_1/n$, Norton creep, constant $Z$, no primary load, no held mean stress | S7 | Can fail for some hardening laws with a rate-dependent ductility (S17), also with a primary load (S9). It can also fail with a held tensile mean stress (computed example in `build.py`) |
| The damage increases at most in proportion to $Z$ | No strain hardening, no primary load, no held mean stress | S8 | With primary creep and no primary load it was exceeded in {{z_above}} of {{z_cases}} computed cases |
| Tests on one cast cannot tell the models apart | Norton creep | S5(iv) | With primary creep the strain rate is not a function of stress alone |
| The model predicts relaxation tests | "End stress", with primary creep, {{tests_within}} of {{tests}} tests within {{miss}} MPa | compared | It says nothing on damage. No test measured that |
| New | "Not found in the sources consulted", after your own search | your reading | R5 was not available |
