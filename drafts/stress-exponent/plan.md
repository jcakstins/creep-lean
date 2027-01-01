# Plan of the test, written before the data were used

Written before any exponent was computed from the low-stress tests. What was known then: the first rows of each table in
`series/papers/part-9-probabilistic-creep/numerics/src/part9/data`, the exponent between two high stresses for two casts (about 15 and 17),
and the mean law of the source, whose exponent is 9.70.

**Question.** Dislocations that only push each other, with a speed proportional to the force, give a creep rate that goes as stress³.
Steels have about stress¹⁰. Where do the other seven powers come from?

**Data.** Type 304 steel, 20 casts, minimum creep rates. Each cast and heat treatment is followed on its own. The tests at 69 to 117 MPa ran for up to 117 000 hours.

## The three mechanisms

R is the creep rate, σ the stress and n = d ln R / d ln σ.

| | Rate | Exponent |
|---|---|---|
| **Threshold.** Obstacles that hold up to a stress σ₀ | R = A (σ − σ₀)³ | 3σ/(σ − σ₀), falls with σ |
| **Heat.** Obstacles that are passed with the help of heat | R = A σ² sinh(σ/τ) | 2 + (σ/τ) coth(σ/τ), rises with σ |
| **Spread.** Places whose strengths have no typical value | R = A σⁿ | constant |

## Predictions and rules

**P1. The sign.** For a cast with two high stresses and a low one at 593 °C: compare the exponent between the two high stresses with the one between the low stress and the lower high
stress. Threshold: the first is smaller. Heat: the first is larger. Spread: equal. A mechanism is out if its sign fails in more casts than chance allows (one-sided sign test, p < 0.05).

**P2. The low-stress rate.** Each mechanism has two constants. The two high stresses give them. Then the rate at the low stress is a
prediction. The score is |log₁₀(predicted/measured)|. A mechanism passes if its median score is below 0.5 (a factor of 3), which is about the scatter
between casts. For the threshold, a σ₀ above a stress at which the steel creeps is a failure.

**P3. Heat and stress together.** If one strength s(T) sets the scale, whatever the mechanism, then the apparent activation energy Q and n
lie on a straight line at each temperature: Q = Q_D + θ (n − 3), with θ = −R T² d ln s/dT. Q_D is the activation energy of the climb, about
280 kJ/mol for self-diffusion in this steel. The line passes if Q at n = 3 is within 60 kJ/mol of 280, and if θ agrees with the fall of the
tensile strength with temperature within a factor of 2. This needs tests at two temperatures and the same stress, and tensile data.

If all three fail, the draft says so.

## Extension, written after P1 and P2 were tried on the 20 casts and before the whole database was used

First result on the 20 casts: the threshold is out, because it forbids creep at 69 to 117 MPa. Heat is best but its median score is above 0.5, so it does not pass P2. There are only
five casts with a low-stress test, too few for P1.

The [database](https://doi.org/10.24435/materialscloud:99-xr) (CC BY 4.0) has more tests. Only its column names have been read. Rules:

- **Groups.** One reference, one grade, one heat, one treatment, one specimen type, one temperature. Uniaxial tests, not irradiated, no notch, austenitic stainless steels. At least four
  different stresses with a minimum creep rate, over a factor of at least 1.5 in stress.
- **P1 for groups.** A parabola in ln R against ln σ gives n at the middle and c = dn/d ln σ. Heat asks for c = n − 2 (for n well above 3), the
  spread for c = 0, the threshold for c = −n(n − 3)/3. For the sign: the one-sided sign test over the groups, p < 0.05. For the size: the weighted mean of c/(n − 2) with its error.
- **P3.** Groups that differ only in temperature. Q at one stress from ln R against 1/T, by interpolation and not by extrapolation. n at the same place.

## Second extension, 31 December 2026, written after P1, P2 and the database, and before a table from the literature was read

**What was known when this was written.** In the 20 casts of Type 304 and in the groups of Type 316 of the database, Q is far above 280 kJ/mol where n is about 10. P3 was looked at
in these data, with θ of about 30 kJ/mol. Two pairs were seen in a summary of the literature: Type 316H with (n, Q) = (13, 730) and (4, 270), and Zircaloy-4 with (6.7, 201) and (10, 298).
They do not count as a test. An assistant is collecting other pairs, and the table has not been read.

**Idea.** The low exponent and the low activation energy belong together, and so do the high ones. At a low stress the steel follows the law of dislocations that only push each other, n = 3 and Q = Q_D, but slowed by
its obstacles. At a higher stress it escapes from them. The high exponent is this passage.

- **P4. Order.** A material for which one source gives n and Q in two ranges of stress. The range with the higher n has the higher Q. One-sided sign test over the materials, p < 0.05.
- **P5. The line, without a fit.** The range with the highest n gives θ = (Q₁ − Q_D)/(n₁ − 3). Then Q₂ = Q_D + θ(n₂ − 3) is a prediction for each other range. It passes if its median error is below 60 kJ/mol and
  below that of two simple rules: Q₂ = Q₁, and Q₂ = Q_D. Q_D is that of self-diffusion in the matrix, from a source.
- **P6. Which strength.** θ is compared with the value that the shear modulus gives. If θ is more than three times as large, then an obstacle whose strength only follows the modulus is out.
- **P7. A barrier with a constant prefactor.** If R = A R₀ exp(−ΔG/RT) with R₀ = D σ³/(μ²T), a constant A and ΔG = ŝ(T) g(σ/ŝ(T)) with ŝ proportional to the modulus, then for every g
  ln(A R₀/R) = (Q − Q₀ − θ_μ (n − 3))/(RT + θ_μ), where Q₀ is the activation energy of R₀. So each pair of temperatures gives a value of A. The barrier is out for a steel if these values differ by more than three standard errors.
  This was tried on one heat of Type 316 before it was written down, so for that heat it is a description and not a test.

**What counts.** Rates, not lives. Q at a constant stress, not at a constant stress over modulus or over strength, and not after a threshold is subtracted. If a source does not say so, the pair is left out and listed.
Every pair of the table is used or listed with the reason why not.

## Third extension, 31 December 2026, written after P1 to P7 and before this was computed for any group but one

**Idea.** The passage has two ends. At the lowest stress the steel is slow, which one slow test says. At its tensile strength the obstacles hold nothing, so it should creep like iron without obstacles. The law of pure γ-iron is known:
n = 4.5 and A = 4.3 · 10⁵ in Table 8.1 of Frost and Ashby. The exponent of the steel is then the slope between the two ends, and no exponent of a steel is put in. For Type 304 at 593 °C and 69 MPa this was worked out by hand
before the rule was written, and gave about 9.3, where the mean law of the casts has 9.70.

- **P8.** For each group of Type 316 in the database, and for each cast of Type 304 with a slow test: the straight line in ln R against ln σ from the test at the lowest stress to the rate of γ-iron at the tensile
  strength of that temperature (ORNL-5285, equations 17 and 19, for the steel as received). It predicts the rate at the highest stress. Groups count if the highest stress is at least 1.25 times the lowest. The
  prediction passes if the median of |log₁₀(predicted/measured)| is below 0.5, as in P2, and below that of the line with n = 10 from the same slow test.

## Fourth amendment, 31 December 2026, after an independent review of P1 to P8

**No extrapolation.** No conclusion may use a value outside the range in which it was measured, in stress, temperature or exponent. The consequences for the rules above:

- **P2 is withdrawn.** It carries tests at 207 and 241 MPa on to 69 to 117 MPa. All three laws had failed it.
- **P3, first part, is withdrawn.** The measured exponents lie between 7.5 and 10.7, and the rule reads Q at n = 3. The second part stays.
- **P8 is withdrawn.** It uses the creep law of γ-iron below the temperatures and above the stresses at which it was measured. It had failed.
- **P3, P6 and P7 use only pairs of temperatures whose stress ranges overlap,** and evaluate n and Q inside the overlap. The pair 649 and 760 °C of heat HEDL2990 has a gap of 131 to 152 MPa and is left out. This was allowed by the
  program and not by the rule. Groups without a named heat are left out as well, because P1 to P8 ask for one heat.
- **The activation energy of the 20 casts of Type 304 is withdrawn.** No two temperatures share a stress.
- **P4 is also counted with one vote for each source.** P5 is also given without the ranges with n below 3.
- **θ between two ranges** is evaluated where the two laws meet, or taken from a measured transition stress.

**What is added. These are descriptions and not tests, because the data had been seen.**

- The mean exponent of Type 304 in three intervals of stress that are each bounded by measured rates: 69 to 117, 117 to 207 and 207 to 241 MPa.
- For each pair: the activation energy that diffusion would need if every strength followed the modulus and heat did not help, Q − θ_μ (n − 3). It is compared with the measured energies of diffusion.
- The sizes that P1 asks for, which the first version did not report.

## Fifth amendment, after the third review: P9, a test without an activation energy of diffusion

**State of knowledge.** The third review showed that the θ of Type 316H in the first evaluation rests on Q_D = 280 kJ/mol. A strength proportional to the modulus with a rate-controlling process of about 460 kJ/mol describes the same values. The following theorem needs no Q_D: at one temperature, between two stresses, Q₂ − Q₁ = θ (n₂ − n₁) for one strength, and Q₂ − Q₁ ≤ θ (n₂ − n₁) for thermally activated bypass.

The minimum creep rates of one heat of Grade 91 pipe (NIMS heat MGQ) were read from Fig. 15(c) of K. Kimura et al., Sci. Technol. Adv. Mater. Meth. 5 (2025). The evaluation of the 33 tests at 550 to 650 °C with one curve and free Q_D gave θ = 21 kJ/mol, with a 95 % range of 13 to 26, against θ_μ = 5.8 kJ/mol. This result had been seen before the rule below was written. It is exploratory.

**P9.** The rule is applied to tests that have not been evaluated: the filled markers in Fig. 15(a), tubes, at 575, 625 and 675 °C, and in Fig. 15(b), plates, at 575 and 625 °C. Only filled markers are read, because they are separated from the grid lines reliably. The tests at 500 °C have no stress in common with those at 575 °C and are left out.

- Fit: ln R = c − Q₀/(R_g T) + Φ(ln σ − ln s(T)), with Φ a polynomial of the third degree and s(T) of constant θ. c, Q₀, Φ and θ are free.
- P9 passes if the lower limit of the 95 % range of θ is above θ_μ in both product forms. It fails if θ_μ is inside the range in both. Otherwise it is undecided.
- The products consist of several heats that the figure does not distinguish. Their scatter is part of the error.

**Correction of the state of knowledge, added after the evaluation.** The statement above that the tests of tubes and plates had not been evaluated is incomplete. The individual tests had not been read. Values of θ of 43 and 39 kJ/mol had been calculated before from the fits of the source to the same tests and stood in Table 7 of record.md at that time. P9 is therefore not a blind test.

The bypass and the strength that decreases with the duration of the test, descriptions (iv) and (v) of record.md, were formulated after the data had been seen.

## Sixth amendment: P10, changes of stress and temperature during a test of Grade 91

**State of knowledge.** Written before the literature was searched for such tests. No rate after a change of stress or temperature had been read. Known were Tables 1 to 3 of record.md: in description (v), n₀ is 17, 12 and 11 and Q₀ is 779, 819 and 669 kJ/mol for pipe, tubes and plates. It was also known in general that in pure metals the exponent after a rapid change of stress is often higher than that of the minimum creep rate.

**Theory.** In the classes (a) to (d) of Theorem 7 the strengths depend on temperature only, so that R is a function of σ and T alone. The creep rate after a change is then that of a test carried out at the new stress and temperature from the start. Let n_i be the exponent and Q_i the activation energy from the rates immediately before and after a small rapid change, and n_m and Q_m those of the minimum creep rate at the same stress and temperature.

- Classes (a) to (d): n_i = n_m and Q_i = Q_m.
- Class (e): n_i = n₀ = (1 + βη) n_m, so that n_i > n_m where the strength decreases with the duration, and Q_i = Q₀.
- A strength that depends on the stress through the dislocation substructure also gives n_i ≠ n_m. It is not one of the classes (a) to (e). A difference between n_i and n_m therefore excludes (a) to (d) and does not prove (e).
- Class (e) is supported against a substructure that depends on stress only if the rate at constant stress and temperature also depends on the duration of a previous exposure without stress or at a lower stress.

**P10.** Only rates measured on Grade 91 or on another tempered martensitic steel with 9 to 12 % Cr are used. Results for other steels than Grade 91 are reported separately. n_i and n_m are compared only at a stress and a temperature inside the ranges of both measurements.

- P10a: the classes (a) to (d) are excluded for a data set if n_i differs from n_m by more than two standard errors of the difference, or, where the source gives no errors, if the two differ by a factor above 1.5 at every stress compared. They are supported if the difference is below this limit at every stress.
- P10b: if Q_i is available at two stresses, class (e) with a strength proportional to the modulus requires ΔQ_i/Δn_i = θ_μ within two standard errors.
- P10c: if rates after a previous exposure at the same temperature are available, class (e) requires a higher rate after a longer exposure at the same stress and temperature.
- Each data set that is found is listed, also if it is not used, with the reason.

## Seventh amendment: P11, creep rate after a previous exposure

**State of knowledge.** Written before the creep rate of an aged tempered martensitic steel was read. By then the following had been read: the curves of creep rate against time of the cyclic tests of Sawada et al. (2025) at 600 °C, and Figs. 3 and 5 to 9 of Hayakawa et al. (2003), with an internal stress ratio of 0.83 to 0.96 from small increments of stress. The result of P10a for Hayakawa et al. is therefore not a blind test. It was known in general that long exposure reduces the strength of these steels.

**Theory.** In description (v) the strength depends on the exposure. The duration of a test is C/R, where C is the product of the minimum creep rate and the time to the minimum. A previous exposure of duration t_a at T_a without stress adds to it, so that the rate R_a of the exposed steel satisfies

ln R_a = ln R₀(σ, T) + b ln[1 + K exp(−Q_c/(R_g T))/R_a + (K t_a/C) exp(−Q_c/(R_g T_a))].

All constants except C are those of the fits of Table 1. C = 0.65 % is the product for the test of heat MGQ at 600 °C and 120 MPa (Sawada et al., Fig. 5). The range considered is half of this value to 2.3 %, the product with the time to rupture of the same test.

**Predicted ratio R_a/R, test at 600 °C, exposure of 10,000 h at 650 °C** (C = 0.65 %; in brackets C = 2.3 %):

| σ, MPa | pipe | tubes | plates |
|---|---|---|---|
| 80 | 7.7 (1.9) | 2.6 (1.3) | 2.2 (1.2) |
| 100 | 63 (9.4) | 8.8 (2.0) | 4.7 (1.5) |
| 120 | 280 (41) | 21 (3.6) | 7.4 (1.9) |
| 160 | 660 (96) | 33 (5.2) | 8.7 (2.2) |

- Classes (a) to (d): R_a/R = 1 at all stresses.
- Description (v): R_a/R increases with the stress towards a constant, and the exponent of the exposed steel is close to n₀.

**P11.** Only minimum creep rates of the same heat with and without exposure are used, with the test temperature and the stress inside the ranges of the fits.
- Classes (a) to (d) are excluded if R_a/R exceeds 1.5 at every stress from 120 MPa.
- Description (v) with the constants of a product is excluded for that product if R_a/R from 120 MPa is below the value for C = 2.3 %.
- For another exposure, the values are calculated with the same program before the rates are compared.

## Eighth amendment: evaluation after the data had been read

**Correction of the seventh amendment.** Criterion P10a was committed before Hayakawa et al. (2003) was found and opened. It is therefore a criterion written in advance. Chosen after the values had been read were the geometric mean of n_i over all strains of a specimen, the use of the lowest recovered creep rate for n_m, and the error of n_m from the scatter of description (v) for tubes.

**Additions that were not written in advance.**

- The limit C = 2.3 % of P11 is too low for the heats of ORNL-6303, where the product of the minimum creep rate and the time to rupture is 3.0 to 6.4 %. Description (v) is therefore also evaluated with C as a free constant.
- P11 considers stresses from 120 MPa only. The ratios at 649 °C and 76 to 103 MPa are evaluated in addition.
- The bound of Theorem 13 (c) was derived after the rates had been read.
- For 193 MPa no rate without exposure is available. The reference is the specimen exposed at 482 °C, because this exposure had no effect at 159 MPa.

## Ninth amendment: corrections after the fifth review

- The sixth amendment states that the classes (a) to (d) require n_i = n_m. This is wrong. They are laws of the minimum creep rate and do not determine the rate after a change of stress. P10a therefore tests a microstructure that is the same at all stresses.
- The seventh amendment states R_a/R = 1 for the classes (a) to (d). This holds if the exposure does not change the strength, which is part of the assumption of a strength that depends on temperature only.
- The statement n_i = n₀ of class (e) requires that the factor σ^k responds without delay.
