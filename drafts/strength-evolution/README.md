# Stress relaxation and the change of microstructure during creep of 9 to 12 % Cr steels

**Status: draft under correction.** The theorems are proved in Lean 4. Two independent reviewers found
errors in the evaluation, and the text below and the page do not contain the corrections yet. Not to be
relied on are: the conclusion on the activation energy Q_r along relaxation curves, the verdict on criterion
P14 for Grade 91 steel, the statement that the error of the stress is small, and the factor of 1.8 to 3.3
between n_i and the exponent of the minimum creep rate, which uses interrupted tests. The condition that
the exponent does not decrease with stress is missing where one state variable is excluded. The programs
and the data files are ahead of the text.

## Abstract

Martensitic steels with 9 to 12 % Cr in high-temperature steam service are assessed with creep equations that are fitted to minimum creep rates. The exponent of the minimum creep rate contains the effect of stress at constant microstructure and the effect of stress on the microstructure. This work separates the two with stress relaxation tests. It combines relations that are proved in Lean 4 with published tests, and uses no stress or temperature outside the measured ranges.

1. **Relation for relaxation.** For any number of microstructural variables and any law for their change, the exponent along a relaxation curve is n_r = n_i − (Zσ/E)(d ln R/dε)_c. n_i is the exponent at constant microstructure, Z the elastic follow-up factor, and the last term the slope that a creep test at constant stress would have in the same state.
2. **Method of equal state.** If one variable describes the microstructure, a relaxation test and a creep test with the same temperature, stress and creep rate are in the same state. n_i then follows from the two tests without a change of stress.
3. **P92 pipe at 650 °C.** At 60 and 80 MPa this method gives n_i = 9.7 to 10.2, and 7.6 to 13.7 if the evaluation is varied. The exponent of the minimum creep rate at these stresses is 3.1 to 5.8. Under the condition of one variable, the microstructure at the minimum creep rate therefore depends on the stress, and its effect opposes that of the stress.
4. **Grade 91 at 550 °C.** Two relaxation tests reach the same stress and nearly the same rate at 72 MPa with exponents that differ by a factor of about three. One state variable, with any law for its change, does not describe both.
5. **Activation energy.** At equal stress and equal total strain, relaxation tests on three Grade 91 products give 498 to 826 kJ/mol between 500 and 600 °C. These values exceed the activation energy of self-diffusion and that of a strength proportional to the elastic modulus.

The law by which the microstructure changes is not identified. It needs at least two variables.

| File | Content |
|---|---|
| [`StrengthEvolution.lean`](StrengthEvolution.lean) | Theorems 1 to 10 with examples |
| [`evaluate.py`](evaluate.py) | all tables and the numbers between the marks in this text |
| [`data/`](data) | values read from the figures of the sources |
| [`plan.md`](plan.md) | criteria P12 to P15 with the order in which criteria and data were written and read |

## Definitions

**State.** All quantities of the microstructure on which the creep rate depends besides the stress and the temperature, for example dislocation densities, the subgrain size, and the sizes and spacings of particles. Their number is not assumed.

**Characteristic strength.** A property of the state that has the dimension of stress and enters the equation of the creep rate only through the ratio of the applied stress to this property. An increase of the strength does not increase the creep rate. Examples are the stress at which a dislocation passes a row of particles without thermal activation and the stress at which it separates from its solute atmosphere. The elastic modulus, the yield strength and the tensile strength are not meant.

**Characteristic length.** A dimension of the microstructure that enters the equation of the creep rate and is not determined by the applied stress, such as the spacing of particles. A length l is equivalent to the strength μb/l, where μ is the shear modulus and b the Burgers vector.

**Exponents and activation energies.** R is the creep rate, and for relaxation the rate of inelastic strain.

- n_i = ∂ ln R/∂ ln σ and Q_i = R_g T² ∂ ln R/∂T at constant state.
- n_m is the exponent of the minimum creep rate. The state at the minimum differs from stress to stress.
- n_r is the slope of ln R against ln σ along one relaxation curve. Q_r is the activation energy from two relaxation tests at the same stress.

## Theoretical results

**Theorem 1 (equation of state).** Let ln R = f(ln σ, T, X), where f is differentiable and X is the state, a vector of any dimension, and let the rate of change of X depend on σ, T and X only. In every test, at every moment,

  d ln R/dt = n_i d ln σ/dt + Q_i/(R_g T²) dT/dt + (d ln R/dt)_c ,

where (d ln R/dt)_c is the rate of change of ln R in a creep test at the same stress and temperature, at the moment at which it has the same state.

**Theorem 2 (relaxation).** At constant temperature and constant total strain, with Young's modulus E,

  n_r = n_i − (σ/E)(d ln R/dε)_c .

With elastic follow-up, E is replaced by the stiffness −dσ/dε of the test, which is E/Z. While the creep curve hardens, n_r exceeds n_i. Where it softens, n_r is smaller than n_i.

**Theorem 3 (constant creep rate).** In a test at constant creep rate and temperature, n_i d ln σ/dε = −(d ln R/dε)_c.

**Theorem 4 (one state variable).** At constant stress and temperature, a state of one variable with any law X′ = h(X) changes in one direction only. If the creep rate is a monotonic function of X, it has no minimum with higher values before and after.

**Theorem 5 (increase without loss of strength).** Let the exponent in the true stress be at most N at the strength before the increase, and let a higher strength not increase the rate. If the strength has not decreased, ln R has increased by at most N times the increase of ln σ.

**Theorem 6 (common factor).** If all rates of change are proportional to one factor D, creep curves with different D coincide as functions of D t, and the product of creep rate and time is the same function of D t.

**Theorem 7 (strength of the initial state).** If R = D σ^k F(σ/S₀) has the exponent n, a small relative decrease of the initial strength S₀ increases ln R by (n − k) times this decrease.

**Theorem 8 (equal state).** Let the state have one variable, and let different states have different creep rates at the same stress and temperature. If a relaxation test and a creep test have the same temperature, the same stress and the same creep rate, they are in the same state, and

  n_i = n_r + (σ/E)(d ln R/dε)_c

with the measured slope of the creep curve at this moment. If the creep rate is stationary there, n_i = n_r.

**Theorem 9 (two relaxation tests).** Under the conditions of Theorem 8, two relaxation tests with the same temperature and stiffness that reach the same stress and the same creep rate have the same n_r there. Different values of n_r at such a point exclude one state variable.

**Theorem 10 (two temperatures).** Let two relaxation tests at different temperatures pass one stress in the same state, and let the change of the state per inelastic strain depend on the stress and the state but not on the temperature. At every lower stress at which both have the same inelastic strain since then, they have the same state, and Q_r is the mean value of Q_i between the two temperatures.

The stresses of a relaxation test and its inelastic strain are related by the elastic modulus, which decreases by about 4 % between 500 and 550 °C. Theorem 10 is exact only for equal moduli.

## Data and evaluation

| Source | Material | Relaxation tests | Creep tests of the same material |
|---|---|---|---|
| [1] Khayatzadeh et al. 2017 | P92 pipe | four at 650 °C with elastic follow-up, 83 to 133 MPa initial stress, up to 770 h | six at 650 °C, 40 to 170 MPa |
| [2] JAEA 2007 | Mod. 9Cr-1Mo | three at 500 °C and four at 550 °C, up to 2,000 h | not given |
| [3] Guguloth et al. 2014 | P91 plate, 12 mm | 550, 600 and 625 °C at 1.8 % strain, 20 h | eleven at 550 to 625 °C; two creep curves |
| [4] Holmström et al. 2017 | P91 plate | 550 and 600 °C at 0.25 and 0.35 %, 72 h, one after cyclic loading | not given |

All values were read from the vector graphics of the figures, except for the minimum creep rates of [1], which are tabulated. The plotted points of [1] and [2] were obtained in this way, and in [3] the middle of the drawn line. The first 5 % of the decrease of stress is not used.

**Local values.** n_r at a stress is obtained from dσ/dt = −a σ^n, fitted to σ(t) within a factor of 1.3 of this stress (1.2 in Table 5, 1.35 in Table 6). At least five points are required. The creep rate is the rate of decrease of the stress divided by the stiffness. For EFU-3 and EFU-4 the stiffness is the measured slope of stress against creep strain. For EFU-1 and EFU-2 it is E/Z with the mean E of these two tests. The slope of a creep curve is obtained from a function a t^m + b t + c fitted to the measured strain, and again from a polynomial through the neighbouring points.

## P92 pipe at 650 °C

**Table 1. Minimum creep rates of [1].** The tests below 120 MPa were interrupted without tertiary creep, so that their values are the lowest rates reached and not necessarily minimum values.

<!-- minimum -->
| Stress, MPa | Minimum creep rate, 1/h | Exponent to the next stress |
|---|---|---|
| 40 | 3.4·10^-7 | 3.1 |
| 60 | 1.2·10^-6 | 3.7 |
| 80 | 3.5·10^-6 | 5.8 |
| 100 | 1.3·10^-5 | 5.9 |
| 120 | 3.7·10^-5 | 15.4 |
| 170 | 8.0·10^-3 | - |
<!-- end of minimum -->

**Table 2. Method of equal state (Theorem 8).** An intersection is used if the creep curve has at least five points at shorter and longer times and n_i is determined.

<!-- states -->
| Stress, MPa | Relaxation test | n_r | Creep rate, 1/h | Relative to the minimum | Time in the relaxation test and in the creep test, h | d ln R/dε of the creep curve | n_i | Used |
|---|---|---|---|---|---|---|---|---|
| 120 | EFU-1 | 13.4 ± 1.0 | 2.1·10^-3 | 58 | 0.05, 0.31 | -983 or -986 | 11.6 ± 1.0 | no, 1 point of the creep curve at shorter times |
| 100 | EFU-1 | 14.5 ± 0.4 | 1.6·10^-4 | 13 | 0.57, - | - | - | no, rate outside the creep curve |
| 100 | EFU-2 | 13.7 ± 0.5 | 1.7·10^-3 | 133 | 0.043, - | - | - | no, rate outside the creep curve |
| 80 | EFU-1 | 10.9 ± 0.4 | 8.0·10^-6 | 2.3 | 14, 101 | -619 or -610 | 10.2 ± 0.4 | yes |
| 80 | EFU-2 | 14.1 ± 0.9 | 7.9·10^-5 | 23 | 0.81, - | - | - | no, rate outside the creep curve |
| 80 | EFU-3 | 20.5 ± 0.8 | 1.1·10^-3 | 302 | 0.091, - | - | - | no, rate outside the creep curve |
| 60 | EFU-1 | 7.0 ± 0.2 | 7.6·10^-7 | 0.63 | 153, - | - | - | no, rate outside the creep curve |
| 60 | EFU-2 | 10.4 ± 0.3 | 3.1·10^-6 | 2.6 | 16, 122 | -1242 or -1142 | 9.7 ± 0.3 | yes |
| 60 | EFU-3 | 12.3 ± 0.4 | 6.3·10^-6 | 5.3 | 12, 35 | -2969 or -2033 | 10.2 ± 0.7 | yes |
| 60 | EFU-4 | 11.5 ± 0.2 | 5.5·10^-4 | 462 | 0.097, - | - | - | no, rate outside the creep curve |
| 40 | EFU-2 | 6.5 ± 0.6 | 1.4·10^-7 | 0.42 | 388, - | - | - | no, rate outside the creep curve |
| 40 | EFU-4 | 6.3 ± 1.4 | 1.1·10^-5 | 33 | 5.2, 2.3 | -19087 or 127038 | 24.9 ± 35.7 | no, not determined |
<!-- end of states -->

<!-- ranges -->
The errors in the table contain the scatter of the points only. If the local values are formed from points within a factor of 1.1 to 1.5 of the stress, and the creep rate is varied by factors of 0.65 and 1.5, n_i is: EFU-1 at 80 MPa, 9.0 to 12.1; EFU-2 at 60 MPa, 8.1 to 13.7; EFU-3 at 60 MPa, 7.6 to 13.3.
<!-- end of ranges -->

**Table 3. Creep rate in the relaxation tests, divided by that of the creep test at the same stress,** at the same creep strain (strain hardening), at the same time (time hardening), and at the minimum.

<!-- laws -->
| Stress, MPa | Relaxation test | Time, h | Creep strain, % | at the same strain | at the same time | at the minimum creep rate |
|---|---|---|---|---|---|---|
| 120 | EFU-1 | 0.05 | 0.021 | - | - | 58 |
| 100 | EFU-1 | 0.57 | 0.050 | - | - | 13 |
| 100 | EFU-2 | 0.043 | 0.022 | - | - | 133 |
| 80 | EFU-1 | 14 | 0.079 | 0.24 | 0.35 | 2.3 |
| 80 | EFU-2 | 0.81 | 0.040 | - | - | 23 |
| 80 | EFU-3 | 0.091 | 0.028 | - | - | 302 |
| 60 | EFU-1 | 153 | 0.108 | 0.24 | 0.27 | 0.63 |
| 60 | EFU-2 | 16 | 0.059 | 0.28 | 0.28 | 2.6 |
| 60 | EFU-3 | 12 | 0.057 | 0.53 | 0.46 | 5.3 |
| 60 | EFU-4 | 0.097 | 0.020 | - | - | 462 |
| 40 | EFU-2 | 388 | 0.077 | 0.17 | 0.16 | 0.42 |
| 40 | EFU-4 | 5.2 | 0.037 | 5.79 | 1.49 | 33 |
<!-- end of laws -->

**Result.**

- **Exponent at constant microstructure.** Under the condition of one state variable, n_i is about 10 at 60 and 80 MPa. Two relaxation tests with n_r of 10.4 and 12.3 give the same n_i at 60 MPa within the error.
- **Dependence of the microstructure on the stress.** n_i exceeds the exponent of the minimum creep rate by a factor of 1.8 to 3.3, and is larger than it in every variant of the evaluation. At the minimum creep rate the microstructure is therefore different at different stresses, and its effect opposes that of the stress. This agrees with the increments of stress on a T91 tube in the draft [`stress-exponent`](../stress-exponent/README.md), which is a different steel and method.
- **Delay.** In EFU-1 at 60 MPa and EFU-2 at 40 MPa the creep rate is below the minimum creep rate at the same stress. The microstructure formed at the higher stresses is more resistant to creep than that formed at constant lower stress, and has not adapted to the lower stress after 153 h and 388 h.
- **Creep strain or time as the state.** At 40 to 80 MPa the creep rate after a decrease of stress differs from that at constant stress with the same creep strain or time. The ratios are 0.16 to 0.53, except for EFU-4 at 40 MPa. At this point the strain of the creep test at 40 MPa is not resolved, and the ratios are not reliable. Neither quantity alone is the state.

## Grade 91 steel, 500 to 625 °C

**Table 4. Exponent n_r of the relaxation tests.**

<!-- grade 91 -->
| Test | T, °C | Strain, % | Range used, MPa | Duration, h | n_r at the stress in brackets, MPa |
|---|---|---|---|---|---|
| JAEA [2] | 500 | 0.15 | 218 to 164 | 200 | 14.2 ± 2.2 (202), 14.2 ± 2.2 (188), 14.2 ± 2.2 (175) |
| JAEA [2] | 500 | 0.2 | 238 to 153 | 2,000 | 20.5 ± 0.4 (221), 19.5 ± 0.4 (190), 18.2 ± 0.8 (164) |
| JAEA [2] | 500 | 0.3 | 264 to 198 | 200 | 14.3 ± 1.0 (245), 14.3 ± 1.0 (228), 14.3 ± 1.0 (212) |
| JAEA [2] | 550 | 0.1 | 114 to 67 | 1,549 | 17.5 ± 1.1 (106), 15.3 ± 0.2 (87), 16.0 ± 0.2 (72) |
| JAEA [2] | 550 | 0.2 | 180 to 69 | 2,000 | 9.2 ± 1.9 (167), 9.2 ± 0.9 (111), 5.4 ± 0.3 (74) |
| JAEA [2] | 550 | 0.3 | 192 to 119 | 152 | 17.6 ± 1.3 (178), 15.5 ± 0.4 (151), 13.8 ± 1.0 (128) |
| JAEA [2] | 550 | 0.4535 | 209 to 106 | 200 | 10.3 ± 0.2 (194), 10.5 ± 0.1 (148), 11.6 ± 0.4 (113) |
| NML [3] | 550 | 1.8 | 153 to 108 | 20 | 12.2 ± 0.3 (143), 11.2 ± 0.4 (128), 11.3 ± 0.5 (115) |
| NML [3] | 600 | 1.8 | 110 to 71 | 20 | 12.6 ± 0.6 (102), 10.6 ± 0.5 (88), 9.4 ± 1.0 (76) |
| NML [3] | 625 | 1.8 | 70 to 48 | 20 | 17.8 ± 0.8 (66), 14.2 ± 0.9 (58), 12.5 ± 1.6 (51) |
| JRC a [4] | 550 | 0.35 | 146 to 107 | 72 | 16.4 ± 2.8 (136), 16.4 ± 2.8 (125), 16.4 ± 2.8 (114) |
| JRC b [4] | 550 | 0.35 | 148 to 117 | 72 | - |
| JRC a [4] | 600 | 0.35 | 99 to 65 | 72 | 5.4 ± 0.6 (80) |
| JRC b [4] | 600 | 0.35 | 111 to 80 | 72 | - |
| JRC a [4] | 600 | 0.25 | 100 to 77 | 72 | - |
| JRC b [4] | 600 | 0.25 | 108 to 80 | 72 | 14.4 ± 2.5 (100), 14.4 ± 2.5 (93), 14.4 ± 2.5 (86) |
| JRC cyclic [4] | 550 | 0.35 | 110 to 84 | 72 | - |
<!-- end of grade 91 -->

**Table 5. Two relaxation tests at 550 °C with total strains of 0.1 and 0.2 %** and initial stresses of 133 and 245 MPa [2].

<!-- crossing -->
| Stress, MPa | Time, h | Ratio of the rates, 0.2 % to 0.1 % | n_r, 0.1 % | n_r, 0.2 % | Difference in standard errors |
|---|---|---|---|---|---|
| 84 | 54 and 770 | 0.17 | 15.1 ± 0.4 | 4.4 ± 0.2 | 22 |
| 80 | 100 and 976 | 0.29 | 16.0 ± 0.3 | 5.4 ± 0.3 | 27 |
| 76 | 220 and 1,243 | 0.48 | 16.7 ± 0.3 | 5.4 ± 0.6 | 18 |
| 72 | 439 and 1,564 | 0.88 | 17.3 ± 0.4 | 5.4 ± 0.6 | 17 |
| 70 | 880 and 1,806 | 1.15 | 17.2 ± 0.5 | 6.8 ± 1.3 | 7 |
<!-- end of crossing -->

<!-- steady -->
At 72 MPa, with points within a factor of 1.15 to 1.5 of the stress, n_r is 16.0 to 17.3 in the test at 0.1 % and 4.8 to 6.8 in that at 0.2 %, and the ratio of the rates is 0.86 to 0.91.
<!-- end of steady -->
<!-- faster -->
At 72 MPa the two rates differ by 12 %. If n_i is the same in both states, Theorem 2 gives a difference of (d ln R/dt)_c of 1.7·10⁻³ per hour: at constant stress, the creep rate of the specimen with 0.2 % would increase relative to that of the other by a factor of e in about 580 h.
<!-- end of faster -->

**Result.** By Theorem 9 one state variable is not sufficient for these two tests, if both specimens had the same initial microstructure. This holds for any law of the change, including hardening and recovery of a single dislocation density. Theorem 4 leads to the same conclusion for every creep curve at constant true stress with a minimum. The method of equal state has the condition of one variable. Its results for P92 refer to less than 130 h, and the crossing in Grade 91 occurs after 400 h or more. It is not shown that the condition is satisfied in P92.

**Table 6. Activation energy Q_r of the rate of inelastic strain** from relaxation tests at the same total strain and stress. The error contains a deviation of 3 K of each test, as given in [3], taken as one standard error.

<!-- energies -->
| Source | Total strain, % | Temperatures, °C | Stress, MPa | Q_r, kJ/mol | n_r at the two temperatures |
|---|---|---|---|---|---|
| [2] | 0.2 | 500 and 550 | 184 | 699 ± 79 | 19.5 ± 0.3, 10.7 ± 3.2 |
| [2] | 0.2 | 500 and 550 | 158 | 826 ± 73 | 18.2 ± 0.8, 11.9 ± 1.4 |
| [4] | 0.35 | 550 and 600 | 110 | 579 ± 71 | 16.4 ± 2.8, 16.6 ± 2.3 |
| [4] | 0.35 | 550 and 600 | 121 | 619 ± 73 | 21.4 ± 3.7, 16.9 ± 2.3 |
| [3] | 1.8 | 550 and 600 | 112 | 498 ± 43 | 11.3 ± 0.5, 12.2 ± 0.3 |
| [3] | 1.8 | 600 and 625 | 74 | 1296 ± 225 | 9.5 ± 1.0, 15.0 ± 0.7 |
<!-- end of energies -->

At equal stress and equal total strain, the inelastic strain is equal apart from the change of the modulus. If the state depends on the inelastic strain only, Q_r is equal to Q_i.

<!-- limit -->
For comparison, let the strength be proportional to the modulus, with θ of at most 6.3 kJ/mol, and let the creep rate be proportional to the coefficient of self-diffusion of ferrite with 251 kJ/mol and to σ³ F(σ/s). Then Q = Q_D + θ(n − 3). With the largest n_r of Table 6, this is 367 kJ/mol. The lowest value of Table 6, 498 ± 43 kJ/mol, is higher by 3.0 standard errors.
<!-- end of limit -->

If Q_r is equal to Q_i, either the strength at constant microstructure decreases more rapidly with temperature than the modulus, or the process that controls the creep rate has a higher activation energy than self-diffusion. The data do not separate the two. The values of the pairs at 600 and 625 °C and at 550 and 600 °C of [3] differ by more than their errors, so that the scatter between tests exceeds the error given.

**Minimum creep rate and time to rupture.** <!-- common -->
For the 11 creep tests of [3], the exponent and the activation energy at equal stress are 9.9 ± 1.6 and 597 ± 95 kJ/mol for the minimum creep rate, and 9.5 ± 2.0 and 537 ± 121 kJ/mol for the reciprocal of the time to rupture. The difference of the activation energies, from the product of the two quantities, is 60 ± 51 kJ/mol.
<!-- end of common -->

## Criteria

The criteria P12 to P14 were committed before relaxation tests were searched for. P15 was committed after the tests on P92 had been evaluated and before the sources [2] to [4] were read.

**Table 7. Criteria P12 to P15.**

<!-- criteria -->
| Rule | Criterion | Result | Verdict |
|---|---|---|---|
| **P12a** | P92 below 120 MPa, where the exponent of the minimum creep rate is below 8: n_r ≥ 10, or a creep curve with an increasing rate | n_r is 6.3 to 20.5 while the rate is above the minimum creep rate, and 6.5 to 7.0 below it | n_r differs from the exponent of the minimum creep rate, 3.1 to 5.9, at every stress. n_r ≥ 10 is satisfied except for EFU-4 at 40 MPa as long as the rate exceeds the minimum. Below it the slope of the creep curve is not measured |
| **P12b** | No trend of n_r with stress | Decrease in P92 and in the test at 550 °C and 0.2 % | not satisfied |
| **P13** | Description (v) requires Q_i of 669 to 819 kJ/mol, and is excluded by a value more than two standard errors below 669 | 699 ± 79, 826 ± 73, 579 ± 71, 619 ± 73, 498 ± 43, 1296 ± 225 kJ/mol | 1 of 6 values is below the limit. No uniform result |
| **P14** | A common factor of all rates is excluded if the activation energies of minimum creep rate and time to rupture differ by more than two standard errors | see the text above | not excluded |
| **P15a** | n_i from 8 to 16 | 10.2, 9.7, 10.2 in P92, and 7.6 to 13.7 if the evaluation is varied | satisfied, not a blind test. No further steel with suitable tests was found |
| **P15b** | Same n_i at the same stress from different relaxation tests | The values at 60 MPa differ by 0.6 standard errors | satisfied in P92 |
| **P15b**, Grade 91 at 550 °C | Theorem 9 | At 72 MPa the exponents differ by 17 standard errors at nearly equal rates | one state variable is not sufficient |
<!-- end of criteria -->

The crossing of two relaxation curves (Theorem 9) was not part of the criteria. It was examined after the curves of [2] had been seen.

## Significance for assessment

- **Relaxation of residual and secondary stresses.** In the P92 pipe at 650 °C and 40 to 80 MPa, strain hardening and time hardening with the creep curves at constant load overestimate the creep rate during relaxation by factors of 1.9 to 6, except for the unreliable point named above. The stress after relaxation is then underestimated, which is not conservative for the remaining stress. Since the rate depends on the stress with an exponent of about 10, the error of the stress is small: a factor of 4 in the rate corresponds to about 15 % in stress. The authors of [1] found good agreement of strain hardening with the early relaxation, and better agreement than with time hardening except at low stress.
- **Equations for the minimum creep rate.** An equation fitted to minimum creep rates describes the adapted microstructure. In the cases of Table 2 it does not describe the effect of a change of stress during the first 130 h.
- **Missing tests.** Creep tests and relaxation tests on one heat, at two temperatures or more, with creep strain resolved during the first hours. A relaxation test that is followed by creep at the constant final stress would measure (d ln R/dε)_c directly, and n_i would follow from Theorem 2 without the condition of one variable.

## Limitations

- **One pipe.** The values of n_i are from one P92 pipe, one temperature, and three intersections of three relaxation tests with two creep curves.
- **Multiaxiality and load.** All tests are uniaxial. The creep tests were made at constant load. At strains below 2 % the difference of true and nominal stress is neglected.
- **Anelastic strain.** The rate of decrease of stress contains anelastic strain. It is not separated. In relaxation, its effect is largest at short times.
- **Readings.** The values were read from figures. The creep rate of EFU-3 from the stress is higher by a factor of up to 1.5 than the rate plotted in Fig. 3b of [1]. This is included in the range of n_i.
- **Identity of the specimens.** For [2] neither the heat nor the scatter between specimens is given. The conclusion from Table 5 requires that both specimens had the same initial microstructure and that the recorded stress did not drift.
- **Pairs of [4].** At each temperature and strain two tests are plotted with the same symbol. The higher and the lower values were assigned to one test each.
- **Not examined.** Which quantities of the microstructure form the two or more variables, and the value of n_i, which is measured and not derived.

## Relation to published work

- **Known.** Theorem 2 for a state that hardens with strain is the correction of relaxation tests for work hardening [6]. Hart [5] formulated the conditions for one state variable and used relaxation curves as curves of constant state. Blum [7] states that activation volumes from relaxation refer to glide in a given structure, and those from changes of rate to the quasi-stationary state. Guguloth et al. [3] found that n and Q from relaxation differ from those of the minimum creep rate in P91 and attribute this to the microstructure. Khayatzadeh et al. [1] found that average creep rates do not describe relaxation in P92.
- **Not found in the literature searched.** Theorem 1 as a relation for any number of variables that includes recovery, elastic follow-up and temperature; the determination of n_i from the intersection of a relaxation and a creep test; its values for P92; the crossing of relaxation curves as a test of one state variable for Grade 91; and the comparison of Q_r at equal stress and total strain with θ. The search covered open sources, and the full texts of [6] and [7] were not accessible.

**Data found and not used.** Creep-fatigue tests on Grade 91 with hold times of ORNL and JRC: the stress is given for short holds or in normalised form. Relaxation at 0.8 % of [3]: only the fitted constants are given. P92 after thermal exposure, and P91 at 400 to 600 °C (Nottingham): the full text was not accessible. Relaxation of 2.25Cr-1Mo steels: outside the range of 9 to 12 % Cr.

## Sources

1. S. Khayatzadeh, D.W.J. Tanner, C.E. Truman, P.E.J. Flewitt, D.J. Smith: Creep deformation and stress relaxation of a martensitic P92 steel at 650 °C. Engineering Fracture Mechanics, 2017. [Accepted manuscript](https://strathprints.strath.ac.uk/60381/).
2. Japan Atomic Energy Agency: A report on Task 5 submitted to ASME ST-LLC, DOE/ASME Generation IV Materials Project, 2007, Figs. 2.3.1 to 2.3.7. [OSTI 974282](https://www.osti.gov/servlets/purl/974282).
3. K. Guguloth, J. Swaminathan, R.N. Ghosh: Creep life prediction of P91 steel from stress relaxation tests. ECCC Conference, Rome, 2014. [NML](https://eprints.nmlindia.org/id/eprint/7439/).
4. S. Holmström et al.: Engineering models for softening and relaxation of Gr. 91 steel in creep-fatigue conditions. International Journal of Structural Integrity 8 (2017) 670. [Manuscript](http://www.fp7-matisse.eu/doc/Holmstrom_etal_IJSI_02_2017_0010_V1.pdf).
5. E.W. Hart: A phenomenological theory for plastic deformation of polycrystalline metals. Acta Metallurgica 18 (1970) 599.
6. A work hardening correction of stress relaxation data. Scripta Metallurgica 8 (1974), doi 10.1016/0036-9748(74)90486-4.
7. W. Blum: Discussion: Activation volumes of plastic deformation of crystals. Scripta Materialia, 2018.
