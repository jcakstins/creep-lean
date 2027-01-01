# Stress relaxation and the change of microstructure during creep of 9 to 12 % Cr steels

This is the record of the work, with its methods and evaluations as they were made. The [textbook](../textbook/README.md) presents the results as they stand, and a later change of the textbook is not repeated here.

**Draft.** Not a paper of the series. The theorems are proved in Lean 4. Three independent reviewers examined successive versions. Their findings are listed in [`corrections.md`](corrections.md). The page [`theory.html`](theory.html) still contains the text before these corrections and is not to be relied on.

## Abstract

Martensitic steels with 9 to 12 % Cr in high-temperature steam service are assessed with creep equations that are fitted to minimum creep rates. The exponent of the minimum creep rate contains the effect of stress at constant microstructure and the effect of stress on the microstructure. This work examines what stress relaxation tests show about the two. It combines relations that are proved in Lean 4 with published tests, and uses no stress or temperature outside the measured ranges.

1. **Relation for relaxation.** For any number of microstructural variables and any law for their change that depends on the stress, the temperature and the present state only, the exponent along a relaxation curve is n_r = n_i − (Zσ/E)(d ln R/dε)_c. n_i is the exponent at constant microstructure, Z the elastic follow-up factor, and the last term the slope that a creep test at constant stress has in the same state.
2. **Method of equal state.** If the state of the microstructure is one number and different states have different creep rates, a relaxation test and a creep test with the same temperature, stress and creep rate are in the same state. n_i then follows from the two tests without a change of stress. The principle is known.
3. **P92 pipe at 650 °C.** During relaxation the creep rate depends on the history. Neither the creep strain alone nor the time alone describes the state at 40 to 80 MPa: the creep rate after a decrease of the stress is 0.16 to 0.53 of the value that these two laws predict, in five cases. Under the condition of one state variable, which is not verified, n_i is 9.7 to 10.2 at 60 and 80 MPa, and 7.6 to 13.7 if the evaluation is varied. A difference between n_i and the exponent of the minimum creep rate is not established for this steel. The criteria P12a and P12b on the slope of the relaxation curves, which were written in advance, are not satisfied.
4. **Grade 91 at 550 °C.** Two relaxation tests with total strains of 0.1 and 0.2 % have the same stress and the same rate at 71 MPa, with slopes of 15.7 to 17.2 and 4.8 to 6.8. This contradicts one state variable if different states have different creep rates, both specimens had the same material functions, temperature and stiffness, and the recorded stresses did not drift. A second common point, near 165 MPa, depends on the use of the first hour of the tests. The relation was applied after the curves had been seen.
5. **Grade 91, minimum creep rate and time to rupture.** In four of six heats, each described by one power law, the activation energy of the minimum creep rate exceeds that of the reciprocal of the time to rupture at equal stress by more than two standard errors. One thermally activated factor for creep and for every change of the microstructure, together with a strength proportional to the elastic modulus, does not describe these heats. One factor with a strength that depends more strongly on temperature is not excluded in every heat.

The law by which the microstructure changes and the number of its variables are not identified. No activation energy at constant microstructure is obtained, because no pair of relaxation tests at two temperatures is known to be in the same state.

| File | Content |
|---|---|
| [`StrengthEvolution.lean`](StrengthEvolution.lean) | Contents of the Lean files in `StrengthEvolution/`: Theorems 1 to 11 with examples |
| [`evaluate.py`](evaluate.py) | all tables and the numbers between the marks in this text |
| [`data/`](data) | values read from the figures of the sources |
| [`timescales.py`](timescales.py) | minimum creep rate and time to rupture, Tables 8 to 10 |
| [`plan.md`](plan.md) | criteria P12 to P15 and P17 with the order in which criteria and data were written and read |
| [`corrections.md`](corrections.md) | errors found in the reviews, and their correction |

## Definitions

**State.** All quantities of the microstructure on which the creep rate depends besides the stress and the temperature, for example dislocation densities, the subgrain size, and the sizes and spacings of particles. Their number is not assumed.

**Characteristic strength.** A property of the state that has the dimension of stress and enters the equation of the creep rate only through the ratio of the applied stress to this property. An increase of the strength does not increase the creep rate. Examples are the stress at which a dislocation passes a row of particles without thermal activation and the stress at which it separates from its solute atmosphere. The elastic modulus, the yield strength and the tensile strength are not meant.

**Characteristic length.** A dimension of the microstructure that enters the equation of the creep rate and is not determined by the applied stress, such as the spacing of particles. A length l is equivalent to the strength μb/l, where μ is the shear modulus and b the Burgers vector.

**Exponents and activation energies.** R is the creep rate, and for relaxation the rate of inelastic strain.

- n_i = ∂ ln R/∂ ln σ and Q_i = R_g T² ∂ ln R/∂T at constant state.
- n_m is the exponent of the minimum creep rate. The state at the minimum differs from stress to stress.
- n_r is the slope of ln R against ln σ along one relaxation curve. Q_r is the activation energy from two relaxation tests at the same stress.

## Theoretical results

**Theorem 1 (equation of state).** *[Lean: `chain`]* Let ln R = f(ln σ, T, X), where f is differentiable at the state considered and X is the state, a vector of any dimension, and let the rate of change of X depend on σ, T and X only. Let ln σ and T have derivatives with respect to time. In every test, at every such moment,

  d ln R/dt = n_i d ln σ/dt + Q_i/(R_g T²) dT/dt + (d ln R/dt)_c ,

where (d ln R/dt)_c is the rate of change of ln R in a creep test at the same stress and temperature, at the moment at which it has the same state.

**Theorem 2 (relaxation).** *[Lean: `relaxation`]* At constant temperature, and if the stress decreases at the rate E R with a constant Young's modulus E,

  n_r = n_i − (σ/E)(d ln R/dε)_c .

With a constant elastic follow-up, E is replaced by the stiffness −dσ/dε of the test, which is E/Z. While the creep curve of the same state hardens, n_r exceeds n_i. Where it softens, n_r is smaller than n_i.

**Theorem 3 (constant creep rate).** *[Lean: `constantRate`]* Let the creep rate be constant in an interval of time at constant temperature, and let ln σ have a derivative with respect to time at the moment considered. Then n_i d ln σ/dε = −(d ln R/dε)_c. The condition on ln σ is needed: for ln R = x³ − t with x = ln σ, a continuous stress keeps the creep rate constant, and its slope is infinite at t = 0, where n_i = 0 (theorem `slopeNeeded` in [`StrengthNotes/Relaxation.lean`](../textbook/StrengthNotes/Relaxation.lean)).

**Theorem 4 (one state variable).** *[Lean: `oneDirection`]* At constant true stress and temperature, a state of one variable with any law X′ = h(X) changes in one direction only. If the creep rate is a monotonic function of X, it has no minimum with higher values before and after.

**Theorem 5 (increase without loss of strength).** *[Lean: `noLoss`]* At constant temperature, let the creep rate depend on the true stress and one strength only, and let a higher strength not increase it. The stress increases. At the strength before the increase, let the exponent exist and be at most N for all stresses between the two. If the strength has not decreased, ln R has increased by at most N times the increase of ln σ.

**Theorem 6 (common factor).** *[Lean: `commonFactor`]* Two creep tests have the same stress and the same initial state, which includes the creep strain. All rates of change are proportional to one factor D and are otherwise the same Lipschitz continuous function of the state. The creep curves then coincide as functions of D t, and the product of creep rate and time is the same function of D t.

**Theorem 7 (strength of the initial state).** *[Lean: `initial`]* If R = D σ^k F(σ/S₀), ln F is differentiable and the exponent at constant S₀ is n, a small relative decrease of the initial strength S₀ increases ln R by (n − k) times this decrease.

**Theorem 8 (equal state).** *[Lean: `equalState`, `stationary`]* Let the state be one number, let both tests obey the same functions f and g, and let different states have different creep rates at the same stress and temperature. If a relaxation test and a creep test have the same temperature, the same stress and the same creep rate, they are in the same state, and

  n_i = n_r + (σ/E)(d ln R/dε)_c

with the measured slope of the creep curve at this moment. If the creep rate is stationary there, n_i = n_r.

**Theorem 9 (two relaxation tests).** *[Lean: `sameExponent`]* Under the conditions of Theorem 8, two relaxation tests with the same temperature and stiffness that reach the same stress and the same creep rate have the same n_r there. Different values of n_r at such a point show that at least one of the conditions is not met. If the order of two continuous curves of ln R reverses between two stresses, a common point lies between them (theorem `commonPoint` in `StrengthNotes/Relaxation.lean`). If the rates are only nearly equal, a conclusion needs in addition that the exponent at constant strength does not decrease with the stress (theorem `unequalRates`).

**Theorem 10 (two temperatures).** *[Lean: `twoTemperatures`]* Let two relaxation tests at different temperatures pass one stress in the same state. Let both have the same stress at the same creep strain since then, and let the change of the state per unit of creep strain depend on the stress and the state, not on the temperature, and be Lipschitz continuous in the state. Then both are in the same state at every later common creep strain, and Q_r is the mean value of Q_i over 1/T between the two temperatures (theorem `meanEnergy` in `StrengthNotes/Relaxation.lean`).

The stresses of a relaxation test and its creep strain are related by the elastic modulus, which decreases by about 4 % between 500 and 550 °C. Both tests have the same stress at the same creep strain only if the moduli are equal.

**Theorem 11 (one factor and one scale of strength).** *[Lean: `oneScale`, `sameRatio`]* Let R = D(T) σ^k F(σ/s(T)), let R t_r be a function of σ/s(T) only, where t_r is the time to rupture, and let θ = −R_g T² d ln s/dT. At one stress, the activation energy of R minus that of 1/t_r is then θ times the difference Δn of their exponents. If Δn is not zero, this gives θ. If s is proportional to the elastic modulus, the two activation energies are equal at equal σ/E.

## Data and evaluation

| Source | Material | Relaxation tests | Creep tests of the same material |
|---|---|---|---|
| [1] Khayatzadeh et al. 2017 | P92 pipe | four at 650 °C with elastic follow-up, 83 to 133 MPa initial stress, up to 770 h | six at 650 °C, 40 to 170 MPa |
| [2] JAEA 2007 | Mod. 9Cr-1Mo | three at 500 °C and four at 550 °C, up to 2,000 h | individual tests in Table A-1, of which the 140 tests on the six heats with at least ten tests are used, relation to the specimens of the relaxation tests not stated |
| [3] Guguloth et al. 2014 | P91 plate, 12 mm | 550, 600 and 625 °C at 1.8 % strain, 20 h | eleven at 550 to 625 °C; two creep curves |
| [4] Holmström et al. 2017 | P91 plate | 550 and 600 °C at 0.25 and 0.35 %, 72 h, one after cyclic loading | not given |

All values were read from the vector graphics of the figures, except for the minimum creep rates of [1], which are tabulated. The plotted points of [1] and [2] were obtained in this way, and in [3] the middle of the drawn line. For [1] and for Table 5 the first 5 % of the decrease of stress is not used, because strain from the loading is not separated there. In Tables 5 to 7 the points before a fixed time are not used. This time is 0.3, 1 and 10 h in Table 6, 0.09 h for [4] in Table 7, and 0.3 h otherwise.

**Local values.** n_r at a stress is obtained from dσ/dt = −a σ^n, fitted to σ(t) within a factor of 1.3 of this stress (other factors in Tables 6 and 7). At least five points are required. The creep rate is the rate of decrease of the stress divided by the stiffness. For EFU-3 and EFU-4 the stiffness is the measured slope of stress against creep strain. For EFU-1 and EFU-2 it is E/Z with the mean E of these two tests. The slope of a creep curve is obtained from a function a t^m + b t + c fitted to the measured strain, and again from a polynomial through the neighbouring points.

**Order of evaluation and data.** P12 to P14 were written before relaxation tests were searched for. The method of equal state was derived after n_r of the P92 pipe had been seen, and P15 after that. Theorem 9 was applied to the tests of [2] after their curves had been seen. The widths of the fits and the first times were chosen after the data had been read. Tables 2 to 6 are therefore evaluations of data and not tests of predictions, except for P12.

**Errors.** All standard errors contain the scatter of the points about the fit only. The points of one curve come from one record, so that their deviations are not independent and the errors can be too small. Differences between specimens are not included.

## P92 pipe at 650 °C

**Table 1. Lowest creep rates of [1].** The tests below 120 MPa were interrupted without tertiary creep, so that their values are the lowest rates reached and not necessarily minimum values. An exponent from them is not the exponent of the minimum creep rate.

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

<!-- published -->
Minimum creep rates of other authors on other P92 products at 650 °C, plotted in Fig. 7 of [1], give the exponents 4.4 ± 4.4 (Ref. 13 of [1], 3 tests, 76 to 126 MPa), −0.1 ± 0.8 (Ref. 22 of [1], 3 tests, 100 to 125 MPa), 6.2 ± 0.6 (Ref. 23 of [1], 5 tests, 75 to 125 MPa), 6.4 ± 1.7 (Ref. 35 of [1], 3 tests, 95 to 120 MPa), 8.9 ± 2.4 (Ref. 41 of [1], 3 tests, 90 to 110 MPa). The errors contain the scatter of these few tests. The fits of [1] to all sources have exponents of 3.3 from 40 to 85 MPa, 5.8 from 85 to 140 MPa and 22 above.
<!-- end of published -->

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

**Table 3. Creep rate in the relaxation tests, divided by that of the creep test at the same stress,** at the same creep strain (strain hardening), at the same time (time hardening), and at the lowest rate of Table 1.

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

**Table 4. Stress after 100 h, measured and calculated by the authors of [1]** (their Fig. 11). In brackets, the deviation from the measured value.

<!-- prediction -->
| Test | Measured, MPa | Strain hardening, MPa | Time hardening, MPa |
|---|---|---|---|
| EFU-1 | 66 | 54 (−18 %) | 39 (−40 %) |
| EFU-2 | 51 | 47 (−8 %) | 32 (−38 %) |
| EFU-3 | 50 | 49 (−2 %) | 37 (−26 %) |
| EFU-4 | 20 | 41 (+105 %) | 32 (+58 %) |
<!-- end of prediction -->

**Result.**

- **Dependence on the history.** At 60 MPa the four relaxation tests have creep rates between 7.6·10⁻⁷ and 5.5·10⁻⁴ 1/h. An equation that contains only stress and temperature gives one value.
- **Creep strain or time as the state.** In five cases at 40 to 80 MPa the creep rate after a decrease of stress is 0.16 to 0.53 of that at constant stress with the same creep strain or time. At the sixth point, EFU-4 at 40 MPa, the strain of the creep test is not resolved, and the ratios are not used. Neither quantity alone is the state in these cases.
- **Exponent at constant state.** Under the condition of one state variable, n_i is about 10 at 60 and 80 MPa. Two relaxation tests with n_r of 10.4 and 12.3 give 9.7 and 10.2 at 60 MPa.
- **Condition of one variable.** It is not verified for this pipe. By Theorem 4 one variable does not describe a creep curve at constant true stress with a minimum, if the creep rate is a monotonic function of it. The completed test at 120 MPa has a minimum, but it was made at constant load. The three values of n_i belong to creep tests whose rate was still decreasing.
- **Comparison with the minimum creep rate.** The central values of n_i exceed the exponents of references 23, 35 and 41 of [1] by factors of 1.1 to 1.6, and that of the first fit of [1] by a factor of about 3. The products and the stresses differ, and the first fit contains the interrupted tests. A difference between n_i and the exponent of the minimum creep rate is therefore not established for P92.
- **Rates below those of the creep tests.** EFU-1 at 60 MPa and EFU-2 at 40 MPa have 0.63 and 0.42 times the lowest rate of the creep test at the same stress, after 153 h and 388 h. These creep tests were interrupted, and it is not known whether the relaxation tests are below the minimum creep rate.

## Grade 91 steel, relaxation at 500 to 625 °C

**Table 5. Exponent n_r of the relaxation tests.**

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

**Table 6. Common points of two relaxation tests of [2] at one temperature.** Each pair is evaluated with points after three first times and with five widths of the fit, factors of 1.15 to 1.5 of the stress.

<!-- meetings -->
| T, °C | Total strain, % | Points after, h | Common point found | Stress, MPa | n_r, first test | n_r, second test | Difference in standard errors |
|---|---|---|---|---|---|---|---|
| 550 | 0.1 and 0.2 | 0.3 | 5 of 5 widths | 71 | 15.7 to 17.2 | 4.8 to 6.8 | 7.3 to 35.6 |
| 550 | 0.1 and 0.2 | 1 | 5 of 5 widths | 71 | 15.7 to 17.2 | 4.8 to 6.8 | 7.3 to 35.6 |
| 550 | 0.1 and 0.2 | 10 | 5 of 5 widths | 71 | 16.0 to 17.2 | 4.8 to 6.8 | 7.3 to 32.5 |
| 550 | 0.2 and 0.4535 | 0.3 | 2 of 5 widths | 113 and 118 to 119 | not determined | not determined | not determined |
| 550 | 0.2 and 0.4535 | 1 | 2 of 5 widths | 113 and 118 to 119 | not determined | not determined | not determined |
| 550 | 0.2 and 0.4535 | 10 | 5 of 5 widths | 110 to 112 | 5.3 to 6.4 | 12.1 to 12.9 | −8.4 to −3.2 |
| 550 | 0.3 and 0.4535 | 0.3 | 5 of 5 widths | 164 to 167 | 15.5 to 21.0 | 10.1 to 10.4 | 4.0 to 11.6 |
| 550 | 0.3 and 0.4535 | 1 | 0 of 5 widths | - | - | - | - |
| 550 | 0.3 and 0.4535 | 10 | 0 of 5 widths | - | - | - | - |

A rate is used if the standard error of its logarithm is below 0.3. Common points that differ by less than 2 % in stress are counted as one. If the evaluations give several common points, the slopes are not given.

The change of the order of the rates is significant if their ratio differs from 1 on both sides of the common point. Where a common point is found with every width, the logarithm of the ratio reaches at least these numbers of standard errors below and above it: 3.1 and 56.0 (0.1 and 0.2 %, points after 0.3 h); 3.1 and 56.0 (0.1 and 0.2 %, points after 1 h); 3.1 and 54.3 (0.1 and 0.2 %, points after 10 h); 1.1 and 0.6 (0.2 and 0.4535 %, points after 10 h); 11.4 and 3.7 (0.3 and 0.4535 %, points after 0.3 h).

No common point was found for the other pairs. In brackets, the ratio of the rates, second to first test: 0.15 and 0.2 % at 500 °C (0.12 to 0.87); 0.15 and 0.3 % at 500 °C (0.05 to 0.11); 0.2 and 0.3 % at 500 °C (0.04 to 0.22); 0.1 and 0.3 % at 550 °C (no common range of stress); 0.1 and 0.4535 % at 550 °C (0.01); 0.2 and 0.3 % at 550 °C (0.09 to 0.51). This result depends on the limit of 0.3. Without it, the order of the rates changes for the pair 0.15 and 0.2 % at 500 °C at 165 and 208 to 213 MPa, where the larger of the two standard errors is 0.40 to 0.51. The rates are not known well enough there for a conclusion.
<!-- end of meetings -->

<!-- steady -->
Both exponents would be 10 if the recorded stress had drifted by +3.4 MPa per 1,000 h in the test at 0.1 % and by −3.4 MPa per 1,000 h in that at 0.2 %. This corresponds to an error of the strain of 2.0·10⁻⁵ per 1,000 h, or to a change of the temperature of 1.6 K per 1,000 h at constant length.
<!-- end of steady -->

**Result.**

- **0.1 and 0.2 %, 71 MPa.** The common point is found in every evaluation, and the slopes differ by 7 to 36 standard errors. It lies near the end of the test at 0.2 %, whose last point is at 68.7 MPa. At least one condition of Theorem 9 is not met. One state variable with different creep rates for different states is excluded if both specimens had the same material functions, temperature and stiffness, and if the recorded stresses did not drift. [2] states neither the heat of these specimens nor the scatter between specimens. A drift of the stress as calculated above would remove the contradiction.
- **0.3 and 0.4535 %, 164 to 167 MPa.** The tests reach this point after 1.3 to 2.7 h. It is found only if the points of the first hour are used, where anelastic strain is largest. The result is not independent of the evaluation and is not established.
- **0.2 and 0.4535 %.** With points after 0.3 or 1 h, two widths give two common points each, and the other widths none. With points after 10 h, one common point is found with every width, but the ratio of the rates does not differ significantly from 1 on both sides of it. No conclusion is drawn.
- **Other pairs.** Six pairs have no common point, among them all pairs at 500 °C, if only rates with a standard error of ln R below 0.3 are used. Theorem 9 makes no statement on them.

**Table 7. Apparent activation energy Q_r of the creep rate** from relaxation tests at the same total strain and stress. The range contains widths of the fit from 1.2 to 1.5.

<!-- energies -->
| Source | Total strain, % | Temperatures, °C | Stress, MPa | Times, h | Q_r, kJ/mol |
|---|---|---|---|---|---|
| [2] | 0.2 | 500 and 550 | 170 | 500 and 0.78 | 764 to 793 |
| [4] | 0.35 | 550 and 600 | 117 | 12 and 0.25 | 576 to 576 |
| [4] | 0.35 | 550 and 600 | 130 | 14 and 0.25 | 563 to 580 |
| [4] (a), (b) | 0.35 | 550 and 600 | 124 | 7.7 and 0.34 | 379 to 389 |
| [3] | 1.8 | 550 and 600 | 112 | 17 and 0.4 | 447 to 508 |
| [3] | 1.8 | 600 and 625 | 74 | 19 and 0.37 | 1237 to 1369 |
<!-- end of energies -->

Q_r is the activation energy at constant state only if both tests are in the same state (Theorem 10). The times at which the tests of a pair reach the stress differ by factors of 23 to 640, and no common state at a higher stress is shown for any pair. Table 7 therefore gives no activation energy at constant microstructure.

## Grade 91 steel, minimum creep rate and time to rupture

**Table 8. Activation energies of the creep rate R and of the reciprocal of the time to rupture t_r,** in kJ/mol, individual creep tests of [2]. One power law for each heat and all its temperatures. "Difference" is that of the two activation energies.

<!-- heats -->
| Heat | Tests | T, °C | n of R | Q of R | Q of 1/t_r | Difference at equal σ | Difference at equal σ/E |
|---|---|---|---|---|---|---|---|
| plate F6 | 34 | 450 to 650 | 14.1 ± 2.1 | 613 ± 93 | 490 ± 79 | 123 ± 23 | 109 ± 20 |
| plate F7 | 11 | 500 to 550 | 17.9 ± 2.3 | 733 ± 87 | 666 ± 79 | 67 ± 40 | 64 ± 35 |
| plate F9 | 21 | 500 to 600 | 11.5 ± 2.8 | 468 ± 123 | 410 ± 118 | 58 ± 46 | 51 ± 40 |
| forging F4 | 30 | 500 to 650 | 14.7 ± 1.9 | 605 ± 78 | 510 ± 75 | 94 ± 11 | 83 ± 10 |
| forging F8 | 21 | 500 to 550 | 20.7 ± 2.5 | 956 ± 104 | 669 ± 61 | 287 ± 52 | 259 ± 45 |
| plate F2 | 23 | 500 to 600 | 13.3 ± 0.9 | 609 ± 40 | 527 ± 38 | 82 ± 23 | 75 ± 20 |
| all, with one constant per heat | 140 | 450 to 650 | 14.4 ± 0.9 | 625 ± 39 | 509 ± 34 | 115 ± 12 | 103 ± 11 |
| all, 550 to 650 °C | 77 | 550 to 650 | 14.0 ± 0.5 | 712 ± 28 | 633 ± 27 | 79 ± 12 | 69 ± 11 |
<!-- end of heats -->

**Source [3].** <!-- common -->
For the 11 creep tests of [3], the exponent and the activation energy at equal stress are 9.9 ± 1.6 and 597 ± 95 kJ/mol for the minimum creep rate, and 9.5 ± 2.0 and 537 ± 121 kJ/mol for the reciprocal of the time to rupture. The difference of the activation energies, from the product of the two quantities, is 60 ± 51 kJ/mol.
<!-- end of common -->

**Table 9. Comparison of descriptions.** ln R and ln(R t_r) are described together. The table gives the AICc above that of the best description, with a polynomial of the second degree for the rate and of the first for the product. E is the elastic modulus. The comparison was formulated after the tests had been seen.

<!-- descriptions -->
| Tests | One factor, strength ∝ E | One factor, free θ | Two factors, strength ∝ E | Two factors, free θ | Difference of the two factors, strength ∝ E, kJ/mol |
|---|---|---|---|---|---|
| all tests, 140 | 75.1 | 67.7 | 5.7 | 0.0 | 103 |
| 550 to 650 °C, 77 | 34.4 | 16.4 | 0.0 | 2.6 | 69 |
| 550 to 650 °C without plate F6, 57 | 9.0 | 0.1 | 0.0 | 1.1 | 51 |
| plate F6, 34 | 22.4 | 19.6 | 2.4 | 0.0 | 109 |
| plate F9, 21 | 0.0 | 3.1 | 1.7 | 5.0 | 51 |
| forging F4, 30 | 36.5 | 37.7 | 0.0 | 1.5 | 83 |
| forging F8, 21 | 21.6 | 0.3 | 0.0 | 3.1 | 259 |
| plate F2, 23 | 8.5 | 9.5 | 0.0 | 1.8 | 75 |
<!-- end of descriptions -->

<!-- degree -->
With polynomials of the third degree for the rate and of the second for the product, the four values are: all tests: 57.2, 52.4, 1.3, 0.0; 550 to 650 °C: 36.5, 17.3, 0.0, 1.9.
<!-- end of degree -->

**Table 10. Fits of NIMS [8] to tubes, plates and one pipe,** evaluated inside the ranges of stress of the fits. Energies in kJ/mol. The source gives no standard errors.

<!-- nims -->
| Product | T, °C | σ, MPa | n of R | Q of R | Q of 1/t_r | Difference ΔQ | Δn | ΔQ/Δn | ΔQ − θ_μ Δn |
|---|---|---|---|---|---|---|---|---|---|
| tube | 550 | 180 | 15.0 | 748 | 641 | 107 | 2.47 | 43 | 94 |
| tube | 575 | 150 | 13.8 | 767 | 656 | 110 | 2.56 | 43 | 96 |
| tube | 600 | 140 | 13.1 | 773 | 661 | 112 | 2.50 | 45 | 98 |
| tube | 600 | 90 | 5.8 | 518 | 426 | 93 | 0.94 | 98 | 87 |
| tube | 625 | 70 | 5.4 | 528 | 434 | 94 | 0.83 | 113 | 90 |
| tube | 650 | 60 | 5.1 | 535 | 439 | 95 | 0.76 | 125 | 91 |
| plate | 550 | 180 | 12.8 | 651 | 586 | 66 | 1.41 | 47 | 58 |
| plate | 575 | 150 | 11.7 | 667 | 599 | 68 | 1.52 | 44 | 59 |
| plate | 600 | 140 | 11.2 | 672 | 604 | 68 | 1.55 | 44 | 60 |
| plate | 600 | 90 | 6.1 | 509 | 402 | 107 | 1.33 | 81 | 100 |
| plate | 625 | 70 | 5.5 | 520 | 410 | 110 | 1.24 | 89 | 103 |
| plate | 650 | 60 | 5.0 | 526 | 415 | 111 | 1.17 | 95 | 105 |
| pipe | 550 | 180 | 16.2 | 717 | 651 | 67 | 1.90 | 35 | 56 |
| pipe | 575 | 150 | 15.3 | 737 | 668 | 69 | 2.02 | 34 | 58 |
| pipe | 600 | 140 | 14.6 | 745 | 674 | 70 | 1.91 | 37 | 60 |
| pipe | 600 | 90 | 7.6 | 583 | 521 | 62 | 0.68 | 91 | 58 |
| pipe | 625 | 70 | 7.0 | 596 | 533 | 63 | 0.69 | 91 | 59 |
| pipe | 650 | 60 | 6.5 | 604 | 541 | 64 | 0.69 | 93 | 60 |
<!-- end of nims -->

**Result.**

- **Difference of the activation energies.** At equal stress it is positive in all six heats of [2] and exceeds two standard errors in four, with 82 to 287 kJ/mol. It is also positive in all fits of [8]. For the plate of [3] it does not exceed two standard errors.
- **One factor and a strength proportional to the modulus.** By Theorem 11 the difference at equal σ/E is then zero. It is 75 to 259 kJ/mol in these four heats, with more than three standard errors. One factor D(T) together with such a strength is excluded for them within the forms of Table 8.
- **One factor and a strength with a free θ.** This is not excluded in general. At 550 to 650 °C without plate F6 it describes the tests as well as two factors, with an AICc of 0.1, and the same holds for forging F8 alone. In plate F6 and forging F4 it is worse by 20 and 38. The result depends on the heat.
- **Cause.** Table 8 does not show which process has the smaller activation energy.

## Criteria

P12 to P14 were committed before relaxation tests were searched for. P15 was committed after the tests on P92 had been evaluated and before the sources [2] to [4] were read. P17 was committed before independent data were searched for.

**Table 11. Criteria P12 to P15 and P17.** P12a and P12b, which were written in advance, are not satisfied.

<!-- criteria -->
| Rule | Criterion | Result | Verdict |
|---|---|---|---|
| **P12a** | Where the exponent of the minimum creep rate is below 8: n_r ≥ 10, unless the creep rate at constant stress increases with strain | Satisfied at 8 of 11 points in P92. Below 10: EFU-1 at 60 MPa (7.0), EFU-2 at 40 MPa (6.5), EFU-4 at 40 MPa (6.3). An increasing creep rate is not shown there | not satisfied |
| **P12b** | No trend of n_r with stress | n_r decreases with the stress in P92 | not satisfied |
| **P13** | Description (v) of the draft on the exponent is excluded by an activation energy at constant state more than two standard errors below 669 kJ/mol | Q_r of 764 to 793, 576 to 576, 563 to 580, 379 to 389, 447 to 508, 1237 to 1369 kJ/mol, but the specimens of a pair are not in the same state (see Table 7) | not evaluable. The second part, ΔQ_i/Δn_i = θ_μ, is not evaluable either |
| **P14** | One factor D(T) is excluded if the activation energies of minimum creep rate and time to rupture differ by more than two standard errors | [2]: 4 of 6 heats (plate F6, forging F4, forging F8, plate F2). [3]: not exceeded | excluded for 4 of 6 heats, if the strength is proportional to the modulus. With a strength of free temperature dependence, one factor describes forging F8 as well (Table 9) |
| **P15a** | n_i from 8 to 16 at every intersection | 10.2, 9.7, 10.2 at three intersections. At the fourth, EFU-4 at 40 MPa, n_i is not determined. If the evaluation is varied, 7.6 to 13.7 | satisfied at three of four intersections by the central values |
| **P15b** | Same n_i at the same stress from different relaxation tests | 9.7 and 10.2 at 60 MPa | satisfied, but the two states differ, so that the theory does not require equal values, and the error is about 2 |
| **P17** | Independent data: the difference of P14 is positive by more than two standard errors | 62 to 112 kJ/mol in all six fits of NIMS [8]. Standard errors are not available | sign as predicted; not fully evaluable |
<!-- end of criteria -->

The common points of two relaxation curves (Theorem 9) were not part of the criteria. They were examined after the curves of [2] had been seen.

## Significance for assessment

- **Relaxation of residual and secondary stresses.** In the P92 pipe, strain hardening gave a stress after 100 h that was 2 to 18 % too low in three tests and about twice the measured stress in the fourth. Time hardening gave 26 to 40 % too low values and 58 % too high (Table 4). The sign of the deviation depends on the test. An agreement in one test does not verify the law for another initial stress.
- **Equations for the minimum creep rate.** They give one rate at one stress and temperature. The four relaxation tests at 60 MPa have 0.63 to 462 times the lowest rate of the creep test, depending on the time and the initial stress.
- **Equations with one thermally activated factor.** For the four heats named above, such an equation with a strength proportional to the modulus does not describe both the minimum creep rate and the time to rupture.
- **Missing tests.** Creep tests and relaxation tests on one heat, at two temperatures or more, with creep strain resolved during the first hours. A relaxation test that is followed by creep at the constant final stress would measure (d ln R/dε)_c directly, and n_i would follow from Theorem 2 without the condition of one variable.

## Limitations

- **One pipe.** The values of n_i are from one P92 pipe, one temperature, and three intersections of three relaxation tests with two creep curves.
- **Multiaxiality and load.** All tests are uniaxial. The creep tests were made at constant load. At strains below 2 % the difference of true and nominal stress is neglected.
- **Anelastic strain.** The rate of decrease of stress contains anelastic strain. It is not separated. In relaxation, its effect is largest at short times.
- **Readings.** The values were read from figures. The creep rate of EFU-3 from the stress is higher by a factor of up to 1.5 than the rate plotted in Fig. 3b of [1]. This is included in the range of n_i.
- **Identity of the specimens.** For [2] neither the heat nor the scatter between specimens is given. The conclusion from Table 6 requires that both specimens had the same material functions, temperature and stiffness, and that the recorded stress did not drift.
- **Pairs of [4].** At each temperature and strain two tests are plotted with the same symbol. The higher and the lower values were assigned to one test each.
- **Not examined.** How many quantities of the microstructure form the state, and which. The value of n_i is measured and not derived.

## Relation to published work

- **Known.** Theorem 2 for a state that hardens with strain is the correction of relaxation tests for work hardening (White and Smith [6]). The principle of Theorems 8 and 9, equal state at equal stress and rate if the state is one number, is due to Hart [5]. Alden [9] tested it on aluminium and rejected it, because recovery occurs during the relaxation. Rohde and Swearengen [10] found recovery during relaxation as well. Blum [7] states that activation volumes from relaxation refer to glide in a given structure, and those from changes of rate to the quasi-stationary state. Guguloth et al. [3, 11] found that n and Q from relaxation differ from those of the minimum creep rate in P91 and attribute this to the microstructure. Khayatzadeh et al. [1] found that average creep rates do not describe relaxation in P92.
- **Added here.** Written conditions and proofs in Lean, and the application to published curves of two steels. Absence of this application from the literature searched does not establish novelty. The search covered open sources. The full texts of [6] and [7] were not accessible, and those of [9] to [11], named by a reviewer, were not consulted for this version.

**Data found and not used.** Creep-fatigue tests on Grade 91 with hold times of ORNL and JRC: the stress is given for short holds or in normalised form. Relaxation at 0.8 % of [3]: only the fitted constants are given. P92 after thermal exposure, and P91 at 400 to 600 °C (Nottingham): the full text was not accessible. Relaxation of 2.25Cr-1Mo steels: outside the range of 9 to 12 % Cr.

## Sources

1. S. Khayatzadeh, D.W.J. Tanner, C.E. Truman, P.E.J. Flewitt, D.J. Smith: Creep deformation and stress relaxation of a martensitic P92 steel at 650 °C. Engineering Fracture Mechanics, 2017. [Accepted manuscript](https://strathprints.strath.ac.uk/60381/).
2. Japan Atomic Energy Agency: A report on Task 5 submitted to ASME ST-LLC, DOE/ASME Generation IV Materials Project, 2007, Figs. 2.3.1 to 2.3.7. [OSTI 974282](https://www.osti.gov/servlets/purl/974282).
3. K. Guguloth, J. Swaminathan, R.N. Ghosh: Creep life prediction of P91 steel from stress relaxation tests. ECCC Conference, Rome, 2014. [NML](https://eprints.nmlindia.org/id/eprint/7439/).
4. S. Holmström et al.: Engineering models for softening and relaxation of Gr. 91 steel in creep-fatigue conditions. International Journal of Structural Integrity 8 (2017) 670. [Manuscript](http://www.fp7-matisse.eu/doc/Holmstrom_etal_IJSI_02_2017_0010_V1.pdf).
5. E.W. Hart: A phenomenological theory for plastic deformation of polycrystalline metals. Acta Metallurgica 18 (1970) 599.
6. White, Smith: A work hardening correction of stress relaxation data. Scripta Metallurgica 8 (1974), doi 10.1016/0036-9748(74)90486-4.
7. W. Blum: Discussion: Activation volumes of plastic deformation of crystals. Scripta Materialia, 2018.
8. K. Kimura et al.: Sci. Technol. Adv. Mater. Meth. 5 (2025), fits of the minimum creep rate and the time to rupture of Grade 91. [NIMS](https://mdr.nims.go.jp/filesets/cfcc2ec3-714f-4812-b293-52aa37b176a3/download).
9. T.H. Alden, 1977, doi 10.1007/BF02646869.
10. R.W. Rohde, J.C. Swearengen, 1979, doi 10.1520/STP37413S.
11. K. Guguloth et al., 2017, doi 10.1016/j.msea.2016.12.090.
