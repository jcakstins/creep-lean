# Plan: change of the strength of steel during creep

**State of knowledge.** Written before the literature was searched for stress relaxation tests on tempered martensitic steels with 9 to 12 % Cr, and before such a test was read. Known are the results of the draft [`stress-exponent`](../stress-exponent/README.md): in a T91 tube the exponent after small increments of stress is 11.8 ± 0.8 at 640 and 665 °C (58 to 98 MPa), and the exponent of the lowest creep rate is 7.5 ± 0.8 at 665 °C. It is known in general that relaxation tests of steels give a power law over a limited range of stress.

## Definitions

- **State.** All quantities of the microstructure on which the creep rate depends besides the stress σ and the temperature T: dislocation densities, subgrain size, particle sizes and spacings. Their number is not assumed.
- **Strength.** A property of the state with the dimension of stress that enters the equation of the creep rate only through the ratio of the applied stress to this property, and whose increase never increases the creep rate. The elastic modulus and the tensile strength are not meant.
- **Length.** A dimension of the microstructure that enters the equation of the creep rate and is not determined by the applied stress, for example the spacing of particles. A dislocation spacing that is inversely proportional to the stress is not such a length.
- **n_i, Q_i.** Exponent and activation energy of the creep rate at constant state: n_i = ∂ ln R/∂ ln σ and Q_i = R_g T² ∂ ln R/∂T.

## Theory

**A. Equation of state.** Let ln R = f(ln σ, T, X), where X is the state, a vector of any dimension, and let its rate of change depend on σ, T and X only. f is differentiable. For every test, at every moment,

d ln R/dt = n_i d ln σ/dt + Q_i/(R_g T²) dT/dt + (d ln R/dt)_c,

where the last term belongs to a creep test at constant σ and T that has the same σ, T and X at this moment.

**B. Relaxation.** At constant total strain and temperature, with Young's modulus E, σ decreases at the rate E R. Let n_r be the exponent along the relaxation curve, d ln R/d ln σ. Then

n_r = n_i − (σ/E) (d ln R/dε)_c.

The last factor is the slope of the creep curve ln R against strain ε in a creep test at the same stress and state. It is zero at the minimum creep rate. σ/E is below 0.002 for the stresses considered. The relation contains no property of the law by which the state changes.

**C. One state variable.** At constant σ and T, a state of one variable with any law X′ = h(X) changes in one direction only. If the creep rate is a monotonic function of X, it has no minimum.

**D. Common rate factor.** If all rates of change of the state and the creep rate are proportional to one factor D(T), creep curves at the same stress and different temperatures coincide as functions of D(T) t, for strengths that do not depend on temperature. The product of the minimum creep rate and the time to rupture is then independent of temperature.

**E. Strength of the initial state.** If ln R = ln D + k ln σ + Φ(ln σ − ln S₀), a small relative decrease of S₀ increases ln R by (n − k) times this decrease.

## Criteria

**P12 (exponent of relaxation).** Used are relaxation tests on Grade 91 or another steel with 9 to 12 % Cr for which the stress is given against time. n_r is the slope of ln(−dσ/dt) against ln σ. The first part of a test, until the stress has decreased by 5 %, is not used, because deformation from loading is not separated there. If the source gives only a fitted equation, n_r follows from it within its range.

- P12a: where the exponent of the minimum creep rate of the same steel at this temperature is below 8, theory A and B with n_i from the increments of stress require n_r ≥ 10, unless the creep curve at the same stress and state has a slope above (n_i − n_r) E/σ. If n_r is equal to the exponent of the minimum creep rate within two standard errors, the state follows the stress during relaxation, and n_i of the T91 tube does not apply.
- P12b: n_r shows no trend with stress within two standard errors. This is the prediction from the increments of stress, which showed none.

**P13 (activation energy at constant state).** If relaxation tests at two or more temperatures on one material are available, Q_i is determined at equal stress. Description (v) of the earlier draft requires Q_i = Q₀, which is 779, 819 and 669 kJ/mol for pipe, tubes and plates. It is excluded if Q_i is more than two standard errors below 669 kJ/mol. A strength at constant state that is proportional to the elastic modulus requires ΔQ_i/Δn_i = θ_μ = 6 kJ/mol.

**P14 (common rate factor).** For the minimum creep rates and the times to rupture of one product of Grade 91 at the same stress, the two activation energies are compared. A common factor D(T) is excluded if they differ by more than two standard errors. If the source gives only fitted equations, the result is an indication.

**Each data set that is found is listed,** also if it is not used, with the reason. No value is used outside the range of its tests.

## First amendment: P92 pipe at 650 °C, and a second method

**Order of work.** The criteria P12 to P14 were committed before the search for relaxation tests. The tests of Khayatzadeh et al. (2017) on a P92 pipe at 650 °C were then read: six tests at constant load between 40 and 170 MPa and four relaxation tests with elastic follow-up. The method below was derived after n_r of these tests had been seen. Its application to P92 is therefore not a blind test. Its application to any further steel is one, because the criterion P15 is committed before further data are searched for.

**P12b is not satisfied.** n_r is not constant. It decreases with decreasing stress.

**Method of equal state.** Let one variable X describe the microstructure, R = f(σ, T, X), and let f be strictly monotonic in X. If a relaxation test and a test at constant stress have the same temperature, the same stress and the same creep rate, they have the same X at these moments. The slope (d ln R/dε)_c of Theorem 2 is then that of the measured creep curve, and

  n_i = n_r + (Zσ/E)(d ln R/dε)_c .

Corollary: if the creep rate of the relaxation test is equal to a stationary creep rate at the same stress, n_i = n_r.

**P15.** For 9 to 12 % Cr steels for which relaxation tests and creep curves at constant stress of the same heat are found:

- a. n_i from the method of equal state is between 8 and 16 at every intersection within both measured ranges. This is the range of the values of T91 from increments of stress (9.7 to 14.3) extended by two standard errors of about 15 %. A value of n_i equal to n_m within two standard errors, where n_m is below 8, rejects the conclusion that the microstructure follows the stress with a delay.
- b. Intersections at the same stress and temperature with different relaxation tests give the same n_i within two standard errors. Otherwise one state variable is not sufficient.
- c. An intersection is used only if the creep curve there has at least five measured points at shorter and five at longer times, and the relaxation test at least five points within a factor of 1.3 of the stress. Other intersections are listed and not used.

## Second amendment: further sources and order of work

- After P15 had been committed, three sources for Grade 91 were found and read: a plate of NML with relaxation and creep tests, seven relaxation tests of JAEA, and tests of JRC.
- None contains an intersection that satisfies P15c. For the plate of NML at 600 °C and 100 MPa, the creep curve has only three points before the time of equal rate.
- Theorem 9 (two relaxation tests) was derived after the curves of JAEA had been seen. The result for 550 °C is therefore not a test of a prediction.
- The local fit of a power law within a factor of 1.3 of the stress, and the two other ranges used (1.2 and 1.35), were chosen after the data had been read. The program gives the results for factors between 1.1 and 1.5.
- P13 does not fix how values from several sources are combined. They are given individually.

## Third amendment: time scales of creep and of the change of microstructure

**Order of work.** Two independent reviewers examined the first version. One of them found that source [2] (JAEA) contains a table of individual creep tests on Mod. 9Cr-1Mo steel with the steady-state creep rate and the time to rupture. It had been overlooked. Criterion P14 is evaluated with it as written, for each heat separately.

**Comparison of descriptions.** It was formulated after the tests of [2] had been seen. ln R and ln(R t_r) are described together, where t_r is the time to rupture:

ln R = a_h − Q_D/(R_g T) + 3 ln σ + φ(ln σ − ln s(T)), ln(R t_r) = b_h − ΔQ/(R_g T) + ψ(ln σ − ln s(T)).

a_h and b_h are constants of the heat h. φ and ψ are polynomials. s(T) is proportional to the elastic modulus, or has a free constant θ. By Theorem 6, one factor D(T) for creep and for every change of the microstructure requires ΔQ = 0.

**P17 (independent data), fixed before the search.** Used is a data set of another laboratory with the minimum creep rate and the time to rupture of at least 15 tests on one heat or product of a steel, at three temperatures or more. One factor D(T) with a strength proportional to the modulus is excluded if ΔQ differs from zero by more than two standard errors in the regression of ln(R t_r) on ln(σ/E) and 1/T. The prediction from [2] is ΔQ > 0. ΔQ < 0 by more than two standard errors, or ΔQ = 0 within two standard errors with an error below 30 kJ/mol, contradicts it. For austenitic steels no prediction is made.

## Fourth amendment: evaluation after two reviews

No criterion is changed. The list contains what differs from the text above or was chosen after the data had been seen.

- P12a and P12b are evaluated as written for P92. Both are not satisfied.
- P13 is not evaluated. It requires an activation energy at constant state, and no pair of relaxation tests at two temperatures is known to be in the same state.
- P14 is evaluated for each heat of [2] with at least ten tests at two temperatures or more. One factor is excluded for four of six, if the strength is proportional to the modulus.
- P15b does not follow from the theory if the two relaxation tests are in different states. Its outcome is reported without a conclusion on the number of variables.
- The crossing of relaxation curves is evaluated for all nine pairs of tests of [2] at one temperature. Equal rates are determined from the local fits, for rates with a standard error of ln R below 0.3, with points after 0.3, 1 and 10 h and with five widths of the fit. These choices were made after the curves had been read. The criterion for a result is that it holds for every choice.
- The condition of P12 on the first 5 % of the decrease of stress is not applied to the crossings. The first time replaces it.
