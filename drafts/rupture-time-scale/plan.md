# Plan: time scales of creep and of rupture

**Question.** Constitutive equations for creep with damage or softening usually contain one thermally activated factor D(T). It multiplies the creep rate and every rate of change of the microstructure. Do the minimum creep rate R and the time to rupture t_r of steels agree with one factor?

## Statements, written before the proofs

- **A (one factor).** All rates have the common factor D(T), and the stress enters only through its ratio to one characteristic strength s(T). Then R t_r is a function of σ/s(T) only.
- **B (one factor, apparent values).** Under A, the difference ΔQ of the apparent activation energies of R and 1/t_r at equal stress is θ Δn, where Δn is the difference of the apparent exponents and θ the temperature dependence of ln s. ΔQ/Δn has one value at each temperature, independent of the stress. If s is proportional to the elastic modulus, ΔQ = 0 at equal σ/E.
- **C (Monkman–Grant relation).** Let t_r = C R^(−m) with one C and one m at two temperatures with different D. Under A, m = 1.
- **D (two factors).** Creep has the factor D₁(T), and the change of the state up to rupture has the factor D₂(T). Then at equal σ/s the activation energies of R and 1/t_r are those of D₁ and D₂. One Monkman–Grant relation for all stresses and temperatures requires that the ratio of the exponents and the ratio of the activation energies are both equal to m.

## Order of work

1. The tests on Mod. 9Cr-1Mo steel of JAEA gave ΔQ > 0 (criterion P14 of the draft [`strength-evolution`](../strength-evolution/plan.md)).
2. Criterion P17 was fixed there. The search then led to the fits of NIMS for Grade 91 and to a compilation of creep tests. The first evaluation of the compilation gave ΔQ > 0 for type 316 steel. For austenitic steel no prediction had been made.
3. This plan is written after step 2 and before further data are searched.

## Criterion P18 for further data, fixed before the search

Used is every further data set that is found with the minimum creep rate and the time to rupture of at least 15 individual tests on one heat (or one product, if the heat is not given) of a steel, at three temperatures or more, without irradiation and cold work, in a range of temperature without transformation to austenite and below 800 °C. ln(R t_r) is regressed on ln(σ/E) and 1/T.

- **Prediction:** ΔQ > 0 by more than two standard errors.
- **Contradiction:** ΔQ < 0 by more than two standard errors, or ΔQ equal to zero within two standard errors with a standard error below 30 kJ/mol.
- Every data set found is reported, also if it contradicts the prediction.
