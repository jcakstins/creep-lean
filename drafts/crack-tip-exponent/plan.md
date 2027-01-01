# Stress exponent at the tip of a crack in a creeping steel whose microstructure changes

**Status: plan.** Written before any calculation on a crack and before data on crack growth were searched for.

## Question

The stress exponent n enters the fields at a crack tip (HRR field of a stationary crack, Hui-Riedel field of a growing crack), the
constants of C*, and the condition n ≥ 3 of the draft [`crack-tip-energy`](../crack-tip-energy/record.md). It is taken from minimum creep
rates, which is n_m. At constant microstructure the exponent is n_i, which is 2 to 3 times as large in P92 at 650 °C and 60 to 80 MPa under
the conditions stated in [`strength-evolution`](../strength-evolution/record.md). Which of the two applies to a material point that
approaches the tip of a growing crack?

## Definitions

- R is the creep rate and ε the accumulated creep strain of a material point since a reference point on its path.
- **Adapted rate** R_a(σ): the rate at which creep at the constant stress σ neither hardens nor softens the material. n_m is its exponent.
- **Excess** L = ln(R/R_a(σ)): logarithm of the ratio of the creep rate to the adapted rate at the same stress. L = 0 is an adapted
  microstructure.
- **Adaptation strain** 1/h: at constant stress, L decreases at a rate of at least h L per unit of creep strain.

## Statements to be proved

Theorem 1 of `strength-evolution` holds along the path: d ln R = n_i d ln σ + (d ln R)_c. No number of state variables is assumed.

- **A (bounds).** Let the stress not decrease along the path, let n_i lie between the exponent of R_a and N, and let creep at constant
  stress not harden the material below R_a and not soften it above R_a. If R ≥ R_a at the start, then R_a(σ) ≤ R ≤ R_0 (σ/σ_0)^N at every later point.
- **B (constant state for small strain).** If in addition hardening per unit of creep strain is at most H and n_i ≥ n, then
  R ≥ R_0 (σ/σ_0)^n exp(−H ε). For H ε much smaller than 1 the exponent at constant state applies.
- **C (adapted state for large strain).** If ln σ increases by at most κ per unit of creep strain and the adaptation strain is at most 1/h,
  then L ≤ max(L_0, (N − m) κ/h), where m is the smallest exponent of R_a. For h/κ much larger than N − m the minimum creep rate applies.
- **D (crack).** For a crack that grows at the speed v, the creep strain per unit of ln σ at the distance r ahead of the tip is R r/(p v), if σ
  is proportional to r^(−p). The number that decides is Π = h R r/(p v). In the zone in which elastic and creep strain rates are of
  the same order (Hui-Riedel field), R r/v is of the order σ/E, so that Π is of the order h σ/E.

## Attempts to refute the statements

1. Integrate laws with one and with two state variables along paths with increasing stress and check A, B and C.
2. Look for a law with overshoot (R below R_a), where A must fail because its condition fails.
3. Solve the field of a growing crack in anti-plane shear with a law that has n_i = 10 and a smaller exponent of R_a, and compare the
   exponent along the line ahead of the tip with A to C.

## Use with data

1. h from the creep curves of P92 at 650 °C in `strength-evolution/data`, in the range of stress measured there only.
2. Crack growth rates of P92 at 650 °C with C* from an open source. Π at the distances at which the stress is within 40 to 170 MPa.
3. **Criterion P16, fixed now.** Π > 10 (N − m): the exponent of the minimum creep rate applies. Π < 0.1: that at constant state applies. Between
   these limits neither applies, and no single exponent describes the field.
