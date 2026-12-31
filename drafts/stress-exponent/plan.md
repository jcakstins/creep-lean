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
