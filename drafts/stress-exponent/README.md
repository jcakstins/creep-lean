# Why the stress exponent of steel is about 10 and not 3

**Draft.** Not a paper of the series and not sealed. The theorems are proved in Lean and the numbers come from programs.
Reviewers who start from nothing are reading it now.

**Question.** Twice the stress makes a steel creep about a thousand times faster: its stress exponent n is about 10. Dislocations that only push each other, and move
in proportion to the force on them, give n = 3 ([draft `creep-exponent`](../creep-exponent/README.md)). Where do the other seven powers come from?

**Answer, as far as it goes.** The measurements suggest that the 10 is not a constant of steel but a passage. At a low stress something in the steel holds its dislocations. Type 304 at 593 °C and 69 to 117 MPa creeps thousands of times more slowly than pure γ-iron would (Table 3).
As the stress rises the dislocations get free, and the steel catches up. While it catches up, the exponent is high. Its mean follows from how much the steel catches up with σ³, and over how wide a range of stress. Somewhere in the range n has at least this value (Theorem 7).

- **At low stress n is lower.** It is between 1 and 7.2 in the lower range of stress in all steels of Table 9, and 3.1 and 5.4 in the two casts of Type 304 that were tested at two low stresses under 115 MPa and gave a rising rate (Table 3).
- **What holds the dislocations weakens quickly with temperature, if heat does not help them to pass it.** In Types 304 and 316 its strength then falls at least four times faster than the elastic modulus. This takes k = 3 and the diffusion energy of iron, 280 kJ/mol. Other choices give about three times or more (Table 7).
  So an obstacle that is only elastic, such as a particle that does not change, needs help from heat. The simplest form of this help, with a constant prefactor, does not fit the best-measured heat of Type 316.
- **What it is, is not known.** So the 10 of a given steel cannot be calculated here. The one attempt to do so failed (P8).

| File | Content |
|---|---|
| [`StressExponent.lean`](StressExponent.lean) | The theorems, each applied to a case with numbers |
| [`plan.md`](plan.md) | The tests and what counts as a pass, written before each was run |
| [`compare.py`](compare.py) | The tests: all tables but Table 11 |
| [`two_speeds.py`](two_speeds.py), [`two_speeds.c`](two_speeds.c) | The simulation: Table 11 |
| [`data`](data) | The measurements, with their sources |
| [`theory.html`](theory.html) | The main results with drawings that can be changed. Open it in a browser |

## What came out of the tests

Eight rules were written down before the data were used for them, or it is said where not. **Table 1:**

<!-- verdict -->
| Rule | Question | Result | Verdict |
|---|---|---|---|
| **P1** | Does n rise or fall with the stress? | It rises in 12 of 23 groups of tests | **undecided** |
| **P2** | Two fast tests predict a slow one. Median error below 0.5 in log₁₀ | Threshold: no creep at all. Heat: 0.9. Spread: 1.6 | **all three fail** |
| **P3** | Type 316: Q at n = 3 within 60 of 280 kJ/mol. θ within a factor 2 of the tensile strength's | Q = 305 ± 47 at n = 3, with θ = 26 ± 8 (θ = 30.3 ± 1.5 if Q is set to 280). The strength's θ: Table 10 | **first half passes, second fails at two of three pairs** |
| **P4** | Higher n goes with higher Q, in two ranges of stress | In 7 of 7 materials from 4 sources, p = 0.008 | **passes** |
| **P5** | The line of Theorem 3 predicts Q at the low stress. Median error below 60 kJ/mol | 109 kJ/mol. The simple rules: 209 and 169 | **fails** |
| **P6** | Type 316: θ above 3 times that of the modulus | 5.2 to 8.6 times | **passes: such an obstacle needs help from heat** |
| **P7** | A barrier needs one prefactor A at all temperatures | Heat HEDL2990: log₁₀ A differs by 4.4 ± 1.0, which is 4.4 standard errors | **out for this heat, but no test, see plan.md** |
| **P8** | At its tensile strength the steel creeps like pure iron. Median error below 0.5 | 0.87, too fast in 23 of 25 groups. n = 10 for all: 0.32 | **fails** |
<!-- end of verdict -->

Most of the ideas failed. What is left is less than was hoped for, and it is the part to build on.

## Statements

R is the creep rate, σ the stress, T the temperature in kelvin and R_g the gas constant. n is the exponent, ∂ ln R/∂ ln σ. Q is the apparent activation energy at a constant
stress, R_g T² ∂ ln R/∂T. For a strength s(T), the number θ says how fast it falls with temperature:

```math
\theta = -R_g T^2\,\frac{d\ln s}{dT}
```

At 600 °C, θ = 30 kJ/mol means that the strength falls by 0.47 % per kelvin. For the elastic modulus of these steels θ is about 5.

**Theorem 1 (what a rate can look like).** The steel has strengths τ₁, τ₂, … and lengths l₁, l₂, …, and an elastic modulus μ. Suppose for every c > 0:
(a) c times the stress and the strengths with 1/c of the lengths, at the same modulus, makes creep c^(m+2) times faster. This is Theorem 1 of the draft `creep-exponent`, with the conditions given there.
(b) c times the stress, the strengths and the modulus, at the same lengths, makes it c^m times faster. This is an assumption of this draft. Then for every positive stress and modulus

```math
R = \frac{\sigma^{m+2}}{\mu^2}\;F\!\left(\frac{\sigma\,l_1}{\mu},\ \frac{\sigma\,l_2}{\mu},\dots,\ \frac{\sigma}{\tau_1},\ \frac{\sigma}{\tau_2},\dots\right)
```

For a speed proportional to the force m = 1, and σ³ is left if F is constant. The Burgers vector b is fixed and not written, so a length l acts like the strength μb/l. A single mobility is a factor in front and is not written either. With two of them, for glide and for climb, F also depends
on their ratio, and this can change with temperature. A stress that belongs to heat, kT over a volume, has to be on the list of strengths.

**Theorem 2.** Let R = D(T) σ^k F(σ/s₁(T), σ/s₂(T), …), where ln F has a total derivative. Let β_j be the exponent of F in σ/s_j. Then n = k + Σ β_j and Q = Q_D + Σ β_j θ_j, where Q_D is the activation energy of D(T).

**Theorem 3 (the line).** With one strength, whatever F is,

```math
Q - Q_D = \theta\,(n - k)
```

**Theorem 4 (several strengths).** Let n > k, and let no β_j be negative: a higher strength never makes creep faster. Then (Q − Q_D)/(n − k) is not above the largest θ_j and not below the smallest, among those with β_j > 0.
So at least one strength falls at least as fast as this ratio says. The theorem needs the form of Theorem 2: temperature acts only through D and the strengths. It says nothing about a barrier that heat helps to pass. That is Theorem 5.

**Theorem 5 (a barrier).** Heat can help to pass an obstacle. Let R = A D(T) σ^k exp(−ΔG/(R_g T)) with ΔG = ŝ(T) v g(σ/ŝ(T)), where A and v are constants, and θ belongs to ŝ with R_g T + θ > 0. Then, whatever g is,

```math
\frac{\Delta G}{R_g T} = \frac{Q - Q_D - \theta\,(n-k)}{R_g T + \theta}
```

So n, Q and R at one stress and temperature give A. If the values from different temperatures differ, there is no such barrier with this k, Q_D and θ.

**Theorem 6 (between two laws).** Two laws of creep, with n₁, Q₁ and n₂ ≠ n₁, Q₂ where they are equally fast. The stress at which they are equally fast changes with temperature like a strength with

```math
\theta = \frac{Q_2 - Q_1}{n_2 - n_1}
```

It needs total derivatives of both, and that this stress is differentiable in T. This is the slope of the boundary between two fields in a deformation-mechanism map, and it is known.

**Theorem 7 (the passage).** Let R/σ^k be p₁ at the stress σ₁ and p₂ at the higher stress σ₂, and let n exist from σ₁ to σ₂. Then at some stress between them

```math
n = k + \frac{\ln(p_2/p_1)}{\ln(\sigma_2/\sigma_1)}
```

This is the mean exponent of the range. The highest one can be far above it. For example, if the rate over σ³ rises 10 000 times from 69 to 241 MPa, the exponent is above 10 somewhere on the way.

**Theorem 8 (places of many strengths).** Let a place of strength s creep with σ^k φ(s/σ), and let the number of places with strengths near s go as s^(β−1) for all s from 0 to ∞. Then the sum of their rates goes as σ^(k+β), whatever φ is, if ∫ u^(β−1) φ(u) du is finite and not zero.
Places that are only slowed by a constant factor make it infinite. For them Theorem 11 takes its place.

**Theorem 9 (several ways to creep at once).** The rates add up. Then n is the mean of the single exponents, weighted by the rates, and dn/d ln σ is the mean of the single slopes plus the variance of the exponents. So power laws that act side by side
give an exponent that never falls as the stress rises.

**Theorem 10 (two known mechanisms).** With a threshold s, 0 < s < σ, and R ∝ (σ − s)^k, k > 0, the exponent is kσ/(σ − s) and falls as the stress rises. With R ∝ σ^k sinh(σ/s), s > 0, it is k + (σ/s) coth(σ/s) and rises.

**Theorem 11 (the passage that a spread makes).** Let the strongest place have the strength s_m. At a stress σ ≤ s_m the share (σ/s_m)^β of the places is free and creeps with σ^k. The others creep S > 1 times more slowly. The mean rate is then
σ^k times p + (1 − p)/S with p = (σ/s_m)^β, and

```math
n = k + \beta\,w,\qquad w = \frac{p\,(1-1/S)}{p\,(1-1/S) + 1/S}
```

So n lies between k and k + β. It is at least k + β/2 from the stress s_m (S − 1)^(−1/β) up to s_m, and near k far below. With β = 7 and S = 10 000 this is a range of 3.7 in stress. Above s_m all places are free and n = k.

**Table 2. Theorem 11 with k = 3 and β = 7.**

<!-- spread -->
| | σ = 0.1 s_m | σ = 0.2 s_m | σ = 0.3 s_m | σ = 0.4 s_m | σ = 0.5 s_m | σ = 0.7 s_m | σ = 1 s_m | mean from 69 to 241 MPa, s_m = 241 MPa |
|---|---|---|---|---|---|---|---|---|
| S = 100 | 3.0 | 3.0 | 3.1 | 4.0 | 6.1 | 9.2 | 9.9 | 6.7 |
| S = 1000 | 3.0 | 3.1 | 4.3 | 7.3 | 9.2 | 9.9 | 10.0 | 8.4 |
| S = 10000 | 3.0 | 3.8 | 7.8 | 9.6 | 9.9 | 10.0 | 10.0 | 9.6 |
<!-- end of spread -->

Theorems 7 and 10 are school calculus, and 2 and 3 are a short step from formulas in the literature (see below). They are here because the tests use them.

## Low stress: the exponent is lower, and creep is slow

**Table 3. Four casts of Type 304 at 593 °C, as received.** On the right the rate is divided by D μ b/(kT) · (σ/μ)³, the law of dislocations that only push each other with a constant of 1. The last column compares with the law of pure γ-iron [5], n = 4.5, measured at higher temperatures and continued to 593 °C.

<!-- low -->
| Cast | Exponents, from low to high stress | Rate over D μb/(kT) (σ/μ)³ | γ-iron would creep faster by |
|---|---|---|---|
| 414 | 8.9 (117 to 207 MPa); 15.1 (207 to 241 MPa) | 0.0043 (117 MPa); 0.12 (207 MPa); 0.77 (241 MPa) | 1.8e+04 times (117 MPa); 1.5e+03 times (207 MPa); 2.9e+02 times (241 MPa) |
| 796 | 3.1 (69 to 83 MPa); 10.3 (83 to 207 MPa); 1.0 (207 to 241 MPa) | 0.0046 (69 MPa); 0.0047 (83 MPa); 3.8 (207 MPa); 2.8 (241 MPa) | 7.5e+03 times (69 MPa); 9.7e+03 times (83 MPa); 47 times (207 MPa); 80 times (241 MPa) |
| 807 | 5.4 (69 to 110 MPa); 12.8 (110 to 207 MPa); 13.1 (207 to 241 MPa) | 0.0098 (69 MPa); 0.03 (110 MPa); 15 (207 MPa); 70 (241 MPa) | 3.5e+03 times (69 MPa); 2.3e+03 times (110 MPa); 12 times (207 MPa); 3.2 times (241 MPa) |
| 845 | -9.9 (97 to 110 MPa); 13.2 (110 to 207 MPa); 18.5 (207 to 241 MPa) | 0.0024 (97 MPa); 0.00047 (110 MPa); 0.29 (207 MPa); 3.1 (241 MPa) | 2.4e+04 times (97 MPa); 1.5e+05 times (110 MPa); 6.2e+02 times (207 MPa); 74 times (241 MPa) |
<!-- end of low -->

For cast 845 the slower test had the higher stress. That is scatter between bars.

**Table 4. P2: two fast tests at 207 and 241 MPa predict a slow one.** The last three columns are log₁₀(predicted rate/measured rate).

<!-- first -->
| Cast | Stress, MPa | n from there to 207 MPa | n from 207 to 241 MPa | threshold | heat | spread |
|---|---|---|---|---|---|---|
| 414 received | 117 | 8.9 | 15.1 | no creep | -0.6 | -1.6 |
| 414 reannealed, slow test received | 117 | 10.1 | 13.0 | no creep | +0.1 | -0.7 |
| 544 received, slow test unknown | 69 | 8.2 | 15.9 | no creep | -0.7 | -3.6 |
| 544 reannealed, slow test unknown | 69 | 8.5 | 14.2 | no creep | -0.2 | -2.7 |
| 796 received, slow test aged | 69 | 9.4 | 1.0 | +4.2 | - | +4.0 |
| 796 reannealed, slow test aged | 69 | 9.8 | 11.5 | no creep | +1.2 | -0.8 |
| 796 received | 69 | 9.1 | 1.0 | +4.0 | - | +3.9 |
| 796 reannealed, slow test received | 69 | 9.5 | 11.5 | no creep | +1.1 | -0.9 |
| 796 received | 83 | 10.3 | 1.0 | +3.8 | - | +3.7 |
| 796 reannealed, slow test received | 83 | 10.9 | 11.5 | no creep | +1.2 | -0.3 |
| 807 received | 69 | 9.7 | 13.1 | no creep | +0.7 | -1.6 |
| 807 reannealed, slow test received | 69 | 9.7 | 10.8 | no creep | +1.3 | -0.5 |
| 807 received | 110 | 12.8 | 13.1 | no creep | +0.9 | -0.1 |
| 807 reannealed, slow test received | 110 | 12.9 | 10.8 | no creep | +1.3 | +0.6 |
| 807 received, slow test unknown | 69 | 9.8 | 13.1 | no creep | +0.8 | -1.6 |
| 807 reannealed, slow test unknown | 69 | 9.9 | 10.8 | no creep | +1.4 | -0.4 |
| 845 received, slow test aged | 69 | 7.9 | 18.5 | no creep | -1.6 | -5.0 |
| 845 reannealed, slow test aged | 69 | 8.3 | 13.6 | no creep | -0.1 | -2.5 |
| 845 received | 97 | 9.3 | 18.5 | no creep | -1.1 | -3.0 |
| 845 reannealed, slow test received | 97 | 9.9 | 13.6 | no creep | +0.1 | -1.2 |
| 845 received | 110 | 13.2 | 18.5 | no creep | -0.0 | -1.4 |
| 845 reannealed, slow test received | 110 | 13.8 | 13.6 | no creep | +1.1 | +0.1 |
| 845 received, slow test unknown | 69 | 8.7 | 18.5 | no creep | -1.2 | -4.6 |
| 845 reannealed, slow test unknown | 69 | 9.1 | 13.6 | no creep | +0.3 | -2.2 |
| **Median size of the error** | | | | none | 0.9 | 1.6 |
<!-- end of first -->

**This matters in practice.** The last column is what happens when two fast tests are carried on to a low stress with a constant n. In 19 of the 24 rows the steel creeps faster than predicted, in the worst one by a factor of 10⁵. The two fast stresses are close to
each other, so scatter also makes this n uncertain. The rows are not independent: they belong to five casts.

## Temperature: what fails is the fixed obstacle

**Table 5. Type 316, two neighbouring temperatures.** Groups in which n and Q are known to better than 1 and 80 kJ/mol. The modulus gives θ at the same temperature.
± is one standard error from the scatter of the tests.

<!-- pairs -->
| Steel | °C | MPa | n | Q, kJ/mol | (Q - 280)/(n - 3) | the modulus gives | log₁₀ A of a barrier |
|---|---|---|---|---|---|---|---|
| 316H, ref. 16 | 593 and 649 | 207 | 7.5 ± 0.8 | 437 ± 61 | 34 ± 15 | 4.8 | 4.8 ± 2.2 |
| 316H, heat HEDL2990, ref. 16 | 538 and 593 | 298 | 10.1 ± 0.5 | 502 ± 23 | 31 ± 4 | 4.1 | 7.9 ± 0.9 |
| 316H, heat HEDL2990, ref. 16 | 593 and 649 | 266 | 10.3 ± 0.3 | 477 ± 16 | 27 ± 2 | 4.8 | 6.4 ± 0.6 |
| 316H, heat HEDL2990, ref. 16 | 649 and 760 | 141 | 7.9 ± 0.2 | 436 ± 12 | 32 ± 3 | 6.1 | 3.5 ± 0.4 |
| 316H, heat C, ref. 39 | 550 and 600 | 255 | 10.7 ± 0.9 | 557 ± 41 | 36 ± 7 | 4.2 | 9.3 ± 1.6 |
| 316H, heat C, ref. 39 | 600 and 650 | 184 | 10.3 ± 0.6 | 515 ± 38 | 32 ± 6 | 4.9 | 6.6 ± 1.3 |
<!-- end of pairs -->

**Table 6. The 20 casts of Type 304,** with one n and one Q for all and a level for each.

<!-- casts -->
| Type 304, 20 casts | n | Q, kJ/mol | (Q - 280)/(n - 3) |
|---|---|---|---|
| all °C | 12.5 ± 1.0 | 522 ± 36 | 26 ± 2 |
| 538 and 593 °C | 12.1 ± 0.9 | 440 ± 39 | 18 ± 3 |
| 593 and 649 °C | 11.9 ± 0.9 | 583 ± 35 | 34 ± 2 |
<!-- end of casts -->

- **By Theorem 4, at least one strength in these steels has θ of at least about 30 kJ/mol,** 18 for Type 304 between 538 and 593 °C. The modulus gives 4 to 6. This needs all of the following: heat acts only through one diffusion coefficient and through the strengths,
  Q_D is 280 kJ/mol, k = 3, a higher strength never makes creep faster, and the structure of the steel is the same at both temperatures when the rate is lowest. (Q_D belongs to D/(Tμ²), which is 1 to 4 kJ/mol more. This is included in the last column of Table 5, but not in the ratio.)
- **Other choices of k and Q_D do not change this much.** In Table 7 the smallest value is 2.9 times that of the modulus.

**Table 7. θ in kJ/mol from the pairs of Table 5 and the last two rows of Table 6, for other k and Q_D.**

<!-- choices -->
| | k = 2 | k = 3 | k = 4.5 |
|---|---|---|---|
| Q_D = 250 | 19 to 35 (4.6 to 8.5 times the modulus) | 21 to 41 (5.1 to 9.6 times the modulus) | 25 to 61 (6.1 to 12.8 times the modulus) |
| Q_D = 280 | 16 to 32 (3.9 to 7.6 times the modulus) | 18 to 36 (4.3 to 8.6 times the modulus) | 21 to 51 (5.2 to 10.7 times the modulus) |
| Q_D = 320 | 12 to 27 (2.9 to 6.5 times the modulus) | 13 to 31 (3.2 to 7.4 times the modulus) | 16 to 38 (3.9 to 9.2 times the modulus) |
<!-- end of choices -->

- **An elastic obstacle that heat helps to pass can look the same at one pair of temperatures.** A barrier of 150 kJ/mol · (ŝ/ŝ₀)(1 − σ/ŝ), with an elastic ŝ of 1000 MPa, has n = 10.4 and (Q − 280)/(n − 3) = 26 at 365 MPa and 621 °C. A reviewer found this case.
  To tell the two apart takes three temperatures or more, and the last column of Table 5 is this test.
- Type 304 has no molybdenum added and shows about the same θ as Type 316, 26 ± 2 against 30 ± 2. So molybdenum is not needed to explain it.
- **A barrier with a constant A is out for heat HEDL2990,** with k = 3, Q_D = 280 kJ/mol and a height proportional to the modulus. The three values of log₁₀ A in the last column fall with temperature, and the first and the last do not agree. For heat C they agree within their errors.

**All tests of a steel at once.** Each column is a description with one curved line for all temperatures (the first with a straight one). The number says how much worse it is than the best one, in AICc. A difference of 10 is clear. **Table 8:**

<!-- curves -->
| Steel | Tests | Q and n constant | strength that follows the modulus | strength with a θ of its own | barrier, A constant |
|---|---|---|---|---|---|
| 316H, ref. 16 | 33 | 0 | 7 | 3 (θ = 40) | 0 |
| 316H, heat 55320, ref. 16 | 13 | 2 | 0 | 4 (θ = 22) | 6 |
| 316H, heat HEDL2990, ref. 16 | 39 | 26 | 91 | 0 (θ = 30) | 30 |
| 316H, heat USS 373, ref. 16 | 16 | 0 | 7 | 4 (θ = 29) | 5 |
| A709, heat 58776, ref. 2 | 22 | 0 | 21 | 4 (θ = 41) | 2 |
| A709, ref. 35 | 25 | 3 | 0 | 3 (θ = 4) | 1 |
| 316H, heat C, ref. 39 | 32 | 0 | 43 | 3 (θ = 34) | 4 |
<!-- end of curves -->

One strength with a θ of its own is clearly best for the heat with the most tests over the widest range, HEDL2990. For the others a constant n and a constant Q are as good. A strength that follows the modulus is clearly out in three
of the seven.

## Two ranges of stress in other materials

**Table 9. n and Q at a low and at a high stress.** θ is that of the stress between the two ranges, from Theorem 6. No value of Q_D is needed for it. Q in kJ/mol. The last column is the error of rule P5 in kJ/mol.

<!-- ranges -->
| Material | Rule | n and Q at low stress | n and Q at high stress | θ of the stress between them | the modulus gives | error of P5 |
|---|---|---|---|---|---|---|
| 1.25Cr-0.5Mo steel | counts | 4, 420 | 10, 670 | 42 | 5 | -109 |
| 316H, Kloc | counts | 1, 140 | 7, 420 | 47 | 6 | +70 |
| P91, Kloc | counts | 1, 133 | 12, 537 | 37 | 7 | +54 |
| Grade 91 tube, NIMS | counts | 5.53, 528 | 14.56, 737 | 23 | 6 | -171 |
| Grade 91 plate, NIMS | counts | 5.62, 520 | 12.73, 642 | 17 | 6 | -164 |
| Grade 91 pipe, NIMS | counts | 7.16, 596 | 15.22, 706 | 14 | 6 | -190 |
| CrMnFeCoNi, Cao | counts | 5.5, 268 | 11.45, 380 | 19 | - | +57 |
| 316H, NIMS data | seen before the rule | 4, 270 | 13, 730 | 51 | - | - |
| 316, 600 to 800 °C | constant stress not said | 6, 377 | 9, 505 | 43 | 6 | - |
| 2.25Cr-1.6W steel | n and Q not paired | 6, 300 | 13, 535 | 34 | 6 | - |
| CrMnFeCoNi, Kang | second hand | 2.9, 242 | 5.85, 312 | 24 | - | - |
| CrMnFeCoNi with oxides | second hand | 1.8, 210 | 13.2, 580 | 32 | - | - |
| Al7.5(CrMnFeCoNi)92.5 | second hand | 1.9, 258 | 4.55, 348 | 34 | - | - |
| HfNbTaTiZr | one Q for both | 2, 273 | 4.2, 273 | 0 | - | - |
| TaMoTiCrAl | one Q for both | 4.3, 390 | 18.7, 390 | 0 | - | - |
<!-- end of ranges -->

In the eight materials for which the modulus is given, the stress at which the exponent rises falls faster with temperature than the modulus: θ is 14 to 47 kJ/mol against 5 to 7. In five others it is 19 to 51. For the last two the source gives one Q for both ranges.
So the passage opens sooner when it is hot, much sooner than an elastic obstacle would allow that heat does not help to pass. This takes n and Q to be constant from the middle of each range to the stress between them.

The line of Theorem 3 does not hold from one range to the other (P5). In Grade 91 (NIMS) Q stays between 520 and 600 kJ/mol in the lower range, where the line asks for 350 to 410. So the law at a low stress is not
always that of self-diffusion with n = 3, and one strength is not the whole story. In the upper range of P91 (Kloc) Q first rises to 644 kJ/mol and then falls to 375 at 275 MPa. One strength with a constant θ gives this only if n falls as much, which was not looked at.

**Table 10. P3: the tensile strength of Type 316 against the θ of heat HEDL2990.**

<!-- tensile -->
| °C | tensile strength, MPa | its θ | θ from creep |
|---|---|---|---|
| 538 and 593 | 437 and 407 | 7 | 31 |
| 593 and 649 | 407 and 366 | 13 | 27 |
| 649 and 760 | 366 and 243 | 29 | 32 |
<!-- end of tensile -->

Between 649 and 760 °C the tensile strength falls as fast as the strength that controls creep. There a tensile test is itself a fast creep test. At lower temperatures it falls more slowly.

## A model that has a passage

The simulation of the draft `creep-exponent` has edge dislocations that push each other, glide, climb and annihilate. Here each has two speeds. While the force on it is not above b s, it is held and moves 100, 1000 or 3000
times more slowly. Above, it is free. All lengths go as 1/σ, so nothing else is fixed, and creep rate/σ³ can only depend on σ/s.

**Table 11.** n is the exponent between this line and the one above. ± is one standard error.

<!-- two speeds -->
<!-- end of two speeds -->

- The exponent is near 3 at both ends. In between it rises far above 10.
- The passage is narrow: most of it lies between 0.5 and 0.8 of the strength. The stresses around the other dislocations differ from place to place, and one could think that they blur the passage. They do so only a little.
- **In this model one strength gives too high an exponent, not too low.** Another law of one strength can give 10, for example σ³ sinh(σ/s) at σ = 7 s (Theorem 10).
- **Places of many strengths make the passage wider.** With Theorem 11 and β = 7, n is near 10 just below the highest strength and falls to 3 far below it (Table 2). This is a possible explanation. The share of weak places, (s/s_m)⁷, has not been measured.
  The three constants would have to be fitted, so the formula describes and does not predict. It also takes each place to feel the same stress.

The two speeds are put in and not derived. The slowness is of the size seen in Table 3.

## Not known, not checked

- **What the strength is.** If heat does not help, it has to fall with θ of about 30 kJ/mol, 0.3 eV for each atom. Atoms that gather at dislocations would give this if they were bound with that energy, if the strength were proportional to their number, and while few of the places are filled. Particles that are fewer
  and larger at higher temperatures could give it too. Neither was tested.
- **The 10 is not derived.** Theorem 7 turns its mean into two other numbers, and neither is calculated here for a steel.
- **Q_D = 280 kJ/mol is assumed** for the rate-controlling diffusion. If chromium or molybdenum atoms control the climb, or if dislocation cores do, it is another number.
- **The minimum creep rate is not a steady rate.** Particles grow during a test of years. A slow test is also an old steel. Part of the passage can be this and not the stress.
- **Seven materials from four sources** are few for P4. Three of them are products of one steel from one source, and their n and Q come from its fits.
- **Grain boundaries.** The source of the first steel in Table 9 suggests that boundaries slide at a low stress. This would be another law and not held dislocations.
- **The units of references 39 and 48.** The data set says % per hour. Read so, 1 % of creep at 200 MPa and 625 °C would take ten million hours. In 1/s they agree with the other tests, so 1/s is taken here. n and Q do not depend on it, but A does. The two
  original papers were not opened.

## Is this new?

About 20 searches. "Not found" does not prove that it does not exist.

- **Known:** the law σ³ [1]; that high n and high Q come together, and that a friction stress that falls with temperature explains most of the excess of Q in 25Cr-35Ni steels [2]; formulas for a threshold and the modulus from which a line follows in one step [3];
  that dividing by the tensile strength removes most of the excess [4]; the slope between two fields [5]; that solute atoms, molybdenum above all, may explain Q in Type 316 [6].
- **Not found:** Theorem 3 for any F, Theorem 4, Theorem 5 as a test of A, the comparison of θ over so many materials, and the simulation.

## Sources

1. J. Weertman, J. Appl. Phys. 28 (1957) 362, and M. Zaiser, S. Sandfeld 2014, https://arxiv.org/abs/1404.0230
2. Y. Kondo, T. Matsuo, R. Tanaka 1985, Tetsu-to-Hagané 71, 1002, https://doi.org/10.2355/tetsutohagane1955.71.8_1002
3. D. C. Dunand, A. M. Jansen 1997, Acta Mater. 45, 4569, https://dunand.northwestern.edu/pdf/Dunand1997b.pdf
4. M. Whittaker, M. Evans, B. Wilshire 2012, Mater. Sci. Eng. A 552, 145, https://doi.org/10.1016/j.msea.2012.05.023
5. H. J. Frost, M. F. Ashby, Deformation-Mechanism Maps, 1982, https://defmech.engineering.dartmouth.edu. Table 8.1 also gives the modulus, self-diffusion and the law of γ-iron.
6. R. Sandström, Basic Modeling and Theory of Creep of Metallic Materials, 2024, https://doi.org/10.1007/978-3-031-49507-6

**Data.** Type 316, 316L and A709: the data set https://doi.org/10.24435/materialscloud:99-xr (CC BY 4.0), cut to the uniaxial tests of austenitic steels with a creep rate. Tests that it has twice are taken once. Reference 16 is https://doi.org/10.2172/711239.
Type 304: see `series/papers/part-9-probabilistic-creep/numerics/src/part9/steel.py`. Tensile strengths: ORNL-5285, equations 17 and 19. Table 9: `data/literature.csv`.

**Left out of Table 9,** with the reason: hardmetals (Q after dividing by the modulus), copper (no n at the high stress), aluminium with Al₂O₃ particles (n not given for each stress), Type 304 and 316 fits of ORNL (the formula has one Q), zirconium alloys, Pb, Mg, Zn and Ni
(split by temperature or by phase), P91 of 1997 (no n; Q falls from 850 at 100 MPa to 350 at 400 MPa).

## What was wrong on the way

1. The first idea was that a barrier explains the high exponent. It misses its own rule (P2), and fails for the best heat (P7).
2. "n − 3 and Q − Q_D lie on one line from low to high stress" was expected to hold in all materials. It does not (P5).
3. For one cast the exponent worked out from the rate of γ-iron at the tensile strength was 9.3, close to the measured one. Over 25 groups this was chance (P8).
4. The data set has 32 tests twice. They were counted twice in the first count of P1, which was 12 of 24. No verdict changed.
5. The data set has a test at 223.6 °C among tests at 538 °C and above, of the same group. It looks like a wrong entry. It is in `data/database.csv` but no result uses it, now or before.
