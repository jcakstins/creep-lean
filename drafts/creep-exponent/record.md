# An exact balance for the stress exponent of dislocation creep

This is the record of the work, with its methods and evaluations as they were made. The [textbook](../textbook/README.md) presents the results as they stand, and a later change of the textbook is not repeated here.

**Draft.** Not a paper of the series and not sealed. The theorems are proved in Lean and the numbers come from a
program. Three reviewers who started from nothing read it, and none of them could break the four theorems. All found sentences in the text that claimed too much, or
a definition that was not good enough. These are corrected and listed at the end. Nobody has reviewed the last corrections.

A Type 316H steel at 550 °C creeps with a stress exponent of n = 10.18 in the
[calculation of this repository](../crack-life-bound/example.py): twice the stress makes it creep about a thousand times faster. Dislocations that only
push each other elastically, with no fixed length or strength, that move in proportion to the force on them, and whose density goes as the square of the stress, give n = 3. How can a material have a higher
exponent? The answer here is an exact balance: the excess of n over 3 equals the exponents of the fixed lengths of the material minus those of its fixed strengths. It holds if creep is steady, if
the speed is proportional to the force, if nothing happens at a fixed rate, and if every fixed length and strength is counted, except the elastic modulus and the Burgers vector as a factor.

This is dimensional analysis, carried through for moving, appearing and vanishing dislocations. The scaling behind it is known [1], and an expert would expect the balance. What is added
is the balance as an equation, a list of conditions that is enough, and the proof in Lean from the equations of motion.

| File | Content |
|---|---|
| [`CreepExponent.lean`](CreepExponent.lean) | Contents of the Lean files in `CreepExponent/`: definitions, all theorems, elastic edge dislocations, a wall of dislocations with cases with numbers |
| [`dislocations.c`](dislocations.c) | A simulation of gliding, climbing, created and annihilated dislocations |
| [`sum_rule.py`](sum_rule.py) | The balance in the simulation, Tables 1 to 3 |

## The idea

The stress around a dislocation falls as 1/distance. So take a picture of moving dislocations, make it half as large,
and double the applied stress. Every force doubles, and the small picture moves exactly like the large one, only
faster. If the speed is proportional to the force, everything is four times as fast: each dislocation is twice as fast and has half the
distance to go. There are four times as many per area. The creep rate is 2 · 4 = 8 = 2³ times as high.

This only works if everything in the picture can shrink. A particle spacing, a grain size, the distance at which two
dislocations annihilate or a friction stress does not follow the stress. So it breaks the picture, and the exponent
can differ from 3. The point of this draft is the exact relation between n and the exponents of these quantities.

## Statements

**What is modelled.** Straight parallel dislocations in a square cell of side L that repeats. Each has a place, and may have
further coordinates that are lengths, such as the distance it has glided. Each moves at a velocity that may depend on all others. At
separate moments an event may happen: dislocations appear or vanish. An event may have a slip, a Burgers vector times a length. The plastic strain is

strain = (Σ Burgers vector × displacement + Σ slip of the events) / L².

All random numbers are drawn at the start and used up by the events.

**Conditions.**

1. **Everything is listed.** The velocities, the rules for events and the start depend on the stress σ, on L, and on a list of
   fixed lengths l₁, l₂, … and fixed strengths τ₁, τ₂, … (stresses). If all stresses are multiplied by c > 0 and all lengths,
   places included, are divided by c, then the velocities are multiplied by c^m, the same events are possible and necessary in the states made smaller, their slip is divided by c, and the start is the same picture made smaller. For a speed proportional to the force, m = 1.
   The elastic modulus and the Burgers vector as a factor stay fixed and are not on the list. For m = 1 the same is true for the mobility.
2. **Steady creep.** In every large enough cell, for almost every start, a history exists, and in every history from this start the
   strain divided by the time tends to the same number. For large cells this number tends to a limit R, the creep rate.
   If R depends on the density at the start, then that density has to be on the list, with 1/√density as a length.

**Theorem 1.** *[Lean: `trade`]* c times the stress does the same as lengths c times as long and strengths c times as low, apart from a factor:
R(cσ, l, τ) = c^(m+2) · R(σ, c·l, τ/c).

**Theorem 2.** *[Lean: `natural`]* If R exists for all positive values and does not depend on the lengths and strengths, or if there are none, then R = C σ^(m+2).

**Theorem 3.** *[Lean: `structure_pays`]* If c times the stress makes creep c^n times as fast, then at the *same* stress *all* lengths c times as long and *all* strengths
c times as low make it c^(n − m − 2) times as fast.

**Theorem 4 (sum rule).** *[Lean: `sum_rule`]* Let R exist and be positive near the point considered, and let ln R have a total derivative there in the logarithms of all quantities. Let n be
the exponent of the stress, p_k that of the length l_k and q_j that of the strength τ_j, each with all others held fixed. Then

$$n + \sum_j q_j - \sum_k p_k = m + 2 .$$

**Where condition 1 is proved.** For the velocities and the slip of straight edge dislocations with the elastic forces of an infinite isotropic crystal, summed over the nearest (2N + 1)²
copies of the cell. All glide in one direction, to and fro. The slip of an event is the Burgers vector times the change of the dipole moment (the sum of sign × place), where the distance of two dislocations that vanish together is taken to the right copy. The speed law may depend on the force, the list and the whole state, as long as it scales with the power m. Two speed laws are proved to do so:

- **Glide against friction**, speed proportional to (force − b τ₁) and zero below it, with climb proportional to the force: **m = 1**. This is the law of the simulation.
- **Thermally activated glide with climb.** Glide has the speed v₀ sinh(force/(b τ₁)) with a fixed v₀ and τ₁ = kT/V, V being the activation volume. Climb has the speed C · force.
  Then **m = 0**, if C is listed as a second strength τ₂ = v₀/(b C). If C is fixed and not listed, m = 0 holds only without climb (`thermal_climb`).

That the rules for events and for the start scale is assumed, and that the same copies are taken. It has to be looked at for each model.

## What this says about steel

All of this needs both conditions, and exponents that are each measured with everything else on the list fixed. Whether a steel meets them is not known.

- **The balance.** For n = 10.18, the exponents of the lengths minus those of the strengths must be 7.18 if the speed is proportional to the force. With
  thermally activated glide and a fixed v₀ they must be 8.18 − κ for the lengths, τ₁ and all other strengths but τ₂. Here κ is the exponent of the creep rate in the mobility of climb C. It is 0 if climb
  does not matter, and 1 if the creep rate is proportional to C.
- **In whole steps.** For m = 1, a steel in which *all* listed lengths are twice as long and *all* listed strengths half as high creeps 2^7.18 = 145 times as fast at the same
  stress, with the same modulus, Burgers vector and mobility. This assumes that n = 10.18 holds from that stress to twice that stress.
- **A test of models.** Take a creep model and list its lengths and strengths, but not the modulus and the Burgers vector as a factor. If its exponents do not balance for the m of its speed law, then the list is
  not complete, a constant hides a stress dependence, or the model has a fixed rate or speed of its own. For example, a model with m = 1 that gives R ∝ σ¹⁰ and
  nothing but a constant in front has a constant that hides lengths and strengths whose exponents make up 7, or a fixed rate. Writing (σ/G)¹⁰ with the modulus G does not explain them.
- **A test of data.** If measured exponents do not balance, then the list is not complete, m has another value, there is a fixed rate, the creep is not steady, or other things changed
  with the quantity that was varied.
- **It does not say which length or strength it is.** That is a question for measurements.

## Tables

The simulation has edge dislocations of both signs that glide, climb and annihilate, and that make new pairs as they glide. It
has three fixed lengths, one friction stress and the cell. Each number below comes from 64 runs with random numbers of their own, and ± is one
standard error. The settings are in `sum_rule.py`. The simulation has m = 1, so the rule asks for 3.

**Table 1. The sum rule.** Every quantity in turn is taken larger and smaller, with all others held fixed.

<!-- sum -->
| Exponent of | weak friction, 1.25 times larger and smaller | strong friction, 1.25 times larger and smaller | weak friction, 1.5 times larger and smaller |
|---|---|---|---|
| stress | 2.19 ± 0.02 | 2.96 ± 0.05 | 2.17 ± 0.01 |
| cell | 0.11 ± 0.02 | 0.46 ± 0.09 | 0.24 ± 0.03 |
| core | -0.14 ± 0.02 | -0.11 ± 0.03 | -0.16 ± 0.01 |
| path | -1.98 ± 0.02 | -2.33 ± 0.08 | -2.02 ± 0.01 |
| width | 0.87 ± 0.02 | 0.96 ± 0.03 | 0.89 ± 0.01 |
| friction | -0.32 ± 0.02 | -1.16 ± 0.04 | -0.32 ± 0.01 |
| **stress + friction - lengths** | **3.01 ± 0.05** | **2.81 ± 0.14** | **2.91 ± 0.04** |
<!-- end of sum -->

**Table 2. Theorem 1 directly.**

<!-- trade -->
| Material | Rate at 1.5 times the stress, over the rate at 1.5 times the lengths and 1/1.5 of the friction | 1.5³ |
|---|---|---|
| weak friction | 3.39 ± 0.03 | 3.38 |
| strong friction | 3.34 ± 0.03 | 3.38 |
<!-- end of trade -->

**Table 3. Theorem 2.** Without friction, and with all lengths but the cell set by the stress. For a large enough cell the columns should be constant.

<!-- free -->
| Stress | Creep rate over stress³ | Density over stress² |
|---|---|---|
| 0.8 | 0.712 ± 0.004 | 0.403 ± 0.002 |
| 1 | 0.709 ± 0.003 | 0.405 ± 0.001 |
| 1.25 | 0.711 ± 0.002 | 0.408 ± 0.001 |
<!-- end of free -->

**The sums in Table 1** differ from 3 by 0.2, −1.3 and −2.2 standard errors. Their weighted mean is 2.94 ± 0.03, 1.9 standard errors below 3. Earlier runs with the
arithmetic of one kind of processor, which cannot be repeated on another, gave 2.92 ± 0.05, 2.87 ± 0.13 and 2.95 ± 0.04, and with other random numbers 2.90 ± 0.04 for the third column. Six of these seven sums lie below 3, so that a small
deviation is probable. Theorem 4 has derivatives, and the steps are finite. Whether this explains the deviation was not examined. Table 2 has no such error, because all
quantities change together, and its two rows give 3.01 ± 0.02 and 2.98 ± 0.02 for the same sum. With a factor of 2 and the same random numbers the program gives exactly 8 times the rate, which it checks at each start.

These tables show what the balance looks like, and they can find errors in the program and in the reasoning. They cannot break the theorems, because the program was written to meet condition 1.
They are also not runs of Theorem 4 as it is stated. The cell and the time are finite, so the cell is one of the lengths, and the time is taken proportional to 1/σ². The balance holds for such a mean
rate too, whether or not the creep is steady. This follows from the same scaling (`IsHistory.zoom`, `strain_quick`), but it is not a theorem in Lean. They say nothing about whether steel meets condition 1.

## Not known, not checked

- **Whether a real steel creeps steadily in this sense.** In service many steels have only a minimum creep rate, and their particles
  coarsen. If particles or grains change with the stress, n is not taken at a fixed list, and the balance need not hold for it.
- **Three dimensions.** The Lean model has straight dislocations. A curved dislocation has a line tension that contains the logarithm of the
  core radius, so the core radius would have to be on the list. Nothing in three dimensions is proved here.
- **Existence of the steady state** is assumed. It is proved only in the case with numbers in Lean (`Wall`): a wall of
  dislocations of one sign that glides. It uses the real field, but there the forces along the glide planes cancel, nothing appears or vanishes, and the number of dislocations is set by a rule. The case shows that
  the conditions can hold together, and no more.
- **Fixed rates** are not covered: a source that sends out dislocations at a fixed rate, a waiting time, or particles that coarsen at a given rate. They break condition 1, and the
  balance needs another term for them. A rate per distance glided is covered.
- **Two speed laws with different m** have a common m only if the constants of one are listed as strengths or lengths, as for climb above. The balance then has their exponents too.
- **An infinite number of copies of the cell.** The sum over them depends on the order of summation. The proof has a finite number of copies, so that a dislocation far outside its cell sees them unevenly. The simulation
  uses the periodic sum without mean stress.

## What is known and what may be new

This rests on a limited search by one reviewer. The passages quoted here were read at their sources.

- **Known: the scaling.** Zaiser and Sandfeld [1] prove for dislocations with elastic forces that a history stays a history when lengths, stress and time are
  scaled together, and that the strain rate then changes by the power m + 2 of the stress (their eq. 17). They also say that the size of the core and the
  annihilation distance are lengths that do not scale and lead to deviations. Theorem 2 and the history made smaller and faster are theirs.
- **Known: the exponent 3** as the "natural law" of Weertman. Nabarro [2] has a case of the balance: Weertman's rate goes as σ^4.5 M^(−1/2) with a fixed density of sources M, and as σ³ if M ∝ σ³.
  With the distance 1/M^(1/3) between the sources as the length, this is 4.5 − 1.5 = 3.
- **Not found: the sum rule itself**, and a proof that includes events, random starts and the limit of large cells. The step from [1] to the sum rule is short.
  Several older sources were not read, among them Weertman 1975 and the books on creep.

## What measurements say

No measurement was found in which *all* lengths and strengths were varied, so none tests the balance. Two cases show how far particle spacing and size go:

- **A 2.25Cr-1Mo steel** at 650 °C and 108 MPa [3]: the minimum creep rate goes as the carbide spacing to the power 1.8. The abstract gives no stress exponent, so it is not known what is left over.
- **An Al-Mg-Sc alloy** at 300 °C [4]: at high stress the exponent is about 5, and the creep rate does not depend on the radius of the particles. At low stress there is a
  threshold stress. It rises from 18 to 29 MPa while the radius grows from 2.0 to 10.5 nm, and falls to 21 MPa at 25 nm (their Table 1). So longer particle lengths make creep *slower* there, up to 10.5 nm.

In the alloy at high stress, if it meets both conditions with m = 1, the excess over 3 comes from other entries of the list. These include atomic ones: the core radius, the activation volume, a friction stress of the lattice. A
test cannot double all of these at once. So the factor 145 is an identity, and not a prediction for a test.

## References

1. M. Zaiser, S. Sandfeld, 2014, [Scaling properties of dislocation simulations in the similitude regime](https://arxiv.org/abs/1404.0230).
2. F. R. N. Nabarro, 2004, [Do we have an acceptable model of power-law creep?](https://researchspace.csir.co.za/bitstream/10204/727/1/nabarro_2004.pdf), eq. 5 and 6.
3. [Tetsu-to-Hagané 82 (1996) 92](https://www.jstage.jst.go.jp/article/tetsutohagane1955/82/1/82_1_92/_article), abstract only.
4. E. A. Marquis, D. N. Seidman, D. C. Dunand, 2003, [Effect of Mg addition on the creep and yield behavior of an Al–Sc alloy](https://www.dunand.northwestern.edu/pdf/Marquis2003a.pdf).

## Corrections after the review

1. The text said that thermally activated glide has m = 1 when τ₁ is on the list. With a fixed v₀ it has m = 0. The balance is then 8.18 and not 7.18. Lean has this now (`thermal_power`).
2. Theorem 4 asked in Lean that the creep rate is positive for all values. With friction it is zero at low stress, so the theorem did not cover the simulation. It now asks this near the point only.
3. The speed law in Lean could not depend on the list, so friction was not covered. Now it is (`friction_power`).
4. The strain left out the slip that a pair makes when it appears. In the simulation this was about half of the whole.
5. The text said that the balance finds any unit that an author has not named, and that the tables test whether there is a steady state. Neither is true.
6. Several sentences left out conditions: that the density follows the stress, that m = 1, that modulus and mobility are fixed.
7. The text did not say that this is dimensional analysis.
8. The scaling was published before [1], and the text did not say so. It also presented the factor 145 as something a test could show.

The second reviewer found these.

9. The balance 8.18 for thermally activated glide was stated without a condition. It holds only without climb, or if the mobility of climb is listed as well.
10. Condition 1 did not say when an event has to happen, and it mixed up slip and strain.
11. Table 3 was not constant, because the cell was too small.
12. The test of models left out fixed rates and the modulus. The introduction left out steady creep and m = 1.
13. The text concluded from the 2.25Cr-1Mo steel that the particle spacing is not enough. Without its stress exponent this does not follow.
14. The text said that the tables test Theorem 4. They test the same balance for a finite cell and a finite time.

The third reviewer found these.

15. After the second review, the slip of an event was the change of the dipole moment alone. The places go on beyond the cell, so all slip then cancels out in time, and no steady creep is possible. Lean now
    adds the cell as often as needed (`turns` in `edges`). The theorems and the simulation did not have this fault.
16. The introduction and the test of models left out fixed rates, the modulus and the Burgers vector.
17. The text took the low sums in Table 1 for possible scatter. Together they are 3 standard errors below 3.
18. The threshold stress of the Al-Mg-Sc alloy does not rise with every growth of the particles.
