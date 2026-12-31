# A guaranteed life for cracks in a creeping body

**Draft.** Not a paper of the series and not sealed. The theorems are proved in Lean and the numbers come from
a program. One reviewer who started from nothing could not break Theorems 1 and 2. They found nine faults in
the printed conditions of Theorems 3 and 4, in the program and in the text. These are corrected and listed at
the end. Nobody has reviewed the corrections.

**Question.** A component creeps under a constant load and contains cracks. How long do the cracks need,
at the least, to grow by a given area? The usual answer needs C\* at every crack tip, at every moment.
Here it follows from how much the creep power of the whole component rises.

## The idea

Take a bar that carries a load. Its *creep power* Ω is a measure of how fast the whole bar creeps. In
Norton creep it is the load times the rate at which the ends part, divided by n + 1. When a crack grows,
the bar creeps faster and Ω rises. The rise per new crack area is C\*. A crack that grows fast needs a
high C\*, so it raises Ω a lot. If it is known how far Ω can rise, it is known how fast the cracks can have
grown.

## Statements

**Conditions of all statements.**

1. Steady creep under constant loads. Elastic strains and the time before steady creep are left out.
2. Every point of every crack front moves at most at the speed D C\*^q, with D > 0 and q > 0.
3. When the fronts sweep a new area, Ω rises by at least C\* times this area, summed over the fronts.
   This is the meaning of C\* as an energy release rate. Cracks that join or appear raise Ω further.
4. All fronts together are at no time longer than S. For cracks through a plate of unit thickness, S is
   the number of tips.

**Theorem 1 (one step).** In the time T the cracks grow by the area ΔA, and Ω rises by ΔΩ. Then

```math
\Delta A^{\,1+q} \le D\,S\,T\;\Delta\Omega^{\,q}
```

This cannot be improved: at a constant C\* it is an equality.

**Theorem 2 (steps).** Let 0 = α₀ < α₁ < … < α_k be grown areas. Let U_i be at least the creep power
whenever the grown area is α_i (i ≥ 1), and let U₀ be at most the creep power at the start. Let
p_i = (U_{i+1} − U_i)/(α_{i+1} − α_i) be the slopes. If the slopes are positive and do not fall, and the
cracks have grown by at least α_k in the time T, then

```math
T \ge \frac{1}{D\,S}\sum_{i=0}^{k-1}\frac{\alpha_{i+1}-\alpha_i}{p_i^{\,q}}
```

So an upper estimate of the creep power takes the place of C\*. Its slope need not be an upper estimate of
C\* at any single moment. The time is a lower bound all the same.

**Theorem 3 (creep power of a cracked body).** Ω is the least creep power of all stress fields that are in
equilibrium with the loads.

- Every such stress field gives an upper bound of Ω.
- A new crack, a longer crack and cracks that join never lower Ω.
- Take a bar of length 2H and section F under the tensile load P ≥ 0, with ends that stay plane and parallel,
  in Norton creep A σ^n with the equivalent stress of von Mises. The faces of the cracks carry no load. All
  cracks lie in one cross-section and leave the area a > 0 uncracked. Then, for any number, shape and place of
  the cracks,

```math
\Omega \le 2H\,a\,\frac{A}{n+1}\left(\frac{P}{a}\right)^{n+1}
```

- Ω is at least this value for a = F, the bar without cracks, if **nothing hinders the lateral contraction**.
  This excludes plane strain and clamped ends. In plane strain Ω of the bar without cracks is smaller.
- For a bundle of separate wires, of which the cracks cut some, the bound is Ω itself.

**Theorem 4 (guaranteed life of the bar).** Take the bar of Theorem 3 under conditions 1 to 4, with nothing
that hinders its lateral contraction. The cracks cover at most the area a₀ at the start, and all further cracked
area comes from fronts that grow. Area that is cut when cracks join has to be counted in a₀. An uncracked area
F − a₀ − α_k > 0 is left. Then the time in Theorem 2 holds with U₀ for a = F and U_i for a = F − a₀ − α_i, if
these slopes are positive and do not fall. It needs the load, the size of the bar, the creep law, the growth
law, a₀ and S. It does not need C\*.

## Why it is true

For every x ≥ 0, (1 + q) x^q − q x^{1+q} ≤ 1. Put x = C\*/p at a point of a front, where p is any positive
number, multiply by D and add up over the fronts and the time. A front that is slower than D C\*^q only helps:
where 1 + q − q x is positive, the lower speed lowers the left side, and elsewhere the left side is not
positive. This gives, for any time interval,

```math
(1+q)\,p^{-q}\,\Delta A - q\,p^{-(1+q)}\,\Delta\Omega \le D\,S\,\Delta T
```

The choice p = ΔΩ/ΔA gives Theorem 1. For Theorem 2, use p_i in step i and add the steps. The terms with Ω
are summed by parts. Because the slopes do not fall, the errors U_i − Ω then all count in the safe direction.

`CrackLife.lean` contains the proofs, with an example with numbers for Theorem 4 (`Wires`). They use only the
standard axioms of Lean. Condition 3 is an assumption there. In the example it is proved. Three things differ
from the text. The Lean bar only restricts the motion on lines along the bar that meet no crack, so its cracks may
also lie at different heights. The statement that a crack never lowers Ω needs a body that can still carry the
load. That Ω is the load times the displacement rate over n + 1 is not in Lean.

## Attempts to break it

`crack_life.py` lets cracks grow in a plate in tension and compares the computed time with the guaranteed one.
The plate has the width 1 and is in plane stress, the growth law has q = 0.85, and the cracks grow until they
take 0.6 of the width. C\* is a domain integral at each tip, and Ω comes from the rate at which the ends part.

**What this can show.** The computed cracks move exactly by the growth law, and S is their number of tips. If
the energy balance (condition 3) holds, a ratio above 1 is then impossible by Theorem 1. So the first table tests
condition 3 and the program, and shows how much the bound gives away. It is not independent evidence for the
theorems.

**Cracks that affect each other and join.** The plate has the length 1, and planes with cracks are 1 apart, or
0.5 in the cases with parallel planes. The four columns on the right are the guaranteed time divided by the
computed time.

- *Energy balance, lowest and highest*: C\* times new length, over the rise of Ω without the jumps when cracks
  join. It is 1 without numerical error. A value below 1 makes the guaranteed time look shorter than it is. The error
  arises because a tip keeps its speed while it crosses an element. It is largest just before cracks join, and
  smaller with 200 elements across the width. While a tip is inside an element, the part of Ω that belongs to it
  is C\* times its length. With many tips this is a large part of the rise.
- *One step*: Theorem 1 with the computed Ω, as the highest value during growth, and at the end.
- *Steps*: Theorem 2 with the computed Ω.
- *Limit load only*: Theorem 4, for cracks on one plane. Length that is cut when cracks join counts as cracked
  from the start.

<!-- many -->
| Cracks | Tips | n | Elements | Energy balance, lowest | Highest | One step, highest | One step, end | Steps, end | Limit load only, end |
|---|---|---|---|---|---|---|---|---|---|
| one at an edge | 1 | 3 | 100 | 0.96 | 0.98 | 0.97 | 0.63 | 0.98 | 0.54 |
| one in the middle | 2 | 3 | 100 | 0.92 | 0.94 | 0.93 | 0.60 | 0.94 | 0.32 |
| two of unequal length | 4 | 3 | 100 | 0.74 | 0.92 | 0.86 | 0.32 | 0.59 | 0.16 |
| one at an edge, one inside | 3 | 3 | 100 | 0.86 | 0.96 | 0.89 | 0.53 | 0.87 | 0.22 |
| five small | 10 | 3 | 100 | 0.76 | 0.94 | 0.90 | 0.57 | 0.80 | 0.05 |
| two on parallel planes | 4 | 3 | 100 | 0.83 | 0.96 | 0.97 | 0.14 | 0.89 | – |
| four on parallel planes | 8 | 3 | 100 | 0.77 | 0.97 | 0.94 | 0.18 | 0.66 | – |
| one at an edge | 1 | 10 | 100 | 0.89 | 0.94 | 0.95 | 0.05 | 0.94 | 0.40 |
| one in the middle | 2 | 10 | 100 | 0.79 | 0.87 | 0.88 | 0.06 | 0.88 | 0.23 |
| two of unequal length | 4 | 10 | 100 | 0.72 | 0.86 | 0.85 | 0.04 | 0.69 | 0.09 |
| one at an edge, one inside | 3 | 10 | 100 | 0.69 | 0.90 | 0.89 | 0.06 | 0.83 | 0.10 |
| five small | 10 | 10 | 100 | 0.42 | 0.88 | 0.85 | 0.09 | 0.72 | 0.01 |
| two on parallel planes | 4 | 10 | 100 | 0.15 | 0.92 | 0.92 | 0.00 | 0.85 | – |
| four on parallel planes | 8 | 10 | 100 | 0.50 | 0.89 | 0.82 | 0.00 | 0.65 | – |
| one in the middle | 2 | 3 | 200 | 0.96 | 0.97 | 0.97 | 0.62 | 0.97 | 0.34 |
| two of unequal length | 4 | 3 | 200 | 0.90 | 0.96 | 0.90 | 0.36 | 0.64 | 0.19 |
| one in the middle | 2 | 10 | 200 | 0.89 | 0.93 | 0.94 | 0.06 | 0.94 | 0.26 |
| two of unequal length | 4 | 10 | 200 | 0.84 | 0.93 | 0.92 | 0.05 | 0.77 | 0.13 |
<!-- end of many -->

**Two tips that move alike.** The cracks grow from 0.1 to 0.6 of the width. *One step* and *Steps* use the
computed Ω. *Local stress field* is an explicit stress field in equilibrium that differs from the uniform one
only near the cracks. *Limit load* is Theorem 4. Here the cracks do not move in the computation: Ω and C\* are
computed for eleven lengths, and the time follows from the C\* between them. The reviewer computed the first row
with another program and a finer mesh. Their life is 5 % shorter, and their ratios are 0.55 for one step, 0.53 for
the local stress field and 0.35 for the limit load.

<!-- symmetric -->
| Cracks | n | Length / width | One step | Steps | Steps, local stress field | Steps, limit load |
|---|---|---|---|---|---|---|
| one in the middle | 3 | 1 | 0.54 | 1.00 | 0.51 | 0.34 |
| one in the middle | 3 | 4 | 0.54 | 1.00 | 0.51 | 0.10 |
| one in the middle | 5 | 1 | 0.32 | 0.99 | 0.46 | 0.31 |
| one in the middle | 5 | 4 | 0.32 | 0.99 | 0.46 | 0.09 |
| one in the middle | 10 | 1 | 0.04 | 0.99 | 0.32 | 0.26 |
| one in the middle | 10 | 4 | 0.04 | 0.99 | 0.36 | 0.08 |
| two at the edges | 3 | 1 | 0.64 | 1.00 | 0.56 | 0.35 |
| two at the edges | 3 | 4 | 0.65 | 1.00 | 0.56 | 0.10 |
| two at the edges | 5 | 1 | 0.44 | 1.00 | 0.51 | 0.29 |
| two at the edges | 5 | 4 | 0.45 | 1.00 | 0.51 | 0.08 |
| two at the edges | 10 | 1 | 0.10 | 0.99 | 0.39 | 0.21 |
| two at the edges | 10 | 4 | 0.09 | 0.99 | 0.41 | 0.05 |
<!-- end of symmetric -->

What the tables show, in the cases computed:

- The energy balance is at no time above 1, and no guaranteed time is longer than the computed one.
- With the computed Ω and many steps, Theorem 2 gives back the computed life of tips that move alike, within
  the numerical error. For cracks that affect each other it gives more than half of the computed life.
- One step is poor when C\* rises by orders of magnitude, as at n = 10.
- The limit load alone gives a short time for a long plate, because it lets the whole length creep at the
  higher stress. The local stress field removes this.
- The limit load alone gives a very short time for many cracks. It does not know where they are, and allows a much
  larger rise of Ω than they cause.

## What it could be used for

- **From a measured displacement rate.** In steady Norton creep under one load P, Ω is P times the displacement
  rate over n + 1. Theorem 1 then bounds the crack area from the *absolute* rise of the rate, with D, S and the time
  known. This also covers cracks that nobody has found, as long as their front length is bounded. The *relative*
  rise says little: in a plate 40 widths long, with n = 3, a crack in the middle that grows from 0.1 to 0.6 of the
  width raises the rate by only 12 %. In primary creep the rate can even fall while a crack grows.
- **From calculations of later states.** Theorem 2 needs an upper estimate of Ω for *every* arrangement of cracks
  with the same grown area, and a lower estimate at the start. One calculation of a guessed final state is not
  enough. Which arrangement is the worst is not known here.
- **From the limit load**, for few cracks or as a first estimate.

None of the three was tried on a real component or on test data.

## What is known and what may be new

This rests on a limited search. The papers that are closest were mostly read as abstracts only.

- **Known.** For elastic cracks with q = 1, the estimate behind Theorem 1 is standard in the mathematics of
  crack growth, also for several cracks [1, 2]. There it is used to prove that solutions exist.
- **Known.** An equilibrium stress field bounds the energy of a power-law body. This minimum principle and the
  bound by the limit load are textbook material. He and Hutchinson [3] mention for cracks that the complementary
  formulation gives upper estimates of J, and do not use it.
- **Close.** Ainsworth and Budden [4] show that crack growth under constant displacement is limited, and
  predict it from the relaxation of the load. Only the abstract was read.
- **Not found.** A guaranteed time for creep crack growth from the creep power, the steps of Theorem 2, and
  Theorem 4.

## Not known, not checked

- **Start of creep and elastic strains.** Before steady creep, cracks grow faster than C\* says. The guaranteed
  time does not cover this. Until it does, the result is not a safe life for a component.
- **Loads that change**, and loads from imposed displacement.
- **Front length.** S has to be bounded from elsewhere. For cracks of irregular shape this can be hard.
- **Cracks in plane strain** and in bars with hindered contraction. Theorem 4 does not hold for them as it stands.
- **Growth law.** It is a fit to tests with scatter. D has to be an upper value.
- **Condition 3 for a real crack** is the usual energy meaning of C\*. It was not derived here for fronts of any
  shape.
- **The local stress field** is not in Lean. Its creep power is computed by adding up over a grid, for
  symmetric cracks only.
- **Three dimensions** are in the theorems, but no crack in three dimensions was computed.
- **Yielding, large deformation and damage away from the cracks** are left out.

## Corrections after the review

1. Theorem 4 did not say that nothing may hinder the lateral contraction. Lean has this condition. Without it the
   theorem is false: the reviewer found a bar for which the guaranteed time was 1.16 times the true one.
2. The text said that a component whose displacement rate has not risen much cannot have grown much crack area.
   That is false for a long component.
3. The text said that one calculation of the final state is enough for Theorem 2.
4. The text said that C\* and Ω are computed without each other. Inside an element they are not.
5. The program took a₀ too small in Theorem 4 when cracks joined.
6. The text presented the first table as an attempt to break the theorems. It could not have broken them.
7. He and Hutchinson were cited for a bound that they mention and do not use.
8. P ≥ 0 and F − a₀ − α_k > 0 were missing in Theorems 3 and 4. Lean has them.
9. Smaller points: slower fronts in the proof, the distance of the planes, the reason why the limit load is weak for
   many cracks, and the title of reference 1.

## References

1. G. Lazzaroni, R. Toader, [A model for crack propagation based on viscous approximation](https://cvgmt.sns.it/media/doc/paper/1632/L-T-10.pdf), eq. 7.3.
2. D. Knees, A. Mielke, C. Zanini, [WIAS preprint 1268](https://www.wias-berlin.de/preprint/1268/wias_preprints_1268.pdf), Lemma 5.1.
3. M. Y. He, J. W. Hutchinson, 1981, [paper on cracks in power-law materials](https://groups.seas.harvard.edu/hutchinson/papers/360.pdf).
4. R. A. Ainsworth, P. J. Budden, 1990, [Crack tip fields under non-steady creep conditions, part 2](https://www.osti.gov/etdeweb/biblio/7025426).
