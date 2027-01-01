# A guaranteed life for cracks in a creeping body

This is the record of the work, with its methods and evaluations as they were made. The [textbook](../textbook/README.md) presents the results as they stand, and a later change of the textbook is not repeated here.

**Draft.** Not a paper of the series and not sealed. The theorems are proved in Lean and the numbers come from
programs. One reviewer who started from nothing could not break Theorems 1 and 2. They found nine faults in
the printed conditions of Theorems 3 and 4, in the program and in the text. Six more reviewers tried to break
the tool for CalculiX. The bounds held in all their cases, but each of them found files for which the printed time was
too long, at worst 40 times. All faults that were found are corrected and listed at the end. Claims of this text that were
larger than their proof are listed in [`corrections.md`](corrections.md).

**Question.** A component creeps under a constant load and contains cracks. How long do the cracks need,
at the least, to grow by a given area? The usual answer needs C\* at every crack tip, at every moment.
Here it follows from how much the creep power of the whole component rises.

[`theory.html`](theory.html) explains the main results with drawings that can be changed. Open it in a browser. `theory.py`
puts the numbers into it.

## The idea

Take a bar that carries a load. Its *creep power* Ω is a measure of how fast the whole bar creeps. In
Norton creep it is the load times the rate at which the ends part, divided by n + 1. When a crack grows,
the bar creeps faster and Ω rises. The rise per new crack area is C\*. A crack that grows fast needs a
high C\*, so it raises Ω a lot. If it is known how far Ω can rise, it is known how fast the cracks can have
grown.

## Statements

**Conditions.** Theorems 5 and 6 replace condition 2 by another growth law.

1. Steady creep under constant loads. Theorems 5 and 6 add the time before steady creep, and with it the elastic
   strains.
2. Every point of every crack front moves at most at the speed D C\*^q, with D > 0 and q > 0.
3. When the fronts sweep a new area, Ω rises by at least C\* times this area, summed over the fronts.
   This is the meaning of C\* as an energy release rate. Cracks that join or appear raise Ω further.
4. The grown area is the one that the fronts sweep. All fronts together are at no time longer than S. For cracks through a plate of unit thickness, S is
   the number of tips. S > 0.

**Theorem 1 (one step).** *[Lean: `Growth.one_step`]* In the time T the cracks grow by the area ΔA, and Ω rises by ΔΩ. Then

```math
\Delta A^{\,1+q} \le D\,S\,T\;\Delta\Omega^{\,q}
```

This cannot be improved. It is an equality if C\* is the same at every point and time, every point of the fronts moves exactly at
the speed D C\*^q, the fronts always have the length S, and Ω rises by exactly C\* per new area.

**Theorem 2 (steps).** *[Lean: `Growth.life`]* Let 0 = α₀ < α₁ < … < α_k be grown areas. Let U_i be at least the creep power
whenever the grown area is α_i (i ≥ 1), and let U₀ be at most the creep power at the start. Let
p_i = (U_{i+1} − U_i)/(α_{i+1} − α_i) be the slopes. If the slopes are positive and do not fall, and the
cracks have grown by at least α_k in the time T, then

```math
T \ge \frac{1}{D\,S}\sum_{i=0}^{k-1}\frac{\alpha_{i+1}-\alpha_i}{p_i^{\,q}}
```

So an upper estimate of the creep power takes the place of C\*. Its slope need not be an upper estimate of
C\* at any single moment. The time is a lower bound all the same.

**Theorem 3 (creep power of a cracked body).** *[Lean: `creepPower_mono`, `creepPower_bar_le`, `le_creepPower_bar`, `creepPower_bundle`]* Ω is the least creep power of all stress fields that are in
equilibrium with the loads.

- Every such stress field gives an upper bound of Ω.
- A new crack, a longer crack and cracks that join never lower Ω, if the body can still carry the load afterwards.
- Take a bar of length 2H and section F under the tensile load P ≥ 0, with ends that stay plane and parallel,
  in Norton creep A σ^n with the equivalent stress of von Mises. The faces of the cracks carry no load. All
  cracks lie in one cross-section and leave the area a > 0 uncracked. Then, for any number, shape and place of
  the cracks,

```math
\Omega \le 2H\,a\,\frac{A}{n+1}\left(\frac{P}{a}\right)^{n+1}
```

- Ω is at least this value for a = F, the bar without cracks, if **nothing hinders the lateral contraction**.
  This excludes plane strain and clamped ends. In plane strain Ω of the bar without cracks is smaller by the factor
  (√3/2)^(n+1).
- For a bundle of separate wires with plane, parallel ends and with free lateral contraction of each wire,
  of which the cracks cut some, the bound is Ω itself.

**Theorem 4 (guaranteed life of the bar).** *[Lean: `bar_life`, `walled_life`, `partly_walled_life`, `walled_life_free`]* Take the bar of Theorem 3 under conditions 1 to 4, with nothing
that hinders its lateral contraction. The cracks cover at most the area a₀ at the start, and all further cracked
area comes from fronts that grow. Area that is cut when cracks join has to be counted in a₀. An uncracked area
F − a₀ − α_k > 0 is left. Then the time in Theorem 2 holds with U₀ for a = F and U_i for a = F − a₀ − α_i, if
these slopes are positive and do not fall. It needs the load, the size of the bar, the creep law, the growth
law with D and q, a₀ and S. It needs neither C\* nor a calculation of the cracked bar.

**Contraction hindered in one direction.** Let y be one of the two transverse directions of the bar. Let all conditions of Theorem 4
hold except the free contraction. In its place, let the bar be able at the start to extend uniformly without any strain along y. It then
contracts only along the other transverse direction, which must be free. Let c = (√3/2)^(n+1).

- If at no time a motion of the bar has a strain along y, as in plane strain, the time in Theorem 2 holds with c times the estimates of
  Theorem 4, both U₀ and all U_i (`walled_life`). For the same growth law the least time is then c^(−q) times as long as with free contraction, for
  example 1.63 times for n = 3 and q = 0.85. The estimates without c give a shorter time and are safe too (`walled_life_free`).
- If motions with a strain along y are possible too, as for a bar between two walls with cracks that do not go through the whole thickness, only U₀
  gets the factor c (`partly_walled_life`). The slopes have to be positive and must not fall with this U₀.

In plane strain the growth law is another one. In Webster and Ainsworth [10] its constant D is 50 times that for plane stress. Contraction hindered in
both transverse directions, and clamped ends, are not covered.

### Early creep

Directly after loading, the stress at a crack tip is that of an elastic body. It relaxes until creep is steady. During
this time the cracks grow faster than C\* says. The *redistribution time* τ measures how long this takes: in it, secondary creep
at the reference stress gives as much strain as the elastic strain there.

The same name is used for the time in which the whole creep strain, with its primary part, reaches the elastic strain
(Webster and Ainsworth [10], eq. 4.73). With h ≥ 1 and a constant reference stress this time is never longer than τ, and a shorter time gives a longer bound in Theorem 6
(`shorter_time` and `least_anti` in `CrackLifeNotes/EarlyCreep.lean`). It must not be used as τ here: with it the bound can be false
(`shorter_fails`, an example with h = 2 and q = 3/4).

**Theorem 5 (faster growth at the start).** *[Lean: `Early.life`]* Let conditions 3 and 4 hold, where C\* and Ω are those that the body with its
present cracks would have in steady creep. Let every point of every front move at most at the speed g(t) D C\*^q, with an
integrable g > 0, D > 0 and q > 0. Let T_s be the least time of Theorem 2. If the cracks have grown by α_k in the time T, then

```math
\int_0^T g(t)\,dt \ge T_s
```

**Theorem 6 (early creep with the formula of R5).** *[Lean: `Transient.life`, `Transient.sharp`]* Let conditions 3 and 4 hold as in Theorem 5, with D > 0 and 0 < q < 1, and let every point
of every front move at most at the speed D C(t)^q with

```math
C(t) = h\,C^*\,\frac{(1+\varepsilon_c/\varepsilon_e)^m}{(1+\varepsilon_c/\varepsilon_e)^m - 1},\qquad m \ge \frac{1}{1-q}
```

- ε_c is the creep strain since loading and ε_e the elastic strain, both at the reference stress for this point.
- h(t) ≥ 1 is the creep rate over that of secondary creep at the same stress, and H is its integral over the time since
  loading, which must be finite. It is one h for the whole body. **Without primary creep, h = 1 and H(T) = T.**
- τ > 0 is so long that ε_c/ε_e ≥ H/τ at every front and time.

If the cracks have grown by α_k in the time T, then

```math
H(T) \ge \left(\tau^{\,1/(1-q)} + T_s^{\,1/(1-q)}\right)^{1-q} - \tau \;\ge\; T_s - \tau
```

**In words:** without primary creep, early creep costs at most one redistribution time. For example, with T_s = 100 000 h and τ = 10 000 h the
cracks then need at least 90 000 h. If T_s is not longer than τ, only the first bound helps: for T_s = τ it is 62 % at q = 0.3, but 11 % at q = 0.85.

With primary creep the bound is one of H(T) and not of the time. Take h = 2 at all times, q = 0.85 and a constant C\*. In the same example the cracks
then need only about 50 000 h.

The first bound cannot be improved. It is an equality for one front of constant length at a constant C\* without primary creep that grows exactly by this formula
with m = 1/(1 − q) and ε_c/ε_e = t/τ, if Ω rises by exactly C\* per new area.

Three things to know when it is used:

- **R5 takes m = 1/(1 − q)** [9]. Webster and Ainsworth [10] take m = n + 1 (eq. 4.82). Both are covered if q ≤ n/(n + 1).
- **How to find τ.** If the reference stress only rises, the largest elastic strain at the reference stress divided by the lowest rate
  of secondary creep at the start is long enough.
- **That C(t) is at most this value is an assumption.** The next section shows cases where τ has to be chosen longer than the usual one.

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

**Early creep is a change of time.** Measure the time by a clock that runs g times as fast. On this clock the cracks grow by
the law of steady creep, so Theorem 2 holds for the time on the clock, which is the integral of g. This is Theorem 5. For Theorem 6, C(t)/(h C\*)
is highest if ε_c/ε_e is only H/τ and if m is only 1/(1 − q). Also h^q ≤ h. With h, H/τ and this m, the integral of g over the time is exactly
((τ + H)^m − τ^m)^{1/m}. Setting this to at least T_s gives the first bound.

`CrackLife.lean` lists the files of the proofs, which stand in the folder `CrackLife`. `CrackLife/Example.lean` contains cases
with numbers for Theorem 4 (`Wires`) and for Theorems 5 and 6. Theorem 6 is also applied in the proof that it cannot be
improved (`Transient.sharp`), without primary creep. The proofs use only the
standard axioms of Lean. The three theorems on hindered contraction are applied to the same wires, without strain along y or with it. Condition 3 is an assumption there. In the example it is proved. Three things differ
from the text. The Lean bar only restricts the motion on lines along the bar that meet no crack, so its cracks may
also lie at different heights. The statement that a crack never lowers Ω needs a body that can still carry the
load. That Ω is the load times the displacement rate over n + 1 is not proved in these files.

`CrackLifeNotes.lean` in the folder `drafts/textbook` lists the files of further proofs that this text uses. They stand in the folder
`CrackLifeNotes` beside it and prove the cases of equality, the limit of many steps, the effect of a factor on the creep law (`margin`),
that Ω is the load times the displacement rate over n + 1 if the stress in equilibrium gives the creep rates of a motion that the body can
make (`real_least`), and the two values of the tool for CalculiX (see below).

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
- *Steps, limit load, end*: Theorem 4, for cracks on one plane. Ω is not computed for the cracked plate. Its estimates follow from the
  load, the size of the plate, the creep law and the cracked length. D, q and S are used as in the other columns. Length that is cut when cracks join counts as cracked
  from the start.

<!-- many -->
| Cracks | Tips | n | Elements | Energy balance, lowest | Highest | One step, highest | One step, end | Steps, end | Steps, limit load, end |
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
- One step is poor when C\* rises by orders of magnitude. At n = 10 and at the end of the growth it gives at most about a tenth of the
  computed life.
- The estimate by the limit load gives a short time for a long plate, because it lets the whole length creep at the
  higher stress. The local stress field removes this.
- The estimate by the limit load gives a very short time for many cracks. It does not know where they are, and allows a much
  larger rise of Ω than they cause.

### Early creep

`early_creep.py` makes these three tables.

**Is the formula an upper value of C(t)?** A crack in a disc under antiplane shear is computed with finite elements from the moment
of loading. The crack does not grow. *Over the formula* compares with m = n + 1 and τ = G/C\*, where G is the elastic energy release rate. *Needed* is
the shortest τ, as a multiple of G/C\*, for which the formula is not below the computed C(t). Both are taken where t is above 0.001 G/C\* and C(t) is above
1.01 C\*.

<!-- tip -->
| n | Stress on the rim | C(t) over the formula, at most | τ C\*/G needed |
|---|---|---|---|
| 3 | sin(θ/2) | 0.98 | 0.91 |
| 3 | sin θ | 0.99 | 0.97 |
| 5 | sin(θ/2) | 1.13 | 1.21 |
| 5 | sin θ | 1.16 | 1.34 |
| 10 | sin(θ/2) | 1.52 | 1.79 |
| 10 | sin θ | 1.57 | 1.93 |
<!-- end of tip -->

So for n = 5 and 10 the formula with this τ is too low. In these cases τ has to be up to twice as long. A reviewer computed the rows with sin θ with a
program of their own, which works with stresses. Their values are 0.99, 1.17 and 1.60 over the formula, and 0.98, 1.35 and 1.97 needed. For opening cracks, Linkens et al. [7]
compared three formulas with finite elements. By their abstract that of R5 was high enough in most cases, with some values too low shortly after
loading in plane bodies. That of Ehlers and Riedel was mostly too low.

**Can Theorem 6 be broken?** Cracks with up to five fronts grow by the formula, with the creep strain that has accumulated. The energy, q, n, m, the creep
law, the primary creep and the redistribution time are random. τ is the shortest one that Theorem 6 allows. With primary creep, H(T) takes the place of
the time.

<!-- random -->
In 1000 random components the guaranteed time was at most 0.9998 of the time that the cracks needed. The middle value was 0.575. With three steps these are 0.95 and 0.465.
<!-- end of random -->

**How much time does it cost?** The plate of width and length 1 with a crack in the middle that grows from 0.1 to 0.6 of the width, with q = 0.7 and six crack lengths. The cracks grow by the formula with m = 1/(1 − q), without primary creep. All
times are given as a share of the life in steady creep. *τ from the ends* is the τ of the rule above. *Least τ* is the shortest one that
Theorem 6 allows.

<!-- early -->
| n | τ at the start | Steady creep: least time | With early creep: life | least time, τ from the ends | least time, least τ |
|---|---|---|---|---|---|
| 3 | 0.01 | 0.96 | 0.99 | 0.94 | 0.95 |
| 3 | 0.03 | 0.96 | 0.97 | 0.90 | 0.93 |
| 3 | 0.1 | 0.96 | 0.90 | 0.74 | 0.86 |
| 3 | 0.3 | 0.96 | 0.72 | 0.37 | 0.67 |
| 5 | 0.01 | 0.95 | 0.99 | 0.93 | 0.94 |
| 5 | 0.03 | 0.95 | 0.97 | 0.88 | 0.92 |
| 5 | 0.1 | 0.95 | 0.90 | 0.73 | 0.85 |
| 5 | 0.3 | 0.95 | 0.74 | 0.36 | 0.66 |
| 10 | 0.01 | 0.91 | 0.99 | 0.89 | 0.90 |
| 10 | 0.03 | 0.91 | 0.97 | 0.84 | 0.88 |
| 10 | 0.1 | 0.91 | 0.91 | 0.69 | 0.81 |
| 10 | 0.3 | 0.91 | 0.76 | 0.33 | 0.62 |
<!-- end of early -->

## The tool for CalculiX

`calculix_life.py` reads input files of the finite element program CalculiX. Each file is the same body under
the same load, with the cracks at one stage. The tool prints the least time to reach each stage by Theorem 2. With a
redistribution time (`--redistribution`) it also prints the one with early creep by Theorem 6.
It is used like this, and `--help` explains the options:

```sh
python calculix_life.py start.inp=0 longer.inp=0.5 longest.inp=1 --growth 0.01 --exponent 0.85 --front 2 --copies 2
```

**Why not take Ω from CalculiX?** Theorem 2 needs an upper value of Ω at the later stages and a lower value at
the start. The displacement rate of a finite element run gives an estimate. In the cases tried it was too low, by
a sixth with ten elements across the plate, and then the time comes out too long. So the tool computes Ω itself, on
the mesh of the file, from both sides:

- **From above** with stresses that are linear in each triangle and balance the loads exactly. By the minimum
  principle every such field gives an upper value.
- **From below** with velocities that are quadratic in each triangle and that the supports allow. In plane strain
  and in bodies of revolution they keep the volume at every point. By the same principle every such field gives a
  lower value.

The integrals are taken on the safe side, and the triangles are halved where the two fields differ until the two
values are 1 % apart. Without rounding, both values are safe for every set of triangles, so the refinement may stop anywhere. This is proved for
plane bodies (`Mesh.two_sides_plane` in `CrackLifeNotes/TwoValues.lean`) and for bodies of revolution that do not reach the axis (`Mesh.two_sides_ring`). The conditions are that the
triangles cover the body, that the stresses are in balance across every side and with the loads, and that the velocities are continuous, allowed by the
supports and, where this is required, keep the volume. That the code meets them, and its rounding, are tested and not proved. What rounding leaves of the
balance and of the volume is checked in each run.

**Does the tool read the file as CalculiX does?** If CalculiX is installed, it computes two linear runs. One is the file itself
with a linear material. The other is a file made from what the tool understood, with the same elements. Their energies must agree
to 1 part in 100 000. The tool also checks that the surface and the crack faces of its triangles are those of the elements.

**Are the files stages of one component?** The tool lays the surface of each later file on that of the first and compares supports, pressure and the sides
that move as one on every piece. The forces must be the same too. Only two differences are allowed: two new faces that lie on each other without load, and a part of a plane of symmetry that
is no longer held. No body has two parallel planes of symmetry, so they are refused. Such a part must be exactly parallel to an axis, and in a body of revolution normal to its axis. Cracks on two such planes, in one file or in different ones, need at least four `--copies`. No load may act on
the faces of a crack or beside it on its plane of symmetry, and no crack may begin at a side under pressure. The body may not lie on both sides of a plane of symmetry. Places in two files are the same
only if they are nearer than one part in 10¹² of the size of the body. (Along a side the limit is four times this.) So the files must describe the same body in all digits.
The mesh inside may differ, and so may the nodes on sides that are parallel to an axis. A curved side needs the same nodes in all files. A slanted side needs the same nodes or
places with about 14 digits.

In one file, two faces are taken as a crack if they are nearer than 1/100 000 of the size of the body. A crack that is drawn wider open is taken as a notch. If pressure gets into it, the pressure must
act on its faces in the files. The tool then refuses a crack that grows from it. The tool cannot see that such a pressure is missing. The area
of the new faces is measured and used for the time. The area that is typed in must agree with it to 0.2 %. The tool also prints the area of the cracks inside the first
file and the area on each plane where a support is gone, so that a crack that is there by mistake can be seen.

**How close is the least time?** A plate of width 1 and length 1 with one crack in the middle that grows from 0.1 to
0.6 of the width, with q = 0.85. *Crack lengths* is the number of files. The life is computed with C\* from the
slope of Ω between the two values, and with the C\* of `crack_life.py`, whose mesh makes C\* too low. That life is therefore too long.

<!-- plate -->
| n | Crack lengths | Least time | Life, C\* from the slope of Ω | Ratio | Life, C\* of crack_life.py | Ratio |
|---|---|---|---|---|---|---|
| 3 | 2 | 0.1164 | 0.2137 | 0.54 | 0.2188 | 0.53 |
| 3 | 6 | 0.2036 | 0.2137 | 0.95 | 0.2188 | 0.93 |
| 3 | 11 | 0.2082 | 0.2137 | 0.97 | 0.2188 | 0.95 |
| 10 | 2 | 0.001833 | 0.0477 | 0.04 | 0.0510 | 0.04 |
| 10 | 6 | 0.04169 | 0.0477 | 0.87 | 0.0510 | 0.82 |
| 10 | 11 | 0.04574 | 0.0477 | 0.96 | 0.0510 | 0.90 |
<!-- end of plate -->

**A pipe** under internal pressure with a ring crack that grows from the outside, from 4 to 16 mm deep in a wall of 40 mm (`example.py`). The
pipe and its loads are made up. The exponent of the creep law, n = 10.18, and the least ductility, 0.026, are those of Type 316H steel at 550 °C
[11, eq. 5.1 and section 3.5]. **The constant A is twice that of the steel.** The steel has 8.876·10⁻³⁵ per second, or 3.195·10⁻³¹ per hour, for
stresses in MPa. The doubling is a margin for the scatter of the creep rate. The size of the margin is assumed. It is on the safe side: Ω is proportional to A, and in steady creep a factor r on all values of Ω
multiplies the least time by r^(−q) (`margin` in `CrackLifeNotes/BarSlopes.lean`). With the constant of the steel itself and q = 0.85 the time would be 1.80 times as long.

<!-- pipe -->
```text
$ python calculix_life.py pipe_04.inp=0 pipe_08.inp=4624.42 pipe_12.inp=9148.32 pipe_16.inp=13571.7 --growth 16.26 --exponent 0.85 --front 1168.7 --copies 2 --redistribution 2.85e+06
body of revolution, creep rate 6.39072e-31 * stress^10.18
The first file has cracks of the area 0, without those on planes of symmetry.
Note: CalculiX 2.21 takes the creep constant as 1e-20. This program does not.
Taken as crack growth: in pipe_08.inp the support is gone by 4624.42 on the plane y = 0.
Taken as crack growth: in pipe_12.inp the support is gone by 9148.32 on the plane y = 0.
Taken as crack growth: in pipe_16.inp the support is gone by 13571.7 on the plane y = 0.
pipe_04.inp: read as CalculiX reads it. Linear energy 1.315e+10 there, 1.316e+10 to 1.318e+10 here.
pipe_08.inp: read as CalculiX reads it. Linear energy 1.351e+10 there, 1.354e+10 to 1.358e+10 here.
pipe_12.inp: read as CalculiX reads it. Linear energy 1.423e+10 there, 1.429e+10 to 1.436e+10 here.
pipe_16.inp: read as CalculiX reads it. Linear energy 1.544e+10 there, 1.553e+10 to 1.565e+10 here.

file                       added area  creep power, from           to   least time  with early creep
pipe_04.inp                         0          0.0023933    0.0024016            -                 -
pipe_08.inp                    4624.4          0.0046168    0.0046561    5.624e+04         1.844e-06
pipe_12.inp                    9148.3           0.014624     0.014679    7.148e+04         9.125e-06
pipe_16.inp                     13572           0.057209     0.057667    7.573e+04          1.34e-05
Note: the least time in steady creep is below the redistribution time. The cracks may grow to the end in early creep. R5 uses its formula only for slow growth.

The least time holds for steady creep under this load if
- the component is as in the first file at the start,
- all new cracked area is swept by fronts of cracks that are there from the start: no crack appears,
  and no strip that is left breaks at once,
- no other cracks with the same added area have a higher creep power than the upper value above,
- the fronts together are never longer than --front, and none grows faster than the growth law,
- the cracks stay open, no load acts on their faces, and pressure gets into no gap where the
  files have none,
- the planes on which a support is gone are planes of symmetry of the component.
The least time with early creep holds if also
- no front grows faster than the growth law with C(t) in place of C*, and C(t) is not above that of
  R5 for the redistribution time that was given,
- the body does not yield when it is loaded, and the load is constant from then on,
- there is no primary creep. If there is, its rate must be that of secondary creep times one factor
  for the whole body, which is never below 1. The printed value is then not a time, but a
  lower bound of the integral of this factor over the time. At a constant reference stress, this
  integral is the time in which secondary creep alone gives the same creep strain. The cracks can
  be faster.
The redistribution time counts secondary creep only.
Damage away from the cracks is left out. See README.md.
```
<!-- end of pipe -->

Areas are in mm², times in hours. This is not a life of a real pipe: see the last lines of the output.

**Early creep decides for this pipe.** Its redistribution time is estimated as G/C\* from the first two millimetres of growth. It
is far longer than the least time in steady creep, so with this growth law nothing is left of the guarantee. The result depends mostly on the growth law.
The table has the least times in hours to a depth of 16 mm, without primary creep. The first law is that of the output above.

<!-- rings -->
| Growth law | Steady creep | Early creep, τ = 2,850,000 h | twice this τ |
|---|---|---|---|
| 3 (C\*)^0.85 / ductility, times 50 for plane strain | 75,000 | 1.3e-05 | 2.6e-07 |
| 3 (C\*)^0.85 / ductility, plane stress | 3,700,000 | 1,000,000 | 54,000 |
| upper line of long tests [8] | 2,100,000 | 240,000 | 41,000 |
<!-- end of rings -->

The laws are in mm/h for C\* in MJ/m²h. The first two are eqs. 5.20 and 5.19 of Webster and Ainsworth [10]. They have q = 0.85 and the ductility 0.026. The source
calls the law for plane strain an approximate upper bound. The third law is the upper line of long tests on Type 316H steel at 550 °C [8]. It is 16.47 (C\*)^0.73, the mean line 9 (C\*)^0.73 times
1.83, and has q = 0.73. The C\* in this pipe is far below that in the
tests. By another source [9], R5 uses C\* and the formula for C(t) only for slow growth: the crack may grow by at most half of K²/σ_ref² in one redistribution
time. The first law breaks this condition, also for steady creep.

**What it takes.** Plane stress, plane strain and bodies of revolution that do not reach the axis (elements CPS,
CPE and CAX with 3, 4, 6 or 8 nodes), one material in Norton creep, pressure, supports in x and y, and sides that move as
one with a force on them. Curved sides are taken as straight between the nodes. Keywords that it
does not know are refused, among them those of contact and plasticity, and so are three-dimensional elements, body forces, single
forces on a node, supports on a line inside the body, a body in several pieces, and a node on the side of an element that does not have it.

**What it does not check.** That the cracks in the files are the worst ones with their area, that `--front` is never
exceeded, that the cracks stay open, and that the growth law is an upper one. No load may act on the crack faces, so a crack
that grows from the pressurised side of a pipe is not covered. Plane stress is a model of a thin plate, and the lower value holds for the model only.
The minimum principle for the velocities (`velocity_bound`) is in `CrackLifeNotes/Bounds.lean`. The rule for the integrals (`corner_rule`,
`ring_rule`: a convex function on a triangle is at most the mean of its corner values) is in `CrackLifeNotes/CornerRules.lean`.

`test_calculix_life.py` compares the tool with exact solutions (bars, a tube under pressure), with fields far from the
best ones, with other meshes, other units and CalculiX, and tries files that it must refuse. It also plants the errors in reading
that are listed at the end. For two cracked plates in plane strain it checks that Ω lies between the two estimates with the factor
(√3/2)^(n+1).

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
- **Known.** Early creep costs about one redistribution time. Ainsworth [5] integrates a formula for C(t) and describes the
  effect by the factor 1 + ε_e/ε_c. In secondary creep at one stress this is (T + τ)/T. R5 has a rule that doubles the growth rate until the redistribution time, as
  reported in [9]. For longer times this also gives T + τ. Budden et al. [6] bound the growth rate by the sum of the values
  for short and for long times. By [4], early creep can be neglected under constant load once the creep strain at the
  reference stress exceeds the elastic strain. Of [4], [5] and [6] only the abstracts were read.
- **Not found.** A guaranteed time for creep crack growth from the creep power, the steps of Theorem 2,
  Theorem 4, and, without primary creep, the loss of one redistribution time as a proved bound for many cracks that affect each other.

## Not known, not checked

- **The growth law in early creep.** Theorem 6 assumes that the formula for C(t) with the chosen τ is an upper value. Here this was
  tried only for cracks that do not grow, in antiplane shear. The formula was derived for such cracks. For growing
  cracks C(t) is the usual assumption. For n above 3 the field at the tip of a growing crack depends on its speed.
- **Yielding when the load is applied**, thermal stresses, residual stresses and loads that act more than once are not in Theorem 6.
- **Primary creep** is covered only if its rate is a factor h(t) times that of secondary creep, with one h for the whole body. This is time hardening.
  By [9], R5 uses strain hardening. The factor then depends on the history of the stress and differs from place to place.
- **The time before a crack starts to grow** is not counted. This is on the safe side.
- **Loads that change**, and loads from imposed displacement.
- **Front length.** S has to be bounded from elsewhere. For cracks of irregular shape this can be hard.
- **Bars whose contraction is hindered in both transverse directions**, and clamped ends. Theorem 4 is not proved for them. Hindrance in one
  direction is covered by the theorems after Theorem 4.
- **Growth law.** It is a fit to tests with scatter. D has to be an upper value.
- **Condition 3 for a real crack** is the usual energy meaning of C\*. It was not derived here for fronts of any
  shape.
- **The local stress field** is not in Lean. Its creep power is computed by adding up over a grid, for
  symmetric cracks only.
- **Three dimensions** are in the theorems, but no crack in three dimensions was computed.
- **Large deformation and damage away from the cracks** are left out.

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

**The tool for CalculiX.** A reviewer found these before it was added here. Every error in reading now has a test.

1. A crack one element side long was closed when the nodes in the middle of its faces were left out. A least time came out as 0.0271,
   and the true one was 0.0052.
2. Supports on a line inside the body held only single points of it after refinement. The lower value was then too high.
3. A node in the middle of one element's side that is a corner of its neighbours was left out. This cut a hole.
4. In a set given with \*ELEMENT, the first number of a second line was taken for an element. A pressure then acted in the wrong place.
5. The check with CalculiX used the loads as the tool had read them, so it could not find such an error, and it allowed 20 %.
6. Stages with other supports were accepted, and the areas that are typed in were not compared with the files.
7. The printed conditions left out the loads on the crack faces. The example, a pipe with a crack from its pressurised inside, broke
   this condition. With the pressure on the crack faces, the time would have been 95 800 h and not the printed 153 600 h.
8. Correct files with coarse meshes or with supports inside the step were refused.
9. Printed upper values were rounded to the nearest digit and not upwards.

A second reviewer found these after the first corrections.

10. Two sides could exchange their forces from one file to the next. A pressure could move, shrink or vanish. The tool compared only two points on each side. One time came out as 0.129,
    and the right one was 0.0032.
11. Elements that are joined to a larger element at three or more places were accepted, although the body is open between these places.
12. The volume could differ by 0.1 %, and the area that is typed in by 0.2 %. The time was then up to 32 % and 0.4 % too long. "inf" was accepted as an area.
13. The check with CalculiX used the numbers of the sides twice, so an error in them would have cancelled out. There was none. A test compares them with CalculiX now.
14. Correct files were refused: a body in plane strain between walls, a force on a node outside the body to which a side is joined, numbers such as 1.D0, and OP=NEW.

A third reviewer found these.

15. A support that lets go on a side that is no plane of symmetry was counted as crack area. One time came out as 1.072, and the right one was 0.044.
16. A load on the face of a crack that is there from the start was accepted in silence. One time was 1.9 times too long.
17. Places were compared with a tolerance that follows the length of the body. In a body 500 times as long as wide, a wall 1.9 % thicker was accepted.
    The time was 2.5 times too long.
18. Correct files were refused: a fine mesh at the crack in a long pipe, and a body under high pressure from all sides.
19. A pressure on an element that does not exist ended in an error of the program without an explanation.

Two more reviewers looked at early creep and at the tool with the corrections above. A third read `theory.html`. They found these.

20. "Early creep costs at most one redistribution time" was said without its condition, no primary creep. With h = 2 the example of 90 000 h is
    about 50 000 h.
21. The table of what early creep costs had q = 0.8 for n = 3, above n/(n + 1). It now has q = 0.7.
22. The table of C(t) had an error from the time steps of up to 0.09 in the last column. It is now extrapolated to small steps.
23. The Lean proof of Theorem 6 needed a continuous h, which the text did not say. The proof now covers every h with a finite integral.
24. The tool said that a body with T_s < τ is "in early creep all the time". A lower bound does not prove that.
25. In a body more than 25 000 units long, two planes of symmetry counted as one. One time was 28 times too long. (Correction 15 did not reach this case.)
26. Two parallel planes, and planes in different files, were counted wrongly. The times were up to 28 times too long.
27. A wall that was 0.02 % thicker in a slender body was accepted. The time was 5 times too long. (Correction 17 did not reach this case.)
28. A crack that begins at a side under pressure was accepted without this pressure on its faces. The time was up to 6 times too long.
29. The printed conditions did not say that a crack may not appear at once.
30. Correct files were refused: a small error in the places of nodes, and places with six digits beside small elements.
31. On the page `theory.html`, the theorem was said without a constant load, steady creep and the condition on the arrangement of the cracks. A drawing
    contradicted its caption.

Another reviewer read corrections 20 to 31 and found that two of them, 27 and 30, had made the tool unsafe.

32. For correction 30, places could differ by 1 % of the shortest side. The edge of a load could then move along a side by four times as much, unseen. In a
    body 1000 long the time was 23 times too long. Before the correction the limit was tighter, but in one case the time was still 5 times too long. The end of a
    support had the same fault.
33. For correction 27, the volume between the sides was compared with the volume of the whole body. In a neck the creep power is far above the mean, and there the
    time was 7 times too long. Both rules are gone. Places must now agree to one part in 10⁹. A thicker wall, a moved edge of a load and a
    moved end of a support are tests now.
34. A body on both sides of a "plane of symmetry" was accepted.
35. The heading on early creep in `theory.html` had no condition. This is correction 20 again.

One more reviewer read corrections 32 to 35 and found these.

36. For correction 32 the strict limit was also used inside one file, where the tool looks for faces that are close together. A crack that was drawn open by a millionth of the
    size of the body was then no crack. If it began at a side under pressure, the files were accepted, and the time was 2.1 times too long. The strict limit now holds only between
    files.
37. One part in 10⁹ was still too wide for very slender bodies. For a strip 2500 times as long as wide the time was 8 % too long. The limit is now one part in 10¹².
38. The text said that places with many digits are enough for curved sides. They are not. Curved sides need the same nodes.

Later corrections are in [`corrections.md`](corrections.md). No reviewer has read corrections 36 to 38. The author ran most of the reviewers' files for corrections 32 to 37 again. The unsafe
ones are refused. The correct ones are accepted, except slanted sides with other nodes and fewer than 14 digits, and one typed-in area that was off by more than 0.2 %.

## References

1. G. Lazzaroni, R. Toader, [A model for crack propagation based on viscous approximation](https://cvgmt.sns.it/media/doc/paper/1632/L-T-10.pdf), eq. 7.3.
2. D. Knees, A. Mielke, C. Zanini, [WIAS preprint 1268](https://www.wias-berlin.de/preprint/1268/wias_preprints_1268.pdf), Lemma 5.1.
3. M. Y. He, J. W. Hutchinson, 1981, [paper on cracks in power-law materials](https://groups.seas.harvard.edu/hutchinson/papers/360.pdf).
4. R. A. Ainsworth, P. J. Budden, 1990, [Crack tip fields under non-steady creep conditions, part 2](https://www.osti.gov/etdeweb/biblio/7025426).
5. R. A. Ainsworth, 1989, [Stress redistribution effects on creep crack growth](https://doi.org/10.1007/978-94-009-1117-8_2), Mechanics of Creep Brittle Materials 1, 13–21.
6. P. J. Budden, D. W. Dean, C. E. Turner, 1991, [Creep crack growth prior to stress redistribution](https://doi.org/10.1007/978-94-011-3688-4_8), Mechanics of Creep Brittle Materials 2, 90–99.
7. D. Linkens, E. P. Busso, D. W. Dean, 1995, [Predictions of non-steady asymptotic crack tip fields in power law creeping materials](https://www.osti.gov/etdeweb/biblio/235191).
8. A. Mehmanparast et al., 2016, [Effects of plastic pre-straining level on the creep deformation, crack initiation and growth behaviour of 316H stainless steel](https://strathprints.strath.ac.uk/79314/), Table 5.
9. Argonne National Laboratory, [ANL-19/13](https://www.nrc.gov/docs/ML2009/ML20099A140.pdf), pages 80 to 82.
10. G. A. Webster, R. A. Ainsworth, 1994, High Temperature Component Life Assessment, eqs. 4.73 (p. 111), 4.82 (p. 113), 5.19 and 5.20 (p. 147).
11. J. Cakstins, 2020, Effect of a Pressurised CO₂ Environment on Deformation and Failure Behaviour of Type 316H Steel Under Creep Conditions, PhD thesis, The University of Manchester.
