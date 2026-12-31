# Energy at the tip of a crack that grows in a creeping solid

**Draft.** Not a paper of the series and not sealed. The theorems are proved in Lean and the numbers come
from a program. One reviewer who started from nothing could not break T1 or T2, but found seven faults in the
text and the numbers around them. They are corrected and listed at the end. The corrections have not been
reviewed again.

A crack grows at a steady speed $v$ in an elastic solid that creeps. The load supplies energy. Part of it
is lost by creep around the tip. Does anything arrive at the tip itself, where the surfaces separate? In
anti-plane shear with power-law creep of exponent $n \ge 3$, under the conditions below, the answer is no.

| File | Content |
|---|---|
| [`CrackTipEnergy.lean`](CrackTipEnergy.lean) | Definitions, T1, T2 and an example with numbers |
| [`tip_numbers.py`](tip_numbers.py) | Attempts to break T1 with numbers, and the tables below |

## Statement

The coordinates move with the tip. The crack lies on $y = 0$, $x < 0$ and grows towards positive $x$.
$\tau = (\tau_{xz}, \tau_{yz})$ is the shear stress, $\mu > 0$ the shear modulus, $\gamma = \tau/\mu + \gamma^c$ the
strain and $\gamma^c$ the creep strain. Stress and strain are measurable functions. Inertia is neglected.

**Conditions**, in a disc of radius $R$ around the tip, off the line $y = 0$:

1. **Steady power-law creep.** $\dot\gamma^c = A|\tau|^{n-1}\tau$ with $A \ge 0$. The field moves with the tip, so
   $\partial\gamma^c/\partial x = -(A/v)\,|\tau|^{n-1}\tau$, with $v > 0$.
2. **Bounded creep strain ahead.** The material enters the front of the disc with a bounded creep strain.
3. **Envelope of finite dissipation.** $|\tau| \le T(r)$ at every point, where $T$ does not increase with the
   distance $r$ from the tip, and $\int_0^R T^{n+1} r\,dr$ is finite. For $A > 0$ this integral times $2\pi A$ is
   the creep dissipation that belongs to the envelope.

**Energy flux.** The energy per unit area of new crack that passes through the circle of radius $r$ towards the tip is

$$\Phi(r) = \int_{-\pi}^{\pi} \Big( \frac{|\tau|^2}{2\mu}\cos\theta - \tau_n\,\gamma_x \Big)\, r\,d\theta ,$$

where $\tau_n$ is the traction on the circle and $\gamma_x$ the $x$ component of the strain. If the crack faces carry no
traction, this is all the energy that enters the disc.

**T1.** If the three conditions hold and $n \ge 3$, then $\Phi(r) \to 0$ as $r \to 0$.

**T2.** For $1 < n < 3$ the conditions of T1 admit a field with $\Phi(r) \to K^2/(2\mu)$, for any $K$. The field is
the elastic one, $\tau = K(2\pi r)^{-1/2}(-\sin\tfrac{\theta}{2}, \cos\tfrac{\theta}{2})$, with the creep strain that it leaves
behind. So $n \ge 3$ cannot be left out of T1.

T1 does not use equilibrium or compatibility, so it also holds with them. The field of T2 need not be compatible, so T2
says nothing about a real crack with $n < 3$. Table 3 has some computed cases.

**Condition 3 cannot be weakened to a finite dissipation of the field itself**, as long as equilibrium and compatibility
are not used. Whether they would be enough is open. Take $n = 4$, $R = 1$, $\tau_{yz} = 0$ and
$\tau_{xz} = r^{-0.38}\sin^2\tfrac{\theta}{2} + \psi(x)\,|y|^{-0.18}$, with
$\psi = \sin^2 2\pi(x-\tfrac14)$ for $\tfrac14 < x < \tfrac34$ and zero elsewhere. Conditions 1 and 2 hold. $|\tau|^5$ grows like $r^{-1.9}$ at the tip and like $|y|^{-0.9}$ at
the line, so its integral is finite. But the strip ahead of the tip leaves a creep strain of the order $|y|^{-0.72}$ in the
material, and the flux grows like $r^{-0.38-0.72+1} = r^{-0.1}$ (Table 2). This is a calculation with exponents and
numbers, not a Lean proof.

**Interpretation.** Take a growth criterion that asks for a fixed positive energy at the tip. A crack that grows steadily in
anti-plane shear, with $n \ge 3$ and conditions 1 to 3, does not meet it. If such a criterion is to hold with $n \ge 3$, one of
these conditions has to fail close to the tip. A cohesive zone, damage or another creep law at high stress are candidates. T1 does
not say which is right.

## Proof

1. *Stress.* $T$ does not increase, so $T(r)^{n+1} r^2/4 \le \int_{r/2}^{r} T^{n+1}s\,ds$. The right side tends to zero,
   because the whole integral is finite. Hence $T(r)$ is smaller than any multiple of $r^{-p}$ near the tip, with $p = 2/(n+1)$.
2. *Creep strain.* A material point travels along a line at the height $y$. Its creep rate is of the order
   $T^n$, smaller than any multiple of $(x^2+y^2)^{-np/2}$. As $np > 1$, the integral along the line gives
   $|\gamma^c| \le M + \varepsilon |y|^{1-np}$, for every $\varepsilon > 0$ with some $M$.
3. *Creep part of the flux.* On the circle $y = r\sin\theta$, and $\int |\sin\theta|^{1-np} d\theta$ is finite. The product of
   stress, creep strain and $r$ is therefore of the order $\varepsilon\, r^{-p}\, r^{1-np}\, r = \varepsilon\, r^{\,2-(n+1)p} = \varepsilon$. This part vanishes
   for every $n > 1$. The bounded part $M$ gives a term of the order $r^{1-p}$, which vanishes because $p < 1$.
4. *Elastic part of the flux.* It is at most $3\pi\, r\, T(r)^2/\mu$, which is smaller than any multiple of $r^{1-2p}$, and
   $1 - 2p = (n-3)/(n+1)$. This is where $n \ge 3$ is needed.

Lean gives the integral of a function that is not integrable the value zero. `fluxDensity_integrable` shows
that T1 does not rest on this: for measurable fields the integrand of $\Phi(r)$ is integrable for small $r$.

## Numbers

All values are for $\mu = v = A = 1$. Table 1 uses conditions 1 to 3 and nothing else. Table 2 is the field above, which breaks
condition 3. Table 3 is a crack with power-law creep, equilibrium, compatibility and faces without traction. On the boundary of a
square of half width $R$ it has the displacement of the elastic field with $K = 1$.

<!-- numbers -->
**Table 1. Fields within conditions 1 to 3.** Largest energy flux of 8 smooth random fields, stress $r^{-s} f(\theta)$, $R = 1$.

| n | s | r = 0.1 | r = 1e-4 | r = 1e-7 | r = 1e-10 |
|---|---|---|---|---|---|
| 2 | 0.647 | 6.8 | 14 | 90 | 6.8e+02 |
| 2.5 | 0.554 | 3.2 | 3.1 | 4.5 | 8.2 |
| 3 | 0.485 | 3.4 | 2.4 | 1.7 | 1.2 |
| 4 | 0.388 | 4.9 | 1.9 | 1.2 | 0.76 |
| 6 | 0.277 | 3.6 | 0.91 | 0.59 | 0.39 |
| 9.82 | 0.179 | 2.5 | 1.1 | 0.72 | 0.47 |

**Table 2. Finite dissipation without an envelope of finite dissipation**, $n = 4$, $R = 1$. The two parts of the energy flux.

| r | 1e-3 | 1e-6 | 1e-9 | 1e-12 | 1e-15 |
|---|---|---|---|---|---|
| elastic part | 0.15 | 0.029 | 0.0054 | 0.001 | 0.0002 |
| creep part | 3.6 | 4.5 | 7.6 | 15 | 29 |

**Table 3. Crack with equilibrium and compatibility.** Energy flux through a square of half width r around the tip.

| n | R | cells | r = 0.1 | r = 0.01 | r = 1e-3 | r = 1e-4 | r = 1e-5 | exponent of r, 1e-5 to 1e-3 | (n-3)/(n-1) | stress exponent | limit 2/(n+1) | error of the energy balance |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 1 | 5000 | 0.259 | 0.21 | 0.196 | 0.191 | 0.19 | 0.01 | none | 0.497 | 0.667 | -0.1 % |
| 2 | 1 | 10368 | 0.259 | 0.21 | 0.196 | 0.191 | 0.19 | 0.01 | none | 0.498 | 0.667 | -0.0 % |
| 2 | 100 | 10368 | 0.0237 | 0.022 | 0.0215 | 0.0213 | 0.0213 | 0.00 | none | 0.500 | 0.667 | +0.5 % |
| 2.5 | 1 | 5000 | 0.297 | 0.23 | 0.201 | 0.187 | 0.18 | 0.02 | none | 0.487 | 0.571 | -0.0 % |
| 2.5 | 1 | 10368 | 0.297 | 0.23 | 0.201 | 0.187 | 0.179 | 0.03 | none | 0.487 | 0.571 | +0.0 % |
| 2.5 | 100 | 10368 | 0.09 | 0.0798 | 0.0747 | 0.072 | 0.0705 | 0.01 | none | 0.493 | 0.571 | +0.2 % |
| 3 | 1 | 5000 | 0.322 | 0.236 | 0.184 | 0.151 | 0.127 | 0.08 | 0.00 | 0.326 | 0.500 | +0.2 % |
| 3 | 1 | 10368 | 0.323 | 0.236 | 0.184 | 0.15 | 0.126 | 0.08 | 0.00 | 0.330 | 0.500 | +0.2 % |
| 3 | 100 | 10368 | 0.184 | 0.15 | 0.126 | 0.109 | 0.0956 | 0.06 | 0.00 | 0.354 | 0.500 | +0.3 % |
| 4 | 1 | 5000 | 0.351 | 0.216 | 0.118 | 0.0598 | 0.0294 | 0.30 | 0.33 | 0.276 | 0.400 | +0.9 % |
| 4 | 1 | 10368 | 0.352 | 0.216 | 0.117 | 0.0593 | 0.0291 | 0.30 | 0.33 | 0.276 | 0.400 | +0.6 % |
| 4 | 100 | 10368 | 0.313 | 0.202 | 0.113 | 0.0584 | 0.0289 | 0.30 | 0.33 | 0.275 | 0.400 | +0.8 % |
| 6 | 1 | 5000 | 0.369 | 0.155 | 0.0479 | 0.0134 | 0.00361 | 0.56 | 0.60 | 0.207 | 0.286 | +1.2 % |
| 6 | 1 | 10368 | 0.372 | 0.154 | 0.0474 | 0.0132 | 0.00354 | 0.56 | 0.60 | 0.206 | 0.286 | +0.8 % |
| 6 | 100 | 10368 | 0.371 | 0.155 | 0.0477 | 0.0133 | 0.00358 | 0.56 | 0.60 | 0.206 | 0.286 | +1.2 % |
| 9.82 | 1 | 5000 | 0.359 | 0.101 | 0.0217 | 0.00424 | 0.000803 | 0.72 | 0.77 | 0.118 | 0.185 | +0.8 % |
| 9.82 | 1 | 10368 | 0.362 | 0.1 | 0.0214 | 0.00416 | 0.000785 | 0.72 | 0.77 | 0.118 | 0.185 | +0.6 % |
| 9.82 | 100 | 10368 | 0.366 | 0.101 | 0.0216 | 0.00422 | 0.000818 | 0.71 | 0.77 | 0.118 | 0.185 | +0.9 % |

At n = 3 and R = 100 the inverse of the flux grows by 1.23, 1.26, 1.27, 1.27 in the four decades from r = 0.1 to r = 1e-5.

The energy supplied through the outermost contour is 0.40 to 0.50. The elastic field alone supplies 0.5.
<!-- end of numbers -->

- **Table 1.** The stress is close to the largest that condition 3 allows, so the fall for $n \ge 3$ is slow.
- **Table 3, $n > 3$.** The exponent of $r$ lies near $(n-3)/(n-1)$, the value that follows from the known stress $r^{-1/(n-1)}$ at
  the tip of a growing crack [1]. For $n = 4$, 6 and 9.82 the flux at $r = 10^{-5}$ is nearly the same for both values of $R$.
- **Table 3, $n = 3$.** The flux falls like one over a logarithm and is still far from zero at $r = 10^{-5}$. Here only the proof shows
  the limit.
- **Table 3, $n = 2$ and $2.5$.** In these cases the flux levels off, and energy is left for the tip. How much depends strongly on $R$:
  compare the rows for $n = 2$ with $R = 1$ and $R = 100$. No single value belongs to $n = 2$.
- **Condition 3 in Table 3.** The stress exponent describes how the largest stress outside $r$ grows between $r = 10^{-3}$ and $10^{-5}$.
  Condition 3 holds for a power law with an exponent below $2/(n+1)$. All computed cases are below. This is a check over the computed
  distances and not down to the tip.
- **Error of the energy balance.** Flux at $r = 10^{-5}$ plus the dissipation outside it, compared with the supply.

## Not known or not shown

- **Condition 3 is an assumption.** Whether every crack with equilibrium, compatibility and finite dissipation meets it is not
  known here.
- **Only anti-plane shear.** In the opening mode the flux also contains the rotation, and step 2 does not bound it.
- **Only steady growth.** A stationary crack and the start of growth are not covered.
- **Only power-law creep up to the tip.** No primary creep, no damage, no change of law at high stress, no large strains.
- **Novelty is not established.** The scaling and the special role of $n = 3$ have been known since [1]. Two searches found no
  proof of T1, but papers were read as abstracts and excerpts only.
- **The energy balance** (supply = flux at the tip + dissipation) was checked with numbers and is not proved in Lean.

## Corrections after the first review

| Fault in the first text | Now |
|---|---|
| The interpretation spoke of "this model" and left out condition 3, steady growth and anti-plane shear | All conditions named |
| It was called unknown whether finite dissipation of the field is enough | It is not, without equilibrium and compatibility. Table 2 |
| Condition 3 was explained as finite dissipation also for $A = 0$ | The integral itself has to be finite |
| "Real cracks with $n < 3$ keep some energy at the tip" | Said of the computed cases only |
| $R$ was not given and differed between the rows ($R = 1$ for $n < 3$, $R = 1000$ for $n \ge 3$) | $R$ in the table, and the same two values for every $n$ |
| Half of the random fields had jumps, which condition 1 does not allow | Smooth fields only |
| Measurable fields, faces without traction and the square contour were not mentioned. An error of 3 % was given without its case | Stated |

## Commands

From `series/`: `lake env lean ../drafts/crack-tip-energy/CrackTipEnergy.lean`.
From this folder: `python3 tip_numbers.py --write` (numpy and scipy).

[1] C. Y. Hui, H. Riedel, "The asymptotic stress and strain field near the tip of a growing crack under creep conditions",
International Journal of Fracture 17 (1981) 409-425.
