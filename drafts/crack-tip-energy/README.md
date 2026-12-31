# Energy at the tip of a crack that grows in a creeping solid

**Draft.** Not a paper of the series and not sealed. The theorems are proved in Lean and the numbers come
from a program. One reviewer who started from nothing could not break T1 or T2, but found seven faults in the
text and the numbers around them. They are corrected and listed at the end. The corrections and T3 have not been
reviewed yet.

A crack grows at a steady speed $v$ in an elastic solid that creeps. The load supplies energy. Part of it
is lost by creep around the tip. Does anything arrive at the tip itself, where the surfaces separate? With
power-law creep of exponent $n \ge 3$, under the conditions below, the answer is no in anti-plane shear (T1). For
loading in the plane, which includes the opening mode, the energy flux cannot settle at any value but zero (T3).

| File | Content |
|---|---|
| [`CrackTipEnergy.lean`](CrackTipEnergy.lean) | Definitions, T1, T2, T3 and an example with numbers for T1 and for T3 |
| [`tip_numbers.py`](tip_numbers.py) | Attempts to break T1 with numbers, Tables 1 to 3 |
| [`opening_mode.py`](opening_mode.py) | The algebra of T3 derived again, and Table 4 |

## Anti-plane shear: statement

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

## Loading in the plane: statement

This covers the opening mode, in-plane shear and any mixture of them, in plane strain or plane stress. The stresses are
$\sigma_{xx}$, $\sigma_{yy}$, $\sigma_{xy}$ and $\sigma_{zz}$, and the displacements $u_x$ and $u_y$.

**Conditions**, in a disc of radius $R$ around the tip, off the line $y = 0$:

1. **Elastic strain and steady power-law creep.** The strain is the elastic strain of an isotropic solid with $E > 0$ and any
   Poisson's ratio, plus the creep strain. $\dot\varepsilon^c_{ij} = \tfrac32 A\,\sigma_e^{\,n-1} s_{ij}$ with the von Mises stress $\sigma_e$, the
   deviatoric stress $s_{ij}$ and $A \ge 0$. The field moves with the tip, so $\partial\varepsilon^c_{ij}/\partial x = -\dot\varepsilon^c_{ij}/v$, with $v > 0$.
2. **Bounded creep strain ahead**, as before.
3. **Envelope of finite dissipation.** All four stresses are at most $T(r)$ in size. $T$ does not increase with $r$, and
   $\int_0^R T^{n+1} r\,dr$ is finite.
4. **Vertical equilibrium**, $\partial\sigma_{xy}/\partial x + \partial\sigma_{yy}/\partial y = 0$. Horizontal equilibrium is not needed.
5. **The line $y = 0$.** Behind the tip $\sigma_{yy}$ tends to zero at both faces. Ahead of the tip $\sigma_{yy}$ and $u_y$ do not jump.
6. **Regular fields away from the tip.** $\sigma_{yy}$, $\sigma_{xy}$ and the displacements are differentiable. Outside every circle
   around the tip the displacements are bounded and $\partial u_y/\partial x$ is integrable. Stresses and creep strains are measurable.

**Energy flux** through the circle of radius $r$, with the elastic energy $U$ per unit volume and the traction $t$ on the circle:

$$\Phi(r) = \int_{-\pi}^{\pi} \Big( U\cos\theta - t\cdot\frac{\partial u}{\partial x} \Big)\, r\,d\theta .$$

**T3.** If the six conditions hold and $n \ge 3$, then

- **(a)** the weighted mean of $\Phi$ over the circles between $r/2$ and $r$ tends to zero with $r$:
  $\int_0^r \frac{2\rho}{r^2}\,\kappa(\rho^2/r^2)\,\Phi(\rho)\,d\rho \to 0$ for every twice differentiable weight $\kappa(s)$ that is zero outside $\tfrac14 < s < 1$;
- **(b)** if $\Phi(r)$ has a limit as $r \to 0$, the limit is zero;
- **(c)** if $\Phi$ does not increase towards the tip, that is $\Phi(r_1) \le \Phi(r_2)$ for $r_1 < r_2 < R$, then $\Phi(r) \to 0$.

The extra condition of (c) is what a balance of energy gives when the faces do no work, because creep only takes energy away. This
balance is not proved here, so the condition stands in the statement.

T3 is weaker than T1. T1 bounds the flux on every small circle. T3 (a) bounds a mean, and does not exclude a flux that swings
about zero without a limit.

## Interpretation

Take a growth criterion that asks for a fixed positive energy at the tip, that is a positive limit of $\Phi(r)$. A crack that
grows steadily with $n \ge 3$ does not meet it in anti-plane shear under conditions 1 to 3, nor under loading in the plane under
conditions 1 to 6. If such a criterion is to hold with $n \ge 3$, one of these conditions has to fail close to the tip. A cohesive
zone, damage or another creep law at high stress are candidates. The theorems do not say which is right.

## Proof of T1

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

## Proof of T3

Steps 1 and 2 carry over, with the constants of the von Mises stress. What is new is the term $t\cdot\partial u/\partial x$. It contains
$\partial u_y/\partial x$, and with it the rotation of the material. The strains do not bound the rotation.

1. *Force function.* By conditions 3 to 5 there is a function $\psi$ with $\partial\psi/\partial x = \sigma_{yy}$ and $\partial\psi/\partial y = -\sigma_{xy}$. It is the
   vertical force that crosses a cut from the face of the crack to the point. It is zero on both faces, does not jump ahead of the
   tip, and is of the order $r\,T(r/4)$ between the circles $r/2$ and $r$.
2. *Mean over circles.* The flux is multiplied by a smooth weight, which is zero outside the ring between $r/2$ and $r$, and integrated over
   the ring.
3. *The rotation drops out.* With $\psi$, all terms with $\partial u_y/\partial x$ are the divergence of a vector field, up to terms that contain strains
   only. The vector field is zero on the two circles, zero on the faces and does not jump ahead of the tip. So its divergence has the
   integral zero.
4. *Estimate.* What is left contains only the energy, stresses, strains and $\psi$. It is at most a constant times
   $r\,T^2 + M\,r\,T + r^{p}\,T$ with $T = T(r/4)$ and $p = 2/(n+1)$. As $T$ is smaller than any multiple of $r^{-p}$, the last term vanishes for every
   $n > 1$, the second because $p < 1$, and the first because $1 - 2p \ge 0$, which is $n \ge 3$.
5. *(b) and (c)* follow from (a) with a weight of integral one, because the mean lies between the bounds of $\Phi$ on the ring.

`planeDensity_integrable` shows that the integrand of $\Phi(r)$ is integrable on almost every small circle, and T3 (a) in Lean contains
that the mean is a true integral. The algebra of step 3 is derived again in `opening_mode.py` with sympy, for arbitrary functions.

## Numbers

In Tables 1 to 3 all values are for $\mu = v = A = 1$. Table 1 uses conditions 1 to 3 and nothing else. Table 2 is the field above, which breaks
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

Table 4 is a crack in the opening mode, with $E = v = A = 1$. The other conditions of T3 are built into the calculation, as far as finite
elements meet them. Condition 3 is looked at below. On the boundary of a square of half width $R$ it has the displacement of the elastic field with $K = 1$.

<!-- opening mode -->
**Table 4. Opening mode**, plane strain, Poisson's ratio 0.3. Energy flux through a square of half width r around the tip.

| n | R | cells | r = 0.1 | r = 0.01 | r = 1e-3 | r = 1e-4 | r = 1e-5 | exponent of r, 1e-5 to 1e-3 | (n-3)/(n-1) | stress exponent | limit 2/(n+1) | error of the energy balance |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 1 | 4050 | 0.731 | 0.687 | 0.673 | 0.669 | 0.667 | 0.00 | none | 0.499 | 0.667 | -0.3 % |
| 2 | 1 | 16200 | 0.729 | 0.687 | 0.674 | 0.67 | 0.669 | 0.00 | none | 0.499 | 0.667 | -0.0 % |
| 2 | 100 | 4050 | 0.243 | 0.234 | 0.231 | 0.23 | 0.23 | 0.00 | none | 0.500 | 0.667 | -0.3 % |
| 2 | 100 | 16200 | 0.24 | 0.232 | 0.229 | 0.228 | 0.228 | 0.00 | none | 0.499 | 0.667 | +0.0 % |
| 2.5 | 1 | 4050 | 0.775 | 0.721 | 0.693 | 0.677 | 0.668 | 0.01 | none | 0.495 | 0.571 | -0.3 % |
| 2.5 | 1 | 16200 | 0.773 | 0.721 | 0.693 | 0.678 | 0.67 | 0.01 | none | 0.496 | 0.571 | -0.0 % |
| 2.5 | 100 | 4050 | 0.486 | 0.46 | 0.446 | 0.439 | 0.434 | 0.01 | none | 0.497 | 0.571 | -0.8 % |
| 2.5 | 100 | 16200 | 0.485 | 0.461 | 0.447 | 0.44 | 0.436 | 0.01 | none | 0.497 | 0.571 | -0.2 % |
| 3 | 1 | 4050 | 0.801 | 0.735 | 0.678 | 0.629 | 0.587 | 0.03 | 0.00 | 0.413 | 0.500 | -0.5 % |
| 3 | 1 | 16200 | 0.799 | 0.734 | 0.678 | 0.629 | 0.587 | 0.03 | 0.00 | 0.426 | 0.500 | -0.1 % |
| 3 | 100 | 4050 | 0.678 | 0.628 | 0.584 | 0.547 | 0.514 | 0.03 | 0.00 | 0.408 | 0.500 | -1.0 % |
| 3 | 100 | 16200 | 0.678 | 0.629 | 0.586 | 0.549 | 0.517 | 0.03 | 0.00 | 0.426 | 0.500 | -0.2 % |
| 4 | 1 | 4050 | 0.818 | 0.711 | 0.546 | 0.363 | 0.215 | 0.20 | 0.33 | 0.400 | 0.400 | -1.0 % |
| 4 | 1 | 16200 | 0.817 | 0.708 | 0.54 | 0.355 | 0.207 | 0.21 | 0.33 | 0.397 | 0.400 | -0.3 % |
| 4 | 100 | 4050 | 0.818 | 0.711 | 0.547 | 0.367 | 0.218 | 0.20 | 0.33 | 0.400 | 0.400 | -1.4 % |
| 4 | 100 | 16200 | 0.817 | 0.708 | 0.541 | 0.357 | 0.209 | 0.21 | 0.33 | 0.398 | 0.400 | -0.4 % |
| 6 | 1 | 4050 | 0.813 | 0.619 | 0.285 | 0.0927 | 0.0272 | 0.51 | 0.60 | 0.231 | 0.286 | -0.6 % |
| 6 | 1 | 16200 | 0.811 | 0.607 | 0.268 | 0.0845 | 0.0243 | 0.52 | 0.60 | 0.227 | 0.286 | +0.1 % |
| 6 | 100 | 4050 | 0.839 | 0.638 | 0.298 | 0.0986 | 0.0292 | 0.50 | 0.60 | 0.233 | 0.286 | -1.1 % |
| 6 | 100 | 16200 | 0.839 | 0.623 | 0.275 | 0.0869 | 0.0251 | 0.52 | 0.60 | 0.227 | 0.286 | +0.1 % |
| 9.82 | 1 | 4050 | 0.794 | 0.496 | 0.135 | 0.0297 | 0.00609 | 0.67 | 0.77 | 0.129 | 0.185 | +0.6 % |
| 9.82 | 1 | 16200 | 0.793 | 0.471 | 0.121 | 0.0253 | 0.00503 | 0.69 | 0.77 | 0.126 | 0.185 | +1.1 % |
| 9.82 | 100 | 4050 | 0.828 | 0.52 | 0.146 | 0.0329 | 0.00689 | 0.66 | 0.77 | 0.131 | 0.185 | -0.0 % |
| 9.82 | 100 | 16200 | 0.829 | 0.487 | 0.125 | 0.0265 | 0.00531 | 0.69 | 0.77 | 0.126 | 0.185 | +1.2 % |

At n = 3 and R = 100 the inverse of the flux grows by 0.11, 0.12, 0.12, 0.11 in the four decades from r = 0.1 to r = 1e-5.

At n = 4 and R = 1, on a mesh that goes closer to the tip, the flux is 0.109, 0.0542 and 0.0266 at r = 1e-6, 1e-7 and 1e-8. From 1e-8 to 1e-6 its exponent is 0.31 and the stress exponent 0.343.

The flux through the square of half width R/2 is 0.58 to 0.90. The elastic field alone has 0.91.
<!-- end of opening mode -->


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
- **Error of the energy balance in Table 3.** Flux at $r = 10^{-5}$ plus the dissipation outside it, compared with the supply.
- **Table 4, $n > 3$.** The flux falls more slowly than in anti-plane shear, and its exponent is still below $(n-3)/(n-1)$ at
  $r = 10^{-5}$. For $n = 4$ it comes close to it only at much smaller distances.
- **Table 4, $n = 3$.** Between $r = 0.1$ and $10^{-5}$ the flux falls by only about a quarter. As in Table 3, only the proof shows the limit.
- **Table 4, $n = 2$ and $2.5$.** The flux levels off, and energy is left for the tip in these cases.
- **Condition 3 in Table 4.** For $n = 4$ the stress exponent between $10^{-5}$ and $10^{-3}$ is almost at the limit. Closer to the tip it falls below it.
- **Error of the energy balance in Table 4.** Flux at $r = 10^{-5}$ plus the dissipation between there and the half width $R/2$, compared
  with the flux at $R/2$. Further out the balance is worse and depends on the mesh, because the given displacement does not
  fit the crept material that leaves through the edge behind the tip.

## Not known or not shown

- **Condition 3 is an assumption.** Whether every crack with equilibrium, compatibility and finite dissipation meets it is not
  known here.
- **T3 for the flux itself.** That $\Phi(r) \to 0$ without the extra condition of (c) is not proved.
- **T3 for $n < 3$.** There is no counterpart of T2 for loading in the plane. That $n \ge 3$ is needed there is seen in the
  computed cases of Table 4 only.
- **A singular field for T3.** The example in Lean is a bounded field, a tension parallel to the crack. It shows that the conditions do
  not contradict each other. That a field with infinite stress at the tip meets them is supported by Table 4 only.
- **Mixed mode, in-plane shear and plane stress** are covered by T3 but were not computed.
- **Cracks in three dimensions** and curved crack fronts are not covered.
- **Only steady growth.** A stationary crack and the start of growth are not covered.
- **Only power-law creep up to the tip.** No primary creep, no damage, no change of law at high stress, no large strains.
- **Novelty is not established.** The scaling and the special role of $n = 3$ have been known since [1]. Two searches found no
  proof of T1, but papers were read as abstracts and excerpts only. No search was made for T3.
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
From this folder: `python3 tip_numbers.py --write` (numpy and scipy) and `python3 opening_mode.py --write` (sympy as well).

[1] C. Y. Hui, H. Riedel, "The asymptotic stress and strain field near the tip of a growing crack under creep conditions",
International Journal of Fracture 17 (1981) 409-425.
