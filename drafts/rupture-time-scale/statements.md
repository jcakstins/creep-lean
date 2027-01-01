# Statements on the time scales of creep and of rupture

Every statement below is proved in the library [`RuptureTimeScale`](RuptureTimeScale.lean), whose files are in the folder
[`RuptureTimeScale`](RuptureTimeScale), without `sorry` and with the axioms `propext`, `Classical.choice` and `Quot.sound` only. The conditions are
those of Lean. Each numbered statement is applied to a case with numbers in [`Example.lean`](RuptureTimeScale/Example.lean). Statements that say that something exists (A4, A6, C4 and the condition of D1) are such cases themselves.

**Not proved and not tested here:** that a steel obeys the equations. That the change of the microstructure has one factor $D(T)$, that the
stress enters only through $\sigma/s(T)$, and that the initial state and the criterion of rupture do not depend on temperature are assumptions
about the steel.

## Changes against the plan

| Plan or note | What is true |
|---|---|
| $Q-Q_t=\theta\,(n-n_t)$ with $\theta=-\dd\ln s/\dd v$, $v=1/(RT)$ | The sign is wrong. $\theta=+\dd\ln s/\dd v=-RT^2\,\dd\ln s/\dd T$, which is positive if the strength decreases with temperature (B1, B2) |
| A: $\minrate\,\tr$ is a function of $\sigma/s(T)$ | Needs in addition: the same initial state and the same criterion of rupture at all temperatures, and a law of the state that is locally Lipschitz continuous, for example continuously differentiable. Without the last condition it is false (A4) |
| C: one relation with $m\neq1$ at two temperatures with different $D$ excludes one factor | Only if the relation contains two tests with the same $\sigma/s(T)$ at the two temperatures. Without such a pair it is false (C4) |
| D: the change of the state up to rupture has the factor $D_2$, so $1/\tr$ has it | Only if the criterion of rupture does not contain the creep strain. For rupture at a given creep strain it is false (D1) |
| D: one relation requires $Q_2/Q_1=n_t/n=m$ | True in the form $Q_2=mQ_1$, $n_t=mn$. The ratios need $Q_1\neq0$ and $n\neq0$ (D5) |

## Symbols

| Symbol | In Lean | Meaning | Unit |
|---|---|---|---|
| $\sigma$ | `σ` | applied stress, constant in a test | MPa |
| $T$ | `T` | absolute temperature, constant in a test | K |
| $R$ | `R` | gas constant | kJ/(mol K) |
| $v=1/(RT)$ | `v`, `w` | inverse temperature | mol/kJ |
| $s(T)$ | `s` | characteristic strength of the steel. As a function of $v$: $s(v)$ | MPa |
| $y=\sigma/s(T)$ | `y` | reduced stress | none |
| $t$, $\tr$ | `t`, `tr` | time under load, time to rupture | h |
| $x(t)\in V$ | `x` | state of the microstructure. $V$ is a real normed space, for example $\mathbb R^k$ | any |
| $\strain(t)$ | `e` | creep strain | none |
| $\rate$, $\minrate$ | `Dc * creep y x`, `r` | creep rate, minimum creep rate | 1/h |
| $r_1,r_2$; $t_1,t_2$ | `r₁`, `r₂`; `t₁`, `t₂` | $\minrate$ and $\tr$ in two tests, test 1 at $T_1$ and test 2 at $T_2$ | 1/h; h |
| $D(T)$ | `D` | one factor of the creep rate and of the change of the state | none |
| $D_1(T)$, $D_2(T)$ | `Dc`, `Ds` or `D₁`, `D₂` | factor of the creep rate, factor of the change of the state | none |
| $f(y,x)$ | `change` | rate of change of the state for the factor 1 | unit of $x$ per h |
| $g(y,x)$ | `creep` | creep rate for the factor 1 | 1/h |
| $B(y,x,\strain)$ | `broken` | criterion of rupture, met or not met | |
| $S\subset V$ | `region` | states that are possible before rupture | |
| $\Phi(y)$, $\Theta(y)$ | `Φ`, `Θ` | $\minrate/D_1$ and $1/(D_2\,\tr)$ | 1/h |
| $n$, $n_t$ | `n`, `nt` | $\partial\ln\minrate/\partial\ln\sigma$ and $\partial\ln(1/\tr)/\partial\ln\sigma$ at constant $T$ | none |
| $Q$, $Q_t$ | `Q`, `Qt` | $-\partial\ln\minrate/\partial v$ and $-\partial\ln(1/\tr)/\partial v$ at constant $\sigma$ | kJ/mol |
| $Q_D$, $Q_1$, $Q_2$ | `QD`, `Q₁`, `Q₂` | $-\dd\ln D/\dd v$, $-\dd\ln D_1/\dd v$, $-\dd\ln D_2/\dd v$ | kJ/mol |
| $\theta$ | `θ` | $\dd\ln s/\dd v=-RT^2\,\dd\ln s/\dd T$ | kJ/mol |
| $m$, $C$ | `m`, `C` | exponent and constant of the Monkman-Grant relation $(\minrate)^m\,\tr=C$ | none, h$^{1-m}$ |

In Lean $n,Q$ are `Apparent r σ v n Q`. Statements A hold for any measure of temperature in place of $T$, also for $v$.

**Derivatives in $v$ and in $T$** (`inTemperature`). For $R,T>0$: $-\dd F/\dd v=Q$ at $v=1/(RT)$ if and only if $\dd F/\dd T=Q/(RT^2)$.

## Definitions

**Test** (`Steel`, `Test`). The stress $\sigma$ and the temperature $T$ are constant, $y=\sigma/s(T)$, and

$$\dot x=D_2(T)\,f(y,x),\qquad \rate=D_1(T)\,g(y,x),\qquad x(0)=x_0,\quad \strain(0)=0 .$$

$\tr$ is the smallest time $t\ge0$ at which $B(y,x(t),\strain(t))$ is met. The equations hold for $0\le t<\tr$ (derivatives from the right), and $x(t)\in S$
there. $x$ and $\strain$ are continuous on $[0,\tr]$, so the rates may become infinite at rupture. $f,g,B,S,x_0$ do not depend on temperature. If the
rates depend on the creep strain, it is counted as one of the variables of $x$. This covers constant load, where the true stress depends on the strain.

**Minimum creep rate** (`MinRate`). $\minrate$ is the smallest value of $\rate$ for $0\le t<\tr$, and it is reached. Hence $\tr>0$.

**One factor**: $D_1=D_2=D$.

**Regular law** (`LocallyLipschitzOn`). $x\mapsto f(y,x)$ is locally Lipschitz continuous on $S$: each state of $S$ has a neighbourhood in $S$ on which
$\lVert f(y,x)-f(y,x')\rVert\le K\lVert x-x'\rVert$ with some $K$. Every continuously differentiable $f$ has this property if $S$ is open. Nothing is required
of $g$ and $B$.

---

## A. One factor of all rates

### A1. Scaling of time (`timeScale`)

Let $c>0$, and let $x,\strain,\tr$ be a test with the factors $D_1,D_2$ at the reduced stress $y$. Then $x(ct),\strain(ct),\tr/c$ is a test with the factors
$cD_1,cD_2$ at the same $y$.

Proof.
1. Chain rule for $0\le t<\tr/c$: $\dfrac{\dd}{\dd t}x(ct)=c\,\dot x(ct)=(cD_2)\,f\big(y,x(ct)\big)$.
2. In the same way $\dfrac{\dd}{\dd t}\strain(ct)=(cD_1)\,g\big(y,x(ct)\big)$.
3. At $t=0$: $x(c\cdot0)=x_0$, $\strain(c\cdot0)=0$.
4. $B$ is met at $t$ in the new test if and only if it is met at $ct$ in the old one. The smallest such time is $\tr/c$.

Example: the factors 1 and 4.

### A2. Two tests with the same reduced stress (`commonFactor`, `sameMinimum`)

Conditions: one steel; the same $y=\sigma_1/s(T_1)=\sigma_2/s(T_2)$; one factor, $D_1=D(T_1)>0$ in test 1 and $D_2=D(T_2)>0$ in test 2; $f(y,\cdot)$ locally
Lipschitz continuous on $S$. Then

$$D(T_1)\,t_1=D(T_2)\,t_2,\qquad x_1\!\Big(\frac{u}{D(T_1)}\Big)=x_2\!\Big(\frac{u}{D(T_2)}\Big),\quad
\strain_1\!\Big(\frac{u}{D(T_1)}\Big)=\strain_2\!\Big(\frac{u}{D(T_2)}\Big)\quad\text{for }0\le u\le D(T_1)\,t_1,$$

and, if both tests have a minimum creep rate, $r_1/D(T_1)=r_2/D(T_2)$.

Proof.
1. Time $u=Dt$, by A1 with $c=1/D$: $X_i(u)=x_i(u/D(T_i))$ and $E_i(u)=\strain_i(u/D(T_i))$ obey $X_i'=f(y,X_i)$, $E_i'=g(y,X_i)$, $X_i(0)=x_0$, $E_i(0)=0$,
   and rupture occurs at $u_i=D(T_i)\,t_i$.
2. States: let $u<U=\min(u_1,u_2)$. The states passed by both tests on $[0,u]$ form a compact subset of $S$, on which $f(y,\cdot)$ has one Lipschitz constant
   $K$. Gronwall: $\lVert X_1(u)-X_2(u)\rVert\le\lVert X_1(0)-X_2(0)\rVert\,e^{Ku}=0$. By continuity also $X_1(U)=X_2(U)$.
3. Strains: $(E_1-E_2)'=g(y,X_1)-g(y,X_2)=0$ and $E_1(0)=E_2(0)$, so $E_1=E_2$ on $[0,U]$.
4. Rupture: on $[0,U]$ the criterion is met in one test if and only if it is met in the other. At $U$ it is met in one of them, hence in both, and $u_1=u_2=U$.
5. Minimum: $r_1/D(T_1)=\min_{0\le u<U}g(y,X_1(u))=\min_{0\le u<U}g(y,X_2(u))=r_2/D(T_2)$.

Example: $y=1$, factors 1 and 4, times to rupture 1/2 and 1/8.

### A3. All tests (`oneFactor`)

Conditions: a set $P$ of tests $(\sigma,T)$ on one steel; one factor $D(T)>0$; $f(\sigma/s(T),\cdot)$ locally Lipschitz continuous on $S$; each test ruptures and has a
minimum creep rate. Then there are functions $\tau$ and $\rho$ of one variable with

$$D(T)\,\tr=\tau\!\Big(\frac{\sigma}{s(T)}\Big),\qquad \minrate=D(T)\,\rho\!\Big(\frac{\sigma}{s(T)}\Big),\qquad
\minrate\,\tr=\psi\!\Big(\frac{\sigma}{s(T)}\Big),\quad \psi=\rho\,\tau,\qquad\text{for all }(\sigma,T)\in P .$$

($s(T)>0$ is not used in the proof. It is needed for the meaning of $\sigma/s$.)

Proof.
1. By A2, two tests of $P$ with the same $y$ have the same $D\,\tr$ and the same $\minrate/D$.
2. So for each $y$ that occurs, $\tau(y):=D(T)\,\tr$ and $\rho(y):=\minrate/D(T)$, taken from any test of $P$ with this $y$, are well defined.
3. Product: $\minrate\,\tr=D\rho\cdot\tau/D=\rho\,\tau$.

Example: all $\sigma,T>0$, $D=10^{14}\exp(-300/(RT))$, $s=10\exp(20/(RT))$ MPa and the damaging steel below.

### A4. Uniqueness is needed (`uniquenessNeeded`)

There is a law that is not locally Lipschitz continuous, and two tests with the same stress, the same factor 1 and the same initial state that rupture at $t=1$ and at $t=2$.

Proof.
1. $\dot x=2\sqrt x$, $x(0)=0$, $\rate=1$, rupture at $x\ge1$.
2. $x_1=t^2$: $\dot x_1=2t=2\sqrt{x_1}$, and $x_1=1$ at $t=1$.
3. $x_2=\max(0,t-1)^2$: $\dot x_2=2\max(0,t-1)=2\sqrt{x_2}$, and $x_2=1$ at $t=2$.
4. If the law were locally Lipschitz continuous, A2 would give $1=2$.

### A5. From the tests to the rates (`fromTests`)

This connects A and D1 with B and D. Conditions: all pairs (stress, $v$) in a neighbourhood $P$ of $(\sigma,v)$, $\sigma>0$, are tests on one steel; either $D_1=D_2$ at every
$v$, or the criterion of rupture does not contain the creep strain; in $P$: $D_1,D_2,s>0$, $f(\sigma/s,\cdot)$ locally Lipschitz continuous on $S$, and each test has a minimum creep rate, which
is positive. Then there are functions $\Phi,\Theta$, positive near $\sigma/s(v)$, with

$$\minrate=D_1(v)\,\Phi\!\Big(\frac{\sigma}{s(v)}\Big),\qquad \frac1{\tr}=D_2(v)\,\Theta\!\Big(\frac{\sigma}{s(v)}\Big)\qquad\text{near }(\sigma,v).$$

Proof.
1. A2 for one factor, D1 for two: tests of $P$ with the same $y$ have the same $D_2\,\tr$ and the same $\minrate/D_1$.
2. Hence $\Phi(y):=\minrate/D_1$ and $\Theta(y):=1/(D_2\,\tr)$ are functions, as in A3.
3. If $y$ is near $\sigma/s(v)$, the test $(y\,s(v),v)$ lies in $P$. So $\Phi(y)>0$ and $\Theta(y)>0$.

### A6. Steady creep (`steady`)

For all functions $\Phi,\Theta$ there is a steel with a regular law and a criterion without the creep strain that has, for every factor $D>0$ and every $y$ with $\Theta(y)>0$, a test with
$\minrate=D\,\Phi(y)$ and $\tr=1/(D\,\Theta(y))$.

Proof.
1. $\dot x=D\,\Theta(y)$, $x(0)=0$, $\rate=D\,\Phi(y)$, rupture at $x\ge1$.
2. $x=D\,\Theta(y)\,t$ reaches 1 at $t=1/(D\,\Theta(y))$, and $\rate$ is constant.

---

## B. Apparent activation energies with one factor

**Common conditions of B and D** (`Scaled`). $\sigma>0$. For all stresses and temperatures near the point considered,
$\minrate=D_1\,\Phi(\sigma/s)$ and $1/\tr=D_2\,\Theta(\sigma/s)$, with $D_1,D_2,s>0$ near $v$ and $\Phi,\Theta>0$ near $\sigma/s(v)$. In B, $D_1=D_2=D$. Under A these equations
follow from A5. They are also meaningful without A, as an assumption about measured rates.

### B1. Apparent values of one rate (`apparent`, `Apparent.unique`)

Conditions: $r=D(v)\,\Phi(\sigma/s(v))$ as above for a rate $r$ ($\minrate$ or $1/\tr$); $\ln D$ and $\ln s$ differentiable at $v$; $\Phi$ differentiable at $y=\sigma/s(v)$. Then the
derivatives $n$ and $Q$ of $r$ exist, and

$$n=\frac{y\,\Phi'(y)}{\Phi(y)},\qquad Q=Q_D+\theta\,n,\qquad \theta=\frac{\dd\ln s}{\dd v}=-RT^2\,\frac{\dd\ln s}{\dd T}.$$

Proof.
1. Near the point $\ln r=\ln D(v)+\ln\Phi\big(\sigma/s(v)\big)$.
2. At constant $v$: $\dfrac{\pd y}{\pd\ln\sigma}=y$, so $n=\dfrac{\pd\ln r}{\pd\ln\sigma}=\dfrac{\Phi'(y)}{\Phi(y)}\,y$.
3. At constant $\sigma$: $s'(v)=s\,\theta$, so $\dfrac{\pd y}{\pd v}=-\dfrac{\sigma s'}{s^2}=-y\,\theta$.
4. $-Q=\dfrac{\pd\ln r}{\pd v}=-Q_D+\dfrac{\Phi'(y)}{\Phi(y)}\,(-y\,\theta)=-Q_D-\theta\,n$.

Example: $Q_D=300$, $\theta=20$ kJ/mol, $\Phi\propto y^5$: $n=5$, $Q=400$ kJ/mol.

### B2. Equal stress (`difference`)

Conditions: one factor $D$ and one strength $s$ for $\minrate$ and $1/\tr$; $\ln D$, $\ln s$ differentiable at $v$; $\Phi,\Theta$ differentiable at $\sigma/s(v)$. At the same stress and temperature

$$Q-Q_t=\theta\,(n-n_t).$$

If $\theta\neq0$, then $Q=Q_t$ if and only if $n=n_t$.

Proof.
1. B1 for $\minrate$: $Q=Q_D+\theta\,n$.
2. B1 for $1/\tr$: $Q_t=Q_D+\theta\,n_t$.
3. Difference: $Q-Q_t=\theta\,(n-n_t)$.
4. For $\theta\neq0$: $\theta\,(n-n_t)=0\iff n=n_t$.

Example: $Q=400$, $Q_t=380$ kJ/mol, $20=20\,(5-4)$.

### B3. Two stresses at one temperature (`sameRatio`)

Conditions of B2 at the stresses $\sigma_1$ and $\sigma_2$ and one temperature, and $n\neq n_t$ at both. Then

$$\frac{Q-Q_t}{n-n_t}\bigg|_{\sigma_1}=\frac{Q-Q_t}{n-n_t}\bigg|_{\sigma_2}=\theta .$$

Proof: B2 at each stress, divided by $n-n_t$. $\theta$ depends on temperature only.

Example: 100 and 200 MPa, $20/1=20/1$.

### B4. Equal ratio of stress and strength (`constantRatio`, `constantModulusRatio`)

Conditions: $r=D(v)\,\Phi(\sigma/s(v))$ near the point; $\ln D$ differentiable at $v$; $s$ continuous at $v$. $\Phi$ need not be differentiable. Along the tests with the stress $\sigma(w)=y\,s(w)$, $y=\sigma/s(v)$
constant,

$$-\frac{\dd}{\dd w}\ln r\big(y\,s(w),w\big)\Big|_{w=v}=Q_D .$$

With one factor this holds for $\minrate$ and for $1/\tr$, so both have the activation energy $Q_D$. If $s=c\,E$ near $v$ with a constant $c$ and a modulus $E$ that is continuous at $v$, the same holds along constant $\sigma/E$.

Proof.
1. $\ln r\big(y\,s(w),w\big)=\ln D(w)+\ln\Phi\!\Big(\dfrac{y\,s(w)}{s(w)}\Big)=\ln D(w)+\ln\Phi(y)$.
2. The second term does not depend on $w$. The derivative is that of $\ln D$, which is $-Q_D$.
3. Modulus: $\dfrac{\sigma}{E(v)}\,E(w)=\dfrac{\sigma}{c\,E(v)}\,c\,E(w)=\dfrac{\sigma}{s(v)}\,s(w)$. The stresses are the same.

Example: 300 kJ/mol for both rates, while at constant stress they have 400 and 380 kJ/mol.

---

## C. One Monkman-Grant relation and one factor

### C1. Shift between two temperatures (`shift`)

Conditions: two tests with $r_1/D(T_1)=r_2/D(T_2)$ and $D(T_1)\,t_1=D(T_2)\,t_2$, which A2 gives for one factor and equal $\sigma/s(T)$;
$D(T_1),D(T_2),r_1,t_1>0$; $m$ any real number. Then

$$\frac{r_1^m\,t_1}{r_2^m\,t_2}=\Big(\frac{D(T_1)}{D(T_2)}\Big)^{m-1}.$$

Proof.
1. $q:=D(T_1)/D(T_2)$. Then $r_1=q\,r_2$ and $t_2=q\,t_1$.
2. $\dfrac{r_1^m\,t_1}{r_2^m\,t_2}=\dfrac{q^m\,r_2^m\,t_1}{r_2^m\,q\,t_1}=q^{m-1}$.

Example: $q=16$, $m=3/4$: the values of $(\minrate)^m\,\tr$ have the ratio $1/2$.

### C2. Equal factors (`equalFactors`)

Conditions of C1, $m\neq1$, and $r_1^m\,t_1=r_2^m\,t_2=C$. Then $D(T_1)=D(T_2)$.

Proof.
1. By C1, $q^{m-1}=C/C=1$.
2. $(m-1)\ln q=0$, and $m-1\neq0$, so $\ln q=0$ and $q=1$.

### C3. One factor is excluded (`excluded`, `activated`)

Conditions: one steel and one factor for the creep rate and the change of the state; two tests $(\sigma_1,T_1)$, $(\sigma_2,T_2)$ with

$$\frac{\sigma_1}{s(T_1)}=\frac{\sigma_2}{s(T_2)}=y\qquad\text{(the same value has to be reached at both temperatures)};$$

$f(y,\cdot)$ locally Lipschitz continuous on $S$; $D(T_1),D(T_2)>0$ and $D(T_1)\neq D(T_2)$; both tests have a minimum creep rate, and that of test 1 is positive; $m\neq1$. Then no constant $C$ exists for which
$(\minrate)^m\,\tr=C$ holds in both tests.

Read the other way: if one relation with $m\neq1$ contains two tests with the same $\sigma/s(T)$ at two temperatures, the creep rate and the change of the state do not have one common factor with different values at these temperatures.
A factor $D_0\exp(-Q_D/(RT))$ with $D_0\neq0$, $Q_D\neq0$ has different values at all $T_1\neq T_2$ (`activated`).

Proof.
1. A2: $r_1/D(T_1)=r_2/D(T_2)$ and $D(T_1)\,t_1=D(T_2)\,t_2$.
2. If $C$ existed, C2 would give $D(T_1)=D(T_2)$, which contradicts the condition.
3. `activated`: $e^{-Q_D/(RT_1)}=e^{-Q_D/(RT_2)}$ gives $Q_DR\,(T_1-T_2)=0$, so $T_1=T_2$.

Example: the damaging steel, $y=1$, factors 16 and 1, $m=4/5$.

### C4. Equal $\sigma/s(T)$ is needed (`overlapNeeded`, `overlapFunctions`)

There is a steel with one factor and a regular law that has, for each $y=\sigma/s$ from 1 to 2 with $D=4$ and for each $y$ from 3 to 4 with $D=1$, a test with $(\minrate)^{1/2}\,\tr=1$. By A2, every test with the same $y$ and $D$ has the same
$\minrate$ and $\tr$. So $m=1/2\neq1$ with two different values of $D$ does not contradict one factor if no value of $\sigma/s$ is reached at both temperatures. The steel is that of A6 with two functions $\Phi$ and $\Theta$ that are positive, continuous and strictly increasing for
$y>0$ (`overlapFunctions`).

Proof.
1. $\Phi(y)=y^4$, $\Theta(y)=y^2/\kappa(y)$, $\kappa(y)=\max(1,\min(2,4-y))$. A6 gives the steel with $\minrate=D\Phi$, $\tr=1/(D\Theta)$.
2. $(\minrate)^{1/2}\,\tr=\dfrac{(D\,y^4)^{1/2}\,\kappa(y)}{D\,y^2}=\dfrac{\kappa(y)}{\sqrt D}$.
3. $1\le y\le2$: $\kappa=2$, $D=4$, value $2/2=1$. $3\le y\le4$: $\kappa=1$, $D=1$, value $1$.

---

## D. Two factors

### D1. Two factors in the law of a steel (`twoFactors`, `sameMinimum`, `strainMatters`)

Conditions: as A2, but the creep rate has the factors $D_1(T_1),D_1(T_2)$ and the change of the state the factors $D_2(T_1),D_2(T_2)>0$; **the criterion of rupture does not contain the creep strain** (`Strainless`). The same $y$ in both tests. Then

$$D_2(T_1)\,t_1=D_2(T_2)\,t_2,\qquad x_1\!\Big(\frac{u}{D_2(T_1)}\Big)=x_2\!\Big(\frac{u}{D_2(T_2)}\Big)\quad\text{for }0\le u\le D_2(T_1)\,t_1,$$

and, if $D_1(T_1),D_1(T_2)>0$ and both tests have a minimum creep rate, $r_1/D_1(T_1)=r_2/D_1(T_2)$. With A5 follows $\minrate=D_1\Phi(\sigma/s)$ and $1/\tr=D_2\Theta(\sigma/s)$.

Proof.
1. Time $u=D_2t$, by A1 with $c=1/D_2$: $X_i'=f(y,X_i)$, $X_i(0)=x_0$.
2. $X_1=X_2$ up to the first rupture, by step 2 of A2. The creep rate does not enter.
3. The criterion contains only $y$ and $x$. So it is met at the same $u$, and $D_2(T_1)\,t_1=D_2(T_2)\,t_2$.
4. $r_i/D_1(T_i)=\min_ug\big(y,X_i(u)\big)$ is the same in both tests.

Example: creep factors 1 and 3, damage factors 1 and 2, times to rupture 1/2 and 1/4.

The condition on the criterion is needed (`strainMatters`): with $\rate=1$, rupture at $\strain\ge1$ and $D_2=1$ or $2$, $\tr=1$ in both tests and $D_2\,\tr$ differs.

In general (`givenStrain`): let rupture occur at the creep strain $\varepsilon_f>0$, and let the creep rate at the reduced stress $y$ be $D_1\,g$ with $D_1,g>0$ in every state before rupture. Then $\tr=\varepsilon_f/(D_1\,g)$ in every test, for every $D_2$ and every law of the change of the state.

### D2. Activation energies with two factors (`twoEnergies`, `constantRatio`)

Equal $\sigma/s$: under the common conditions of B, with $\ln D_1$, $\ln D_2$ differentiable and $s$ continuous at $v$, the activation energy along constant $\sigma/s(T)$ is $Q_1$ for $\minrate$ and $Q_2$ for $1/\tr$. This is B4, applied to each rate.

Equal stress: if in addition $\ln s$ is differentiable at $v$ and $\Phi,\Theta$ are differentiable at $\sigma/s(v)$,

$$Q=Q_1+\theta\,n,\qquad Q_t=Q_2+\theta\,n_t,\qquad Q-Q_t=Q_1-Q_2+\theta\,(n-n_t).$$

Proof: B1 with $D=D_1$ for $\minrate$ and with $D=D_2$ for $1/\tr$, then the difference.

Example: $Q_1=300$, $Q_2=240$, $\theta=20$ kJ/mol, $n=5$, $n_t=4$: $Q=400$, $Q_t=320$ kJ/mol.

### D3. Slope along temperature at constant $\sigma/s$ (`slopeTemperature`)

Conditions: the common conditions with the factors $D_1,D_2$; $\ln D_1,\ln D_2$ differentiable at $v$; $s$ continuous at $v$; $Q_1\neq0$. The line through the tests at $v$ and at $w$ with the same $y=\sigma/s(v)$ has in the diagram of $\ln\tr$ against $\ln\minrate$ a slope
with the limit

$$\frac{\dd\ln\tr}{\dd\ln\minrate}\bigg|_{\sigma/s}:=\lim_{w\to v}\frac{\ln\tr(y\,s(w),w)-\ln\tr(\sigma,v)}{\ln\minrate(y\,s(w),w)-\ln\minrate(\sigma,v)}=-\frac{Q_2}{Q_1}.$$

Proof.
1. B4: along constant $y$, $\dfrac{\dd\ln\minrate}{\dd w}=-Q_1$ and $\dfrac{\dd\ln(1/\tr)}{\dd w}=-Q_2$.
2. $\ln\tr=-\ln(1/\tr)$, so $\dfrac{\dd\ln\tr}{\dd w}=Q_2$.
3. Divide numerator and denominator by $w-v$. The limit is $Q_2/(-Q_1)$, since $-Q_1\neq0$.

Example: $-240/300$.

### D4. Slope along stress, and along temperature at constant stress (`slopeStress`, `slopeConstantStress`)

Conditions of the first slope: $\sigma>0$; $n$ and $n_t$ exist at $(\sigma,v)$. The activation energies need not exist. Conditions of the second: $n,Q$ and $n_t,Q_t$ exist. No factor and no strength are assumed. With the same meaning of the slope,

$$\frac{\dd\ln\tr}{\dd\ln\minrate}\bigg|_{T}=-\frac{n_t}{n}\quad(n\neq0),\qquad \frac{\dd\ln\tr}{\dd\ln\minrate}\bigg|_{\sigma}=-\frac{Q_t}{Q}\quad(Q\neq0).$$

The second slope belongs to tests at one stress. It is not that of D3. With D2 it is $-(Q_2+\theta n_t)/(Q_1+\theta n)$.

Proof.
1. Along $\ln\sigma$: $\dd\ln\minrate/\dd\ln\sigma=n$ and $\dd\ln\tr/\dd\ln\sigma=-n_t$.
2. Along $v$ at constant $\sigma$: $\dd\ln\minrate/\dd v=-Q$ and $\dd\ln\tr/\dd v=Q_t$.
3. The ratios of the differences tend to $-n_t/n$ and $Q_t/(-Q)$, as in step 3 of D3.

Example: $-4/5$ along stress, $-320/400$ along temperature at 100 MPa.

### D5. One relation with one exponent in both directions (`oneExponent`)

Conditions: those of D3 without $Q_1\neq0$; $n$ and $n_t$ exist at constant temperature ($Q$ and $Q_t$ at constant stress are not needed); with one $m$ and one $C$, $(\minrate)^m\,\tr=C$ holds near $(\sigma,v)$ for the tests at constant $\sigma/s(T)$ **and** for the tests at constant temperature. Then

$$Q_2=m\,Q_1,\qquad n_t=m\,n,\qquad\text{and, if }Q_1\neq0\text{ and }n\neq0,\qquad \frac{Q_2}{Q_1}=\frac{n_t}{n}=m .$$

The condition is necessary. That it is sufficient is not claimed.

Proof.
1. On each of the two curves $\minrate,\tr>0$ near the point, so $m\ln\minrate-\ln(1/\tr)=\ln C$ is constant.
2. Derivative along constant $\sigma/s$, with B4: $m\,(-Q_1)-(-Q_2)=0$.
3. Derivative along $\ln\sigma$ at constant $v$: $m\,n-n_t=0$.
4. Divide by $Q_1$ and by $n$.

Example: $Q_1=300$, $Q_2=240$ kJ/mol, $n=5$, $n_t=4$, $m=4/5$, $C=0.1^{4/5}/2$.

### D6. One relation and one factor (`oneFactorExponent`)

Conditions of D5 with $D_1=D_2=D$ and $Q_D\neq0$. Then $m=1$ and $n_t=n$.

Proof: D5 gives $Q_D=m\,Q_D$, so $m=1$, and then $n_t=m\,n=n$.

This is C for neighbouring temperatures. The relation holds by condition for tests with the same $\sigma/s(T)$.

Example: $Q_D=300$ kJ/mol, $n=n_t=5$, $m=1$.

---

## The steel of the examples

Damage $x$ from 0 to 1 after the equations of Kachanov and Rabotnov (`damaging`, `damaging_test`, `damaging_rate`), for $y,D_1,D_2>0$:

$$\dot x=\frac{D_2\,y^4}{1-x},\quad \rate=\frac{0.1\,D_1\,y^5}{1-x},\quad\text{rupture at }x\ge1:\qquad
x=1-\sqrt{1-2D_2y^4t},\quad \tr=\frac1{2D_2y^4},\quad \minrate=0.1\,D_1\,y^5,\quad \strain=0.1\,y\,\frac{D_1}{D_2}\,x .$$

It is proved in Lean that these formulae are a test with a regular law. The factors of the examples with activation energies are $e^{-300v}$ and $e^{-240v}$, and the strength is $e^{20v}$, with $v$ in mol/kJ.

## Trials with numbers

The statements were also tried with a law of two state variables (hardening with recovery, and damage) that was integrated numerically, with 20 sets of random constants. A2, B2, B4, C1, D1, D2 and D3 agreed within 0.005 kJ/mol for activation energies and $10^{-9}$ for
ratios. With $\theta=-\dd\ln s/\dd v$, the sign of the plan, $Q-Q_t$ differed by up to 280 kJ/mol. For rupture at a given creep strain the activation energy of $1/\tr$ at constant $\sigma/s$ differed from $Q_2$ by up to 140 kJ/mol. The program is not part of the repository.
