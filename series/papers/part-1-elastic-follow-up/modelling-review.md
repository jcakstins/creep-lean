# Topic 1: modelling review

*Written before these files were moved here. Its paths are those of that time: `lean/CreepLean/Topic1/` is now `lean/Part1/`, and `docs/topic1-statements.md` is now `statements.md`.*

Topic 1 is elastic follow-up and creep damage per dwell. This file is the record of the modelling review that came before the paper. It was written by Claude, the AI model that produced this work, for the author, who asked for the modelling choices to be reviewed ("you" below is the author, "I" is the AI model). Each of nine modelling questions was checked against public sources, the definitions and statements were audited independently, and the project was revised. The file records what was decided, on what evidence, and what is left.

**Status now (27 December 2026):** all 104 numbered statements are machine-checked by Lean, and all 288 numerical checks pass.

**Status when the review was written:** 54 of 57 statements proved (10 of 28 before the review), with F3, F4 and F5 open.

Sections 1 and 2 are the review as written. Sections 3 to 7 were brought up to date after the remaining statements were proved; "Since the review" at the end of this introduction lists what changed. The paper in `papers/topic1-elastic-follow-up/` is the current account and takes precedence wherever the two differ.

## Outcome in brief

- **The model matches what public sources say R5 Volume 2/3 does, on every point I could check.** That covers the relaxation equation, the relaxation equation with primary load, the damage integral, the ductility law and the treatment of primary creep.
- **Two definitions were added to bring the model closer to practice:**
  - the ductility in the form quoted from R5 (a stress-dependent lower branch, no upper shelf);
  - strain-hardening dwells in which primary creep restarts at the start of the dwell.
- **One combination that practice uses is not yet covered by a theorem:** primary load together with a strain-hardening creep law. Each is covered separately. In 432 numerical cases the combination behaved the same way, and Section 5 gives a proof route.
- **One thing I had hoped to prove is false in general.** With strain hardening, more follow-up does not always mean more damage. A counterexample is recorded in Section 3 (Part G). For power-law hardening, which is what the RCC-MR primary creep law is, the result is true and now proved.
- **The Part F result is correct, and its size depends on the ductility curve.** Part F says the fastest creep law in the scatter band is not always the worst case for damage. With the ductility curve read from a published plot and Z = 3, the difference is at most 1 % when primary creep restarts each dwell. It reaches 13 % only for near-pure relaxation (Z = 1) from a start stress of 400 MPa. The earlier guide overstated it. With the published stress-modified fit for one cast, found after the review, the effect is large (see "Since the review").
- **Three things can only be confirmed by someone who can read R5 itself.** They are listed in Section 5.

### Since the review

- **F3, F4 and F5 are proved**, and five statements were added and proved: E11 (damage grows at most in proportion to Z), F9 (the master curve of dwell damage), F10 (the damage at the worst-case creep rate bounds the damage at every creep rate) and F11, F12 (the same bound with shelves). The first attempt at E11 was false as stated and was corrected before it was proved; the paper's Theorem 11 is the corrected form.
- **Published ductility constants for one cast were found and read**: the fits for Type 316H cast BQ in Spindler's 2006 Liège conference paper, one against strain rate alone (n₁ = 0.33, shelves of 6.0 % and 50 %) and one stress-modified (n₁ = 0.84, m₁ = 4.3, no shelves). The constants that assessments use (R66) are still not public. With the stress-modified exponents the worst-case relaxation ratio of F5 is 0.94, and in the runs with the full creep law the most damaging creep rate of the scatter band gave up to 5.6 times the damage of the fastest (1.5 times when that fit is given shelves).
- **A parametric study over the ductility constants** (22 variants) and **a comparison with 18 published relaxation tests** were added to the numerical study. With nothing fitted, 17 of the 18 are reproduced within 16 MPa; one low-stress test is missed by 22 MPa.
- **Part H was added and proved** (H1 to H4, 19 December 2026): the dwell when part of the mean stress is held in place while the equivalent stress relaxes and the multiaxial ductility falls exponentially with the ratio of the two. The master curve gains one parameter, the constraint ratio; from a constraint ratio of 1 + m₁ − n₁ the damage rises with the creep coefficient throughout, and with any constraint it is unbounded in the creep coefficient. So the single worst creep rate of F4 and F5 and the bound of F10 need the stress components to relax in proportion. The manipulations were first done exactly in a computer-algebra system (`numerics/symbolic/constrained_dwell.py`). The level of constraint from which the turning point is gone was found numerically and is below the proved value.
- **The steps that were derived by hand are now in Lean** (22 December 2026). That covers the bound for constant shelves, the worst end of a band of creep laws, the multiaxial factor, the logarithmic records and the counterexample of Part G. Two results are new. There is one critical constraint, between no constraint and the value of H2, from which the damage rises with every increase of the creep coefficient (H6). And the combination of Section 5, a primary load with strain hardening, is settled: stress and creep strain still rise with Z, for separable laws (G8) and for the public law with primary and secondary creep (G12), but the damage need not when the ductility depends on strain rate (G10). With the public creep law the largest fall found is below 1 %.
- **The numerical code moved** into a Python package (`numerics/`), the statement checker is `numerics/checks/topic1_statements.py` (167 checks), and the study behind the paper's numbers is `papers/topic1-elastic-follow-up/study.py`. The file names in Sections 1 and 2 are the ones of the time.

## 1. How the review was done

**Sources.** R5 is proprietary, so everything rests on public documents. Section 7 lists them. For every source marked "read" there, I read the key passages, equations and figures myself. Two earlier literature searches were done by helper agents; where a point rests only on their reports, the text below says "search report".

**Audit.** A separate agent audited every Lean definition and statement, with instructions to look for errors, and ran its own numerical sweeps. It found no false statement and no definition error. It raised eleven points of precision, which I checked against the Lean source:

- continuity hypotheses that were not needed were removed (B2, B3, B4, C2, E7);
- the strain-hardening hypotheses were narrowed to the strains and stresses that occur, so that power-law hardening qualifies under Lean's conventions for real powers;
- four docstrings that claimed slightly more than their statements were corrected, and three conventions were written down (step changes in Z(t), zero ductility, shelves given in the wrong order);
- two statements were added to close gaps it pointed out (A6, D2b);
- the numerical checker was made stricter;
- two hypotheses that are slightly stronger than necessary were left as they are (in D3 and E5, and in F4 and F5, which were open at the time).

**Numerics.** `scripts/check_topic1.py` now runs 116 checks (56 before). `scripts/realistic_study.py` is new and puts published 316H numbers through the model (Section 4). (Both have since moved: see "Since the review".)

## 2. Decisions on the nine questions

### Q1. Damage integrand

**Decision.** Keep d_c = ∫ ε̇_c / ε_f(ε̇_c, σ) dt, with ε̇_c the actual creep strain rate at the point. Z does not appear in the integrand.

**Evidence (read).** Bradford's notes on relaxation give exactly this as "the correct expression" for R5 Volume 2/3 creep damage (his equation 13), with the dwell creep strain equal to Z·Δσ/Ē (his equations 1 and 2). The Petkov–Messner–Spindler paper writes Z·ε̇_c in the numerator and then says that for finite-element results "the Z term is dropped". The two agree if that paper's ε̇_c is the rate inferred from the stress drop, −σ̇/Ē; then Z·ε̇_c is the actual creep rate. The paper does not say so explicitly.

**Confidence.** High for the numerator. One ambiguity remains in that paper: whether its ductility is evaluated at the rate with or without Z. I do not think it changes the direction of the Z results: if the ductility does not fall with strain rate, evaluating it at the lower rate ε̇_c/Z lowers it more for larger Z, so damage would rise with Z faster still. That is an argument, not a Lean statement.

**What changed.** Nothing in the definition. `Defs.lean` now states the convention.

### Q2. Form of the SMDE ductility

**Decision.** Formalise two forms.

- **R5 form** (`smdeR5`): ε_f = max{ C·ε̇^n₁·σ^(−m₁), min[ ε_L, C₂·σ^(−m₂) ] }. No upper shelf.
- **Constant shelves** (`smdeShelved`): the transition term clamped to [ε_L, ε_U]. This matches a rate-only ductility curve like the published R66 one.

**Evidence (read).** Bradford's notes quote the R5 form from R5 Volume 2/3 Issue 3 Revision 002, Appendix A1 (his equation 7). The notes say m₁ and m₂ are positive, and that "the upper shelf form is not recommended in applications to plant". The stress in it is the maximum principal stress, and a multiaxial factor multiplies the whole expression.

**Confidence.** High for the form. The 316H constants are not public (Q4).

**What changed.**

- `smdeR5` was added, with E5d, E8 and E10 for it.
- The constant-shelf results stay as E5 and E9.
- `Defs.lean` records one limit: the maximum principal stress and the multiaxial factor are constant multiples only when the stress state relaxes proportionally. They are then absorbed in C, ε_L and C₂.

### Q3. Relaxation with primary load, and Zs

**Decision.** Keep dσ/dt = −(Ē/Zs)·(f(σ) − f(σ_ss)) (`IsFloorDwell`), with σ_ss the rupture reference stress of the primary loads.

**Evidence (read).**

- Bradford's notes derive this equation (his equation 9) to stop the stress relaxing below the primary stress. A published AGR boiler assessment, which states that it follows R5 Volume 2/3, integrates the same equation (Bradford and Holt, equation 17). For a strain-hardening law both creep rates are taken at the same creep strain.
- The notes add that R5, at the issue they describe, defined Z without the subtraction and did not explain the difference.
- R5/R6 Newsletter 56 says Revision 003 introduced "a new method for calculating the elastic follow-up factor that prevents the dwell stress from dropping below the steady state stress", with a parameter Zs "separating the creep strain contributions due to relaxation of secondary stresses and forward creep deformation caused by primary loading". Statement D4 proves exactly that split for our equation, for a creep law without strain hardening: creep strain = f(σ_ss)·t + Zs·(σ₀ − σ)/E.

**Confidence.** Medium. The equation is established practice and fits the public description of Zs. Whether Revision 003 defines Zs by exactly this equation cannot be confirmed without its text.

**What changed.**

- Part D grew from three statements to nine, all proved.
- Every "larger Z is conservative" result now also holds with primary load (D5–D7, E9, E10).
- One case is outside the model. When the start-of-dwell stress is below the primary stress, R5 holds the stress at σ_ss for the whole dwell (read, both Bradford sources). The theorems assume σ_ss ≤ σ₀.

### Q4. Typical values

All values below are from sources I read, except where marked.

| Quantity | Public values |
|---|---|
| Creep law, 550 °C | RCC-MR form with strain hardening. Primary creep strain ∝ t^0.42·σ^4.18; secondary creep rate ∝ σ^8.2 |
| Ductility, 316H, 525–575 °C | Mean curve: lower shelf about 2.3 % below about 3×10⁻⁹ /s, slope about 0.28 on log axes, upper shelf about 40 %. Lower-bound lower shelf about 0.9 % (about 1 % "usually taken" for reheat cracking) |
| SMDE constants for 316H | The constants used in assessments are not public. Third-party fits for 316H at 650–725 °C and for Alloy 617 have n₁ between 0.3 and 0.7 (search report). Found after the review: published fits for one cast (see "Since the review") |
| Z | Three options: Z = ∞; Z = 3 if isothermal and primary stresses are small; or finite elements. "At least 2 for welding residual stresses"; 4 to 8 at local stress concentrations |
| Dwells | AGR boiler bifurcations: average dwell 542–822 h, 252–385 cycles in 30 years, mean creep temperature 507–528 °C |
| How far the stress relaxes | Plant values not found. In my model with primary creep restarted: end stress ÷ start stress between 0.29 and 0.87 |

**What changed.** `scripts/realistic_study.py` uses these numbers. The exponent condition that the Z results need is n(1 − n₁) + m₁ ≥ 0. It holds for every n₁ ≤ 1 and m₁ ≥ 0, so it does not depend on the unpublished constants.

### Q5. Is ductility on the lower shelf during long dwells?

**Decision.** Mostly yes, and the theorems now cover that case separately.

**Evidence.** In the realistic study with primary creep restarted, between 5 % and 53 % of the dwell damage accumulates while the ductility depends on strain rate. The share is highest for short dwells from high stress. The rest accumulates on the lower shelf. With 1 % creep strain carried in, all of it is on the lower shelf for start stresses up to 300 MPa.

**What changed.** F6–F8 and G4 are new. They show that where the ductility does not depend on strain rate, faster creep never gives less damage, and larger Z never gives less damage, for any creep law of the usual shape.

### Q6. Which creep law for the relaxation, and is faster creep the conservative choice?

**Decision.** No public rule found. Treat the creep-rate bound as a sensitivity question, which is what Part F does.

**Evidence.** Bradford's notes (read): stresses are estimated on "a best estimate approach", conservatism comes from "bounding properties for the 'strength' type materials data (e.g., endurance, ductility, rupture strength, etc.)", and sensitivity should be explored. A published probabilistic study says creep deformation "should be increased" to increase damage (search report).

**Confidence.** Medium that practice is mean creep data with lower-bound ductility. I could not find R5's own wording.

**What changed.** The Part F text is corrected (Sections 3 and 4).

### Q7. Strain hardening, and whether primary creep restarts

**Decision.** Allow both, as practice does.

**Evidence (read).** Bradford and Holt describe both assumptions. "Primary reset" restarts primary creep at each dwell; they found it conservative and a far better match to test relaxation. "Continuous hardening" carries the creep strain over. In their assessment, reset applies when reverse plasticity occurs between dwells.

**What changed.**

- `IsSHDwell` now covers both: ε₀ = 0 is reset, ε₀ > 0 is carried-in strain. The reset case has an infinite initial creep rate, which needed a new form of the comparison lemma (O2).
- Part G grew from two unproved statements to eight proved ones.

### Q8. Bounding cycle or sum over cycles?

**Decision.** Keep E7 as a tool, with its limit stated.

**Evidence (read).** R5 evaluates the hysteresis cycle and creep damage for each cycle and sums: "repeat the above procedure for all cycles, past and future, to evaluate the cumulative damage" (Bradford and Holt). Fatigue damage over cycle types is by Miner's law.

**What changed.** E7 is proved. It bounds the summed damage of N different dwells by N times one envelope dwell. All dwells must share one creep law and one ductility law, so one envelope covers cycles at one temperature only. The docstring now says so.

### Q9. Keep the sharp "if and only if" forms?

**Decision.** Yes. E4 and E6 are proved in their sharp form.

## 3. What is machine-checked now

Every statement below is proved in Lean. The exact Lean text of each is in `docs/topic1-statements.md`, which is generated from the source. Lean guarantees that each statement follows from the definitions in `lean/CreepLean/Topic1/Defs.lean`. Whether those definitions describe R5 is what Section 2 is about.

Notation: Z is the follow-up factor, σ₀ the start-of-dwell stress, T the dwell length, f the creep law, ε_f the ductility. "Damage rate" means ε̇/ε_f. In Parts A to F the creep rate depends on stress only. Part G adds strain hardening.

### Comparison principle (pure mathematics)

| ID | Statement |
|---|---|
| O1 | Two functions of time start in order, u ≤ v. If u never rises faster than v at an instant when it is above v, then u ≤ v throughout. No Lipschitz condition is needed, which is why it fits any monotone creep law |
| O2 | The same when the derivatives exist only after the start. Needed when primary creep restarts and the initial rate is infinite |

### Part A: basic facts

| ID | Statement |
|---|---|
| A1 | With a monotone creep law, a dwell has only one stress history |
| A2, A2b | The stress stays between its equilibrium value and σ₀ and never increases |
| A3 | Creep strain by time t equals Z·(σ₀ − σ(t))/E |
| A4 | The Norton closed form σ(t) = [σ₀^(1−n) + (n−1)(EA/Z)t]^(1/(1−n)) solves the dwell equation |
| A5, A6 | Norton creep is monotone, continuous, zero at zero stress, and strictly increasing |

### Part B: a larger Z is conservative

| ID | Statement |
|---|---|
| B0 | Master lemma. A dwell with lower Z(t), lower start stress and faster creep law has the lower stress at every instant |
| B1 | Larger Z gives a stress at least as high at every instant |
| B2 | Larger Z gives a larger integral of any rate that rises with stress. The rate need not be continuous |
| B3 | Creep strain per dwell is non-decreasing in Z |
| B4 | Damage per dwell is non-decreasing in Z, for any ductility law whose damage rate rises with stress |

**For R5.** An upper bound on Z is conservative for the creep strain and the damage. The dwell creep strain is also added to the strain range used for fatigue (Bradford and Holt), so B3 covers that term too. B2 covers time-fraction damage as well, whose rate 1/t_r(σ) rises with stress.

### Part C: follow-up that varies during the dwell

| ID | Statement |
|---|---|
| C1 | If Z_lo ≤ Z(t) ≤ Z_hi, the stress lies between the constant-Z_lo and constant-Z_hi histories |
| C2 | The same for creep strain, damage and any stress-monotone integral |

**For R5.** A finite-element analysis gives a Z that changes during the dwell. Its maximum is a safe single value.

### Part D: relaxation with primary load

| ID | Statement |
|---|---|
| D1 | The stress never drops below the primary stress σ_ss, never exceeds σ₀ and never increases |
| D2, D2b | Relaxing as if there were no primary load and then clipping at σ_ss under-estimates the stress, the creep strain and the damage |
| D3 | In an endless dwell the stress tends to σ_ss |
| D4 | Creep strain = forward creep f(σ_ss)·t + Zs·(σ₀ − σ)/E. This is the split that Zs is described as making |
| D5–D7 | With primary load, larger Zs still gives higher stress, more creep strain and more damage |
| D8 | A higher primary stress or a higher start stress gives a higher stress history |

### Part E: SMDE damage per dwell

| ID | Statement |
|---|---|
| E1 | Without primary load, damage per dwell = (Z/E)·∫ dσ/ε_f over the stresses passed through. Dwell time matters only through the end stress |
| E2, E3 | Closed forms for Norton creep with SMDE: d_c = Z/(E·C·A^n₁)·(σ₀^q − σ_h^q)/q with q = 1 + m₁ − n·n₁, and the logarithmic form when q = 0 |
| E4 | The SMDE damage rate rises with stress if and only if n(1 − n₁) + m₁ ≥ 0 |
| E5, E5a–E5d | Shelves, maxima and minima of ductility laws, and stress-only branches all preserve that property |
| E8 | The R5-form ductility has a damage rate that rises with stress, under the same condition |
| E6 | Damage per dwell is non-decreasing in Z if and only if n(1 − n₁) + m₁ ≥ 0 |
| E7 | Bounding cycle: N dwells with σ₀ᵢ ≤ σ̄, Zᵢ ≤ Z̄, Tᵢ ≤ T̄ have total damage at most N times the envelope dwell |
| E9, E10 | Headline. Norton creep, primary load, SMDE with constant shelves (E9) or in the R5 form (E10): damage per dwell is non-decreasing in the follow-up factor when n(1 − n₁) + m₁ ≥ 0 |
| E11 | Added after the review. For a creep law without hardening and no primary load, damage per dwell divided by Z is non-increasing in Z, so the damage grows at most in proportion to Z |

### Part F: creep-rate scatter

Here the creep law is multiplied by a factor A, and the question is which A in a scatter band gives the most damage.

| ID | Statement |
|---|---|
| F0, F0a | Multiplying the creep rate by A runs the same stress history A times faster. Damage = A^(−n₁)/C × an integral up to "clock time" A·T |
| F1 | ∂d_c/∂A = (T·ḋ_end − n₁·d_c)/A, with ḋ_end the damage rate at the end of the dwell |
| F2 | If ductility does not rise with strain rate (n₁ ≤ 0), damage is non-decreasing in A |
| F6 | The clock argument for any creep law, with or without primary load |
| F7, F8 | If the ductility depends on stress only and does not rise with it (a lower shelf, or R5's lower branch), faster creep never gives less damage. F8 includes primary load |
| F3 | If 0 < n₁ < 1 + m₁, then for a long enough dwell, faster creep gives less damage. Proved after the review |
| F4 | Damage rises with A up to one worst case A\* and falls beyond it. Proved after the review |
| F5 | The worst case relaxes the stress to a fixed fraction x\* of σ₀, and x\* depends only on n, n₁ and m₁. Proved after the review |
| F9 | Added after the review. Damage per dwell = a reference damage, which contains no creep coefficient, times one curve of the relaxation ratio (the master curve) |
| F10 | Added after the review. The damage at the worst-case creep rate bounds the damage at every creep rate |
| F11, F12 | Added after the review. The same bound for the R5 form of the ductility and for constant shelves |

F0–F5 and F9–F12 are for Norton creep with SMDE; F0–F5, F9 and F10 are without shelves. Section 4 and the paper give the size of the effect in practice.

### Part G: strain hardening

The creep rate is F(σ, ε): rising with stress, falling with accumulated creep strain. Primary creep may be restarted at the start of the dwell or carried over. No primary load in this part.

| ID | Statement | Creep laws covered |
|---|---|---|
| G0 | The stress does not change sign | Any of that shape |
| G1, G2 | Creep strain and stress are non-decreasing in Z | Any of that shape, including RCC-MR primary-then-secondary |
| G4, G4a | If the ductility depends on stress only, damage per dwell is non-decreasing in Z | Any of that shape |
| G3 | The creep rate at every instant is non-decreasing in Z | F = a(σ)/c(ε) with a and c log-concave. Power laws qualify, so RCC-MR primary creep does |
| G5, G5b | Damage rate and damage per dwell are non-decreasing in Z, for a damage rate that rises with both strain rate and stress. SMDE with 0 ≤ n₁ ≤ 1 and m₁ ≥ 0 qualifies, with or without shelves | As G3 |

**The counterexample.** G5 needs its condition on the creep law. Take a creep rate of 1 above a stress of 0.8 and 0.5 below it, which stops once the creep strain reaches 0.5. Take a ductility of 1 at low rates that rises in proportion to the rate above a rate of 0.5. Set E = σ₀ = T = 1. Then Z = 1 gives damage 0.4 and Z = 2 gives 0.3. With the higher Z the stress stays high for longer, so more of the same capped strain is taken at the fast rate, where the ductility is higher. The checker reproduces this in exact arithmetic. It needs creep that shuts off within one dwell, which the RCC-MR law does not do.

## 4. What the numbers say

The study (now `papers/topic1-elastic-follow-up/study.py`, with its stored results in `results.json` beside it) runs one dwell with the RCC-MR law for 550 °C (strain hardening, primary then secondary), the relaxation equation with primary load, and the published 316H ductility curve. It is an illustration with public numbers. It is not an assessment. The tables below are the ones of the review; the paper's Section 4 and Appendix A have the current and fuller set, including the parametric study over the ductility constants and the published fits for one cast.

### Follow-up factor

Damage per dwell relative to Z = 3. Dwell of 1500 h, primary creep restarted, primary stress 60 MPa, mean creep law:

| Start stress (MPa) | Z = 1 | Z = 2 | Z = 3 | Z = 5 | Z = 10 | No relaxation |
|---|---|---|---|---|---|---|
| 150 | 0.56 | 0.83 | 1.00 | 1.21 | 1.45 | 1.9 |
| 200 | 0.47 | 0.77 | 1.00 | 1.33 | 1.80 | 3.0 |
| 250 | 0.42 | 0.74 | 1.00 | 1.41 | 2.11 | 5.0 |
| 300 | 0.40 | 0.72 | 1.00 | 1.47 | 2.36 | 11 |
| 400 | 0.37 | 0.70 | 1.00 | 1.57 | 2.93 | 40 |

So Z is a first-order input. In this table, going from Z = 3 to Z = 5 raises damage per dwell by 21 to 57 %.

**The cases no theorem covers yet.** No single theorem covers primary load together with strain hardening, the two-branch creep law and rate-dependent ductility. I scanned 432 combinations of start stress, dwell length, primary stress, carried-in strain, creep-rate factor and stress exponent of the ductility, each at seven values of Z from 1 to no relaxation. Damage was non-decreasing in Z in all 432. That is evidence, not proof. (Later, dwells of 30,000 h and more showed small exceptions, and G10 proves that there can be some.)

### Creep-rate scatter

Largest damage over a creep-rate band of ×0.17 to ×6, divided by the damage with the fastest creep in the band. A value of 1.00 means the fastest creep is the worst case. Each entry is the largest over dwells of 500, 1500 and 10 000 h, with primary creep restarted.

| Start stress (MPa) | Z = 1 | Z = 3 |
|---|---|---|
| 150 | 1.00 | 1.00 |
| 200 | 1.00 | 1.00 |
| 250 | 1.01 | 1.00 |
| 300 | 1.04 | 1.00 |
| 400 | 1.13 | 1.01 |

- A primary stress of 60 MPa or the lower-bound ductility shelf changes these by less than 0.01.
- With 1 % creep strain carried in, the ratio is 1.00 up to 300 MPa. At 400 MPa it is at most 1.06 for Z = 1 and 1.04 for Z = 3.
- Moving the knee of the ductility curve to rates 100 times lower, or removing the shelves altogether, raises the largest value to 1.17.

So for Z = 3 the fastest creep in the band is within 1 % of the worst case when primary creep restarts, and within 4 % otherwise. The exception is near-pure relaxation from a high start stress. I did not run Z above 3; larger Z relaxes the stress less, so I expect the effect to be smaller still.

The earlier version of this guide quoted ratios of 1.25 and 1.73. Those came from an idealised model (Norton creep, no shelves, relaxation to 0.3–0.5 of the start stress) and are not representative.

## 5. What is still open

**Proofs.**

- **F3, F4, F5.** Proved since the review. Nothing numbered is open.
- **Primary load with strain hardening.** Settled since the review (G8 to G12, see "Since the review"). The proof route recorded at the time was:
  - Plot stress against creep strain. Along a dwell, dσ/dε = −(Ē/Z)·(1 − F(σ_ss, ε)/F(σ, ε)). That is a single equation of the kind O1 handles, so at equal creep strain a lower Z gives a lower stress.
  - Creep strain against time then follows by a second use of O1. So does damage for a stress-only ductility.
  - Stress against time needs one more condition: the excess rate F(σ, ε) − F(σ_ss, ε) must fall as strain accumulates. The RCC-MR law satisfies it at every tabulated temperature: written in strain-hardening form, its primary creep has a higher stress exponent (9.5 to 11.1) than its secondary creep (8.2 to 10.0).
- **Two-branch creep law with rate-dependent ductility** (G3 and G5 for RCC-MR primary-then-secondary). Proved since the review for a dwell without primary load (G11, G11a). With one, the counterexample G10 applies.

**Outside the model.**

- Start-of-dwell stress below the primary stress (R5 holds the stress constant; Q3).
- A stress state that changes shape during relaxation, so the multiaxial ductility factor varies.
- Temperature change within a dwell, and compressive dwells.
- How σ₀ evolves from cycle to cycle. That is Topic 2.

**Only someone with access to R5 can confirm:**

1. that Revision 003 defines Zs through the equation in Q3, and which stress it uses for σ_ss;
2. the SMDE constants that assessments use for 316H, which set the size of every effect but not the direction of the Z results;
3. whether R5 prescribes mean or bounding creep data for the relaxation calculation, and whether a slower-creep sensitivity case is required.

**Novelty of Part F.** One literature search did not find the claim stated (search report). Its ingredients are known qualitatively: several papers note that strain accumulated quickly early in a dwell is less damaging. R5's own text was not available to check.

## 6. How to re-run everything

The repository's `README.md` has the commands. In short, with [mise](https://mise.jdx.dev) installed:

```bash
mise install
```

```bash
mise run setup
```

```bash
mise run reproduce
```

The last command has Lean check every proof, lists which statements are proved (and fails if any is not), runs the numerical checks and the unit tests, reruns the study and compares it with the stored results, and typesets the paper.

| Path | Contents |
|---|---|
| `lean/CreepLean/Topic1/Defs.lean` | Every modelling definition. The file to audit |
| `lean/CreepLean/Topic1/Relaxation.lean` | Parts A, B, C |
| `lean/CreepLean/Topic1/PrimaryLoad.lean` | Part D |
| `lean/CreepLean/Topic1/Damage.lean` | Part E |
| `lean/CreepLean/Topic1/CreepScatter.lean` | Part F |
| `lean/CreepLean/Topic1/StrainHardening.lean` | Part G and the counterexample |
| `lean/CreepLean/ODE/Comparison.lean` | O1, O2 |
| `docs/topic1-statements.md` | Every numbered statement in Lean, generated |

## 7. Sources

Read (key passages, equations and figures):

- R. Bradford, tutorial notes for "T73S04: Perform Creep-Fatigue Initiation Assessments Using R5 Volume 2/3": Session 31 (hysteresis cycle, ductility, the R5 ductility equation), Session 34 (relaxation and elastic follow-up), and the Expectations Guide for T73S04. rickbradford.co.uk.
- R. Bradford, tutorial notes T73S06 Session 23 (creep ductility curves credited to R66, Fig. 8b).
- R. A. W. Bradford and P. J. Holt, "Application of Probabilistic Modelling to the Lifetime Management of Nuclear Boilers in the Creep Regime: Part 2", preprint.
- R. Bradford, "Application of probabilistic assessments to the lifetime management of nuclear boilers in the creep regime", SMiRT-23, 2015 (Table 1).
- R5 and R6 Newsletter 56, December 2024.
- H. E. Coules and others, "Full-tensor measurement of multiaxial creep stress relaxation in Type 316H stainless steel", UKAEA-CCFE-PR(20)132 (RCC-MR coefficients, Table 3).
- M. Petkov, M. Messner and M. Spindler, "Assessing the accuracy of time-fraction and ductility exhaustion approaches for creep-fatigue damage prediction through feature-test validation".

Search report only at the time of the review (not re-opened by me then):

- Ainsworth and Kim (2020) on Zs.
- Zentuti and others on probabilistic R5 assessment, including the creep-rate scatter of 0.38 in log₁₀ (checked since: see below).
- Published SMDE fits for other alloys and temperatures.

Read after the review: the five papers the author supplied (Ainsworth 2006; Ainsworth and Kim 2020; Spindler 2004; Spindler 2007; Wang and others 2016), Spindler's 2006 Liège conference paper with the cast BQ fits, the open preprint of Wang and others 2018 on relaxation with elastic follow-up, and the Oak Ridge report ORNL/TM-2019/1224. The creep-rate scatter of 0.3805 was checked in the accepted manuscripts of both papers that the paper cites for it: Table 1 of Zentuti and others (2020), a scanned document read by character recognition and by eye, which lists it for the log₁₀ of the creep strain rate, and the input table of Zare Chavoshi, Bradford and Booker (2021), which calls it the scatter in log₁₀ of the creep strain rate; the rest of those two papers was not read. The paper's reference list (`papers/topic1-elastic-follow-up/refs.bib`) is the checked list of what is cited and from which copy it was read.
