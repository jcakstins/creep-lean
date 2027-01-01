module

public import Mathlib

/-!
# Conclusions of the statistical analysis and the assumptions from which they follow

The file covers the steps of `model.py`, `heatstats.py` and `evaluate.py` that lead from the fitted
numbers to a statement in the text. `HeatFactors.lean` has the five theorems on two heats.
`assumptions.md` has one row for each statement of the text.

Proved here, each from the conditions that stand in the theorem:

* what the constants `m` and `d` of a heat mean at equal life and at equal stress (Theorems 1 to 4),
  when `k` and `m` cannot be separated (5), and that the sign of an effect can depend on the basis of
  comparison (6). A strength that depends on temperature lies outside the tested description (7);
* the probability that the permutation test declares an effect where there is none (8 to 11), and the
  form of it that the text uses, with permutations within the grades (22);
* the probability that the ratio of likelihoods exceeds the simulated limit although one strength and
  one activation energy for each heat are sufficient, for known constants (12, 13), and the same with a
  factor on time beside them and with constants of a heat that are correlated in any way (25);
* the same for an exact test that needs neither known constants nor a distribution of the constants of
  the heats (23, 24). The statements of the text on one strength rest on it;
* what the predicted fraction says, for which new composition it holds, and what the errors of the
  estimates permit (14 to 17);
* what the slope on one parameter contains (18), what the share of variance from stress and
  temperature says (19), and the comparison of models (20, 21).

Not proved, and not provable here:

* that the steels meet a condition: the common curve is a polynomial of the stated terms, the scatter of
  the tests is independent and has the distribution that is simulated;
* that the programs find the largest likelihood and, for each pair of heats, the smallest sum of squares
  over the one unknown of Theorem 24, and that their numbers are right;
* that the estimated constants of the simulation are good enough for Theorems 13 and 25. They hold for
  known constants and for one function of the data. The program estimates the constants, and the search
  for the largest likelihood begins at the constants that were drawn in the simulated data and at
  estimates in the observed data. Theorem 24 has none of these conditions;
* that a test rejects if a description is wrong. The power is computed by simulation;
* any statement on a cause.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace StatisticalInference

/-!
## The regression equation

All statements hold at one temperature. `x` is the logarithm of the stress divided by the reference
stress `exp x0` of the program, the geometric mean of the stresses of the group. `P` is the common
curve at this temperature, as a function of the reduced stress `u = (1 + d) (x - m)`. The constant `c`
stands for `k + q z` and is zero if `k = 0` at the reference temperature, where `z = 0`.
-/

/-- Logarithm of the life of a heat with the constants `c`, `m` and `d`. The average heat has
`c = m = d = 0`. -/
def lnLife (P : ℝ → ℝ) (c m d x : ℝ) : ℝ := P ((1 + d) * (x - m)) + c

/-- Creep exponent: minus the slope of the logarithm of the life. -/
noncomputable def exponent (L : ℝ → ℝ) (x : ℝ) : ℝ := -deriv L x

/-- The exponent of a heat is `1 + d` times that of the common curve at the same reduced stress. -/
lemma exponentOfHeat (P : ℝ → ℝ) (c m d x : ℝ) :
    exponent (lnLife P c m d) x = (1 + d) * exponent P ((1 + d) * (x - m)) := by
  have h1 : deriv (lnLife P c m d) x = deriv (fun x => P ((1 + d) * (x - m))) x := by
    unfold lnLife
    exact deriv_add_const _
  have h2 : deriv (fun x => P ((1 + d) * (x - m))) x = (1 + d) * deriv P ((1 + d) * (x - m)) := by
    have := deriv_comp_sub_const (fun y => P ((1 + d) * y)) m x
    rw [this, deriv_comp_mul_left, smul_eq_mul]
  unfold exponent
  rw [h1, h2]; ring

/-- **Theorem 1, equal life.** The life decreases with the reduced stress on `S`, which contains the
reduced stresses of both tests, and both heats have the same `c`. Then two heats have the same life if
and only if they have the same reduced stress, and there their exponents have the ratio
`(1 + dB) / (1 + dA)`. Against the average heat, `d` is the relative difference of the exponent. -/
theorem equalLife {P : ℝ → ℝ} {S : Set ℝ} {c mA dA mB dB xA xB : ℝ} (hP : StrictAntiOn P S)
    (hA : (1 + dA) * (xA - mA) ∈ S) (hB : (1 + dB) * (xB - mB) ∈ S) :
    (lnLife P c mA dA xA = lnLife P c mB dB xB ↔ (1 + dA) * (xA - mA) = (1 + dB) * (xB - mB)) ∧
    (lnLife P c mA dA xA = lnLife P c mB dB xB →
      (1 + dA) * exponent (lnLife P c mB dB) xB = (1 + dB) * exponent (lnLife P c mA dA) xA) := by
  have key : lnLife P c mA dA xA = lnLife P c mB dB xB ↔
      (1 + dA) * (xA - mA) = (1 + dB) * (xB - mB) := by
    unfold lnLife
    rw [add_left_inj, hP.injOn.eq_iff hA hB]
  refine ⟨key, fun h => ?_⟩
  rw [exponentOfHeat, exponentOfHeat, key.1 h]; ring

/-- **Theorem 2, strength at a given life.** `x` is the stress at which the heat has the life that the
average heat has at the stress `y`, both as logarithms. Then the logarithm of the strength ratio is
`m - y d / (1 + d)`. It is `m` only at the life that the average heat has at the reference stress. -/
theorem strengthAtLife {P : ℝ → ℝ} {S : Set ℝ} {m d x y : ℝ} (hP : StrictAntiOn P S)
    (hd : 0 < 1 + d) (hx : (1 + d) * (x - m) ∈ S) (hy : y ∈ S) (same : lnLife P 0 m d x = P y) :
    x - y = m - y * (d / (1 + d)) := by
  have h : (1 + d) * (x - m) = y := hP.injOn hx hy (by simpa [lnLife] using same)
  have h1 : x - m = y / (1 + d) := by rw [eq_div_iff hd.ne']; linarith
  have h2 : y / (1 + d) = y - y * (d / (1 + d)) := by field_simp; ring
  linarith

/-- **Theorem 3, one strength.** With `k = 0`, the strength ratio of a heat is the same at every life
that the average heat has on an interval of stress if and only if `d = 0`. -/
theorem oneStrengthIff {P : ℝ → ℝ} {a b m d : ℝ} (hP : StrictAntiOn P (Ioo a b)) (hab : a < b)
    (hd : 0 < 1 + d) :
    (∃ s, ∀ y ∈ Ioo a b, ∀ x, (1 + d) * (x - m) ∈ Ioo a b → lnLife P 0 m d x = P y → x - y = s) ↔
      d = 0 := by
  constructor
  · rintro ⟨s, h⟩
    have key : ∀ y ∈ Ioo a b, m - y * (d / (1 + d)) = s := fun y hy => by
      have h1 : (1 + d) * (y / (1 + d) + m - m) = y := by
        rw [add_sub_cancel_right]; exact mul_div_cancel₀ y hd.ne'
      have h2 : lnLife P 0 m d (y / (1 + d) + m) = P y := by rw [lnLife, h1, add_zero]
      rw [← h y hy _ (by rwa [h1]) h2]
      exact (strengthAtLife hP hd (by rwa [h1]) hy h2).symm
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 hab
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 hy.2
    have h3 := (key y hy).trans (key z ⟨hy.1.trans hz.1, hz.2⟩).symm
    have h4 : (z - y) * (d / (1 + d)) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith [hz.1]
    · exact (div_eq_zero_iff.1 h5).resolve_right hd.ne'
  · rintro rfl
    exact ⟨m, fun y hy x hx h => by simpa using strengthAtLife hP hd hx hy h⟩

/-- **Theorem 4, equal stress.** In the regression without `m`, the exponent of a heat is `1 + d` times
that of the average heat at the reference stress `x = 0`. At another stress it differs from this by at
most `(1 + d) L |d x|`, where `L` is the largest change of the common exponent per unit of `x`. -/
theorem equalStress {P : ℝ → ℝ} {S : Set ℝ} {c d x L : ℝ}
    (hL : ∀ y ∈ S, ∀ z ∈ S, |exponent P y - exponent P z| ≤ L * |y - z|) (hx : x ∈ S)
    (hu : (1 + d) * x ∈ S) :
    exponent (lnLife P c 0 d) 0 = (1 + d) * exponent P 0 ∧
      |exponent (lnLife P c 0 d) x - (1 + d) * exponent P x| ≤ |1 + d| * (L * |d * x|) := by
  refine ⟨by simp [exponentOfHeat], ?_⟩
  rw [exponentOfHeat, sub_zero, ← mul_sub, abs_mul]
  have := hL _ hu _ hx
  rw [show (1 + d) * x - x = d * x by ring] at this
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

/-- **Theorem 4, rate of the difference.** For a small `d` the relative difference of the exponent at
equal stress is `d (1 + x n' / n)`, with the exponent `n` and its derivative `n'` of the common curve at
the stress `x`. It is `d` at the reference stress only, or if the exponent is constant. -/
theorem equalStressSlope {P : ℝ → ℝ} {c x n' : ℝ} (hn : HasDerivAt (exponent P) n' x) :
    HasDerivAt (fun d => exponent (lnLife P c 0 d) x) (exponent P x + x * n') 0 := by
  have h1 : (fun d => exponent (lnLife P c 0 d) x) =
      fun d => (1 + d) * exponent P ((1 + d) * x) := by
    funext d; rw [exponentOfHeat, sub_zero]
  rw [h1]
  have h2 : HasDerivAt (fun d : ℝ => 1 + d) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
  have h3 : HasDerivAt (fun d : ℝ => (1 + d) * x) x 0 := by simpa using h2.mul_const x
  have h4 : HasDerivAt (fun d : ℝ => exponent P ((1 + d) * x)) (n' * x) 0 := by
    refine HasDerivAt.comp (h₂ := exponent P) (0 : ℝ) ?_ h3
    simpa using hn
  convert h2.mul h4 using 1
  simp; ring

/-- **Theorem 4, factor on time.** In the regression without `m`, a heat differs from the average heat
by a factor on time on an interval that contains the reference stress if and only if `d = 0`. The
common exponent is not zero at the reference stress. -/
theorem timeIff {P : ℝ → ℝ} {a b c d : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (hn : exponent P 0 ≠ 0) :
    (∃ k, ∀ x ∈ Ioo a b, lnLife P c 0 d x = P x + k) ↔ d = 0 := by
  constructor
  · rintro ⟨k, h⟩
    have h1 : lnLife P c 0 d =ᶠ[nhds 0] fun x => P x + k :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0) h
    have h2 : exponent (lnLife P c 0 d) 0 = exponent P 0 := by
      unfold exponent; rw [h1.deriv_eq, deriv_add_const]
    rw [exponentOfHeat] at h2
    simp only [sub_zero, mul_zero] at h2
    have h3 : d * exponent P 0 = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right hn
  · rintro rfl
    exact ⟨c, fun x _ => by simp [lnLife]⟩

/-- **Theorem 5, constant exponent.** If the common exponent `n` is constant, two sets of heat constants
give the same life at every stress if and only if they agree in `n (1 + d)` and in `k + n (1 + d) m`.
Then `k` and `m` cannot be determined separately. -/
theorem constantExponent {a n k m d k' m' d' : ℝ} :
    (∀ x, lnLife (fun u => a - n * u) k m d x = lnLife (fun u => a - n * u) k' m' d' x) ↔
      n * (1 + d) = n * (1 + d') ∧ k + n * (1 + d) * m = k' + n * (1 + d') * m' := by
  unfold lnLife
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ x
    linear_combination (-x) * h1 + h2

lemma exponentExp (u : ℝ) : exponent (fun u => -Real.exp u) u = Real.exp u := by
  unfold exponent
  rw [deriv.fun_neg, Real.deriv_exp, neg_neg]

/-- **Theorem 6, basis of comparison.** There is a common curve with an exponent that increases with
stress, and a stronger heat, for which the exponent is smaller than that of the average heat at equal
stress and larger at equal life, at every life. -/
theorem signDependsOnBasis : ∃ (P : ℝ → ℝ) (m d : ℝ), StrictAnti P ∧ Monotone (exponent P) ∧
    0 < m ∧ 0 < d ∧ exponent (lnLife P 0 m d) 0 < exponent P 0 ∧
    ∀ x y, lnLife P 0 m d x = P y → exponent P y < exponent (lnLife P 0 m d) x := by
  have anti : StrictAnti fun u => -Real.exp u := fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h)
  refine ⟨fun u => -Real.exp u, 1 / 2, 3 / 20, anti, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro x y h
    rw [exponentExp, exponentExp]
    exact Real.exp_le_exp.2 h
  · rw [exponentOfHeat, exponentExp, exponentExp]
    have h1 := Real.add_one_lt_exp (show (23 / 40 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.exp ((1 + 3 / 20) * (0 - 1 / 2)) = (Real.exp (23 / 40))⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    rw [h2, Real.exp_zero, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith
  · intro x y h
    have h1 := ((equalLife (c := 0) (mA := 0) (dA := 0) (xA := y) (anti.strictAntiOn univ)
      (mem_univ _) (mem_univ _)).2 (by simpa [lnLife] using h.symm))
    have h2 : exponent (lnLife (fun u => -Real.exp u) 0 0 0) y =
        exponent (fun u => -Real.exp u) y := by rw [exponentOfHeat]; simp
    rw [h2] at h1
    have h3 : 0 < exponent (fun u => -Real.exp u) y := by rw [exponentExp]; exact Real.exp_pos _
    linarith

/-- At a low stress a heat with any `d > 0` can have a smaller exponent than the average heat at equal
stress, although it has the larger one at the reference stress. -/
theorem equalStressSign : ∃ (P : ℝ → ℝ) (x : ℝ), ∀ d > 0,
    exponent P 0 < exponent (lnLife P 0 0 d) 0 ∧ exponent (lnLife P 0 0 d) x < exponent P x := by
  refine ⟨fun u => -Real.exp u, -2, fun d hd => ?_⟩
  simp only [exponentOfHeat, exponentExp, sub_zero, mul_zero, Real.exp_zero, mul_one]
  refine ⟨by linarith, ?_⟩
  have h1 := Real.add_one_lt_exp (show d * 2 ≠ 0 by positivity)
  have h2 : Real.exp ((1 + d) * -2) * Real.exp (d * 2) = Real.exp (-2) := by
    rw [← Real.exp_add]; ring_nf
  rw [← h2, mul_comm]
  exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)

/-- **Theorem 7, strength that depends on temperature.** Here `z` is the temperature variable. There is a
heat with one strength at each temperature, constant in time, whose lives no regression equation with one
factor on time `k`, one strength `m` and one activation energy `q` describes. The exponent depends on
stress. So a rejection of that equation with tests at several temperatures does not show that the strength
changes with time. -/
theorem strengthWithTemperature : ∃ (P : ℝ → ℝ) (s : ℝ → ℝ), StrictAnti P ∧
    ¬ ∃ k m q : ℝ, ∀ x z, lnLife P 0 (s z) 0 x = lnLife P (k + q * z) m 0 x := by
  refine ⟨fun u => -Real.exp u, fun z => z, fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h), ?_⟩
  rintro ⟨k, m, q, h⟩
  simp only [lnLife, add_zero, one_mul] at h
  -- the change between the stresses 0 and 1 is free of `k` and `q`, and differs between `z = 0` and `z = 1`
  have h1 := h 0 0
  have h2 := h 1 0
  have h3 := h 0 1
  have h4 := h 1 1
  simp only [sub_self, sub_zero, Real.exp_zero] at h1 h2 h3 h4
  have e1 := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  have e2 : Real.exp (0 - 1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have e3 : Real.exp (0 - 1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- **Different activation energies.** Common curve `- exp u`. A heat with the strength and the exponent
constant zero has another constant `c = q z` than the average heat. Where both have the same life, its
exponent is larger by `c`, and the ratio of the stresses, `1 + c exp (-y)`, depends on the life. So `d = 0`
does not mean equal exponents at equal life, or one strength at all lives, if `c` is not the same. -/
theorem differentEnergies {c x y : ℝ}
    (same : lnLife (fun u => -Real.exp u) c 0 0 x = lnLife (fun u => -Real.exp u) 0 0 0 y) :
    exponent (lnLife (fun u => -Real.exp u) c 0 0) x =
        exponent (lnLife (fun u => -Real.exp u) 0 0 0) y + c ∧
      Real.exp (x - y) = 1 + c * Real.exp (-y) := by
  simp only [lnLife, add_zero, one_mul, sub_zero] at same
  have h : Real.exp x = Real.exp y + c := by linarith
  refine ⟨by simp [exponentOfHeat, exponentExp, h], ?_⟩
  rw [sub_eq_add_neg, Real.exp_add, h, add_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-! ## The permutation test -/

/-- p value as the program computes it: the number of drawn values that are at least as large as the
observed one, plus one, divided by the number of draws plus one. -/
noncomputable def pValue {B : ℕ} (observed : ℝ) (drawn : Fin B → ℝ) : ℝ :=
  ((Finset.univ.filter fun b => observed ≤ drawn b).card + 1) / (B + 1)

/-- At most `c` of the numbers have at most `c` numbers (itself included) that are not smaller. -/
lemma fewLargest {N : ℕ} (t : Fin N → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ((Finset.univ.filter fun i =>
      ((Finset.univ.filter fun j => t i ≤ t j).card : ℝ) ≤ c).card : ℝ) ≤ c := by
  set S := Finset.univ.filter fun i =>
    ((Finset.univ.filter fun j => t i ≤ t j).card : ℝ) ≤ c with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simpa using hc
  · obtain ⟨i, hi, low⟩ := S.exists_min_image t h
    have h1 : S ⊆ Finset.univ.filter fun j => t i ≤ t j := fun j hj => by simpa using low j hj
    have h2 : (S.card : ℝ) ≤ (Finset.univ.filter fun j => t i ≤ t j).card := by
      exact_mod_cast Finset.card_le_card h1
    exact h2.trans (Finset.mem_filter.1 hi).2

/-- The statistic number 0 and the others: the p value of the program in terms of all of them. -/
lemma pValue_le_iff {B : ℕ} (t : Fin (B + 1) → ℝ) (α : ℝ) :
    pValue (t 0) (fun b => t b.succ) ≤ α ↔
      ((Finset.univ.filter fun j => t 0 ≤ t j).card : ℝ) ≤ α * (B + 1) := by
  have h : (Finset.univ.filter fun j => t 0 ≤ t j).card =
      (Finset.univ.filter fun b : Fin B => t 0 ≤ t b.succ).card + 1 := by
    rw [Fin.univ_succ, Finset.filter_cons, ite_eq_left le_rfl, Finset.card_cons, Finset.filter_map,
      Finset.card_map]
    rfl
  rw [pValue, div_le_iff₀ (by positivity), h]
  push_cast
  rfl

/-- A larger observed value and smaller drawn values give a smaller p value. -/
lemma pValue_mono {B : ℕ} {a a' : ℝ} {t t' : Fin B → ℝ} (ha : a ≤ a') (ht : ∀ b, t' b ≤ t b) :
    pValue a' t' ≤ pValue a t := by
  have : (Finset.univ.filter fun b => a' ≤ t' b) ⊆ Finset.univ.filter fun b => a ≤ t b := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (ha.trans hb).trans (ht b)
  have h := Finset.card_le_card this
  unfold pValue
  gcongr

lemma measurable_count {𝒳 J : Type*} [MeasurableSpace 𝒳] [Fintype J] {f g : J → 𝒳 → ℝ}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) :
    Measurable fun x => ((Finset.univ.filter fun j => f j x ≤ g j x).card : ℝ) := by
  have : (fun x => ((Finset.univ.filter fun j => f j x ≤ g j x).card : ℝ)) =
      fun x => ∑ j, if f j x ≤ g j x then (1 : ℝ) else 0 := by
    funext x; simp
  rw [this]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_le (hf j) (hg j)) measurable_const measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- If at most `c` of some events happen together, their probabilities add up to at most `c`. -/
lemma sumOfProbabilities {I : Type*} [Fintype I] {E : I → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    {c : ℝ} (few : ∀ ω, (∑ i, (E i).indicator (fun _ => (1 : ℝ)) ω) ≤ c) :
    ∑ i, P.real (E i) ≤ c := by
  have h1 : ∀ i, Integrable ((E i).indicator fun _ => (1 : ℝ)) P := fun i =>
    (integrable_const _).indicator (hE i)
  calc ∑ i, P.real (E i) = ∑ i, ∫ ω, (E i).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_indicator (hE i)]; simp
    _ = ∫ ω, ∑ i, (E i).indicator (fun _ => (1 : ℝ)) ω ∂P :=
        (integral_finsetSum _ fun i _ => h1 i).symm
    _ ≤ ∫ _, c ∂P := integral_mono (integrable_finsetSum _ fun i _ => h1 i)
        (integrable_const c) few
    _ = c := by simp

/-- The event that number `i` belongs to the largest. -/
def among {N : ℕ} (c : ℝ) (i : Fin N) : Set (Fin N → ℝ) :=
  {t | ((Finset.univ.filter fun j => t i ≤ t j).card : ℝ) ≤ c}

lemma measurableSet_among {N : ℕ} (c : ℝ) (i : Fin N) : MeasurableSet (among c i) :=
  measurableSet_le (measurable_count (fun _ => measurable_pi_apply i) fun j => measurable_pi_apply j)
    measurable_const

/-- The places may be numbered in any order. -/
lemma among_perm {N : ℕ} {c : ℝ} {i : Fin N} (σ : Equiv.Perm (Fin N)) (t : Fin N → ℝ) :
    (fun j => t (σ j)) ∈ among c i ↔ t ∈ among c (σ i) := by
  have : (Finset.univ.filter fun j => t (σ i) ≤ t (σ j)).card =
      (Finset.univ.filter fun j => t (σ i) ≤ t j).card := by
    rw [← Finset.card_map σ.toEmbedding]
    congr 1
    ext j
    simp [Finset.mem_map_equiv]
  change (((Finset.univ.filter fun j => t (σ i) ≤ t (σ j)).card : ℝ) ≤ c) ↔ _
  rw [this]
  rfl

lemma sum_among {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (t : Fin N → ℝ) :
    ∑ i, (among c i).indicator (fun _ => (1 : ℝ)) t ≤ c := by
  have : ∑ i, (among c i).indicator (fun _ => (1 : ℝ)) t = ((Finset.univ.filter fun i =>
      ((Finset.univ.filter fun j => t i ≤ t j).card : ℝ) ≤ c).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : t ∈ among c i
      · rw [indicator_of_mem h]; exact (ite_eq_left h).symm
      · rw [indicator_of_notMem h]; exact (ite_eq_right h).symm
  rw [this]
  exact fewLargest t hc

/-- **Theorem 8, place among equals.** `T 0` is the observed value and the others are drawn. If the order
of all of them can be exchanged without a change of their joint distribution, the p value is at most `α`
with a probability of at most `α`. This holds for every number of draws. -/
theorem rankTest {B : ℕ} {T : Fin (B + 1) → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    (exchangeable : ∀ σ : Equiv.Perm (Fin (B + 1)),
      P.map (fun ω i => T (σ i) ω) = P.map fun ω i => T i ω) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | pValue (T 0 ω) (fun b => T b.succ ω) ≤ α} ≤ α := by
  set c := α * (B + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have mT : Measurable fun ω i => T i ω := Measurable.of_eval hT
  have e0 : {ω | pValue (T 0 ω) (fun b => T b.succ ω) ≤ α} =
      (fun ω i => T i ω) ⁻¹' among c 0 := by
    ext ω; exact pValue_le_iff (fun i => T i ω) α
  have same : ∀ i, P.real ((fun ω i => T i ω) ⁻¹' among c i) =
      P.real ((fun ω i => T i ω) ⁻¹' among c 0) := fun i => by
    have h1 : (fun ω i => T i ω) ⁻¹' among c i =
        (fun ω j => T (Equiv.swap 0 i j) ω) ⁻¹' among c 0 := by
      ext ω
      have := among_perm (c := c) (i := 0) (Equiv.swap 0 i) fun j => T j ω
      rw [Equiv.swap_apply_left] at this
      exact this.symm
    have m' : Measurable fun ω j => T (Equiv.swap 0 i j) ω := Measurable.of_eval fun j => hT _
    rw [h1, ← map_measureReal_apply m' (measurableSet_among c 0),
      ← map_measureReal_apply mT (measurableSet_among c 0), exchangeable]
  have total := sumOfProbabilities P (E := fun i => (fun ω i => T i ω) ⁻¹' among c i)
    (fun i => mT (measurableSet_among c i)) (c := c) fun ω => sum_among hc0 fun i => T i ω
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  rw [e0]
  have pos : (0 : ℝ) < B + 1 := by positivity
  push_cast at total
  rw [hc, mul_comm] at total
  exact le_of_mul_le_mul_right total pos

/-- The draws are random: each list of draws is equally probable, whatever the data are. The generator
of random numbers is assumed to do this. -/
def DrawnAtRandom {𝒳 D : Type*} [MeasurableSpace 𝒳] [Fintype D] (X : Ω → 𝒳) (π : Ω → D) : Prop :=
  ∀ d, ∀ A, MeasurableSet A → P.real {ω | X ω ∈ A ∧ π ω = d} = P.real {ω | X ω ∈ A} / Fintype.card D

omit [IsProbabilityMeasure P] in
lemma DrawnAtRandom.part {𝒳 𝒴 D : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype D]
    {X : Ω → 𝒳} {π : Ω → D} (h : DrawnAtRandom P X π) {f : 𝒳 → 𝒴} (hf : Measurable f) :
    DrawnAtRandom P (fun ω => f (X ω)) π := fun d A hA => h d (f ⁻¹' A) (hf hA)

/-- **Theorem 9, random permutations.** `act g` permutes the data `X`. If no permutation changes the
distribution of the data, and the permutations are drawn at random, the p value of any statistic `T` is at
most `α` with a probability of at most `α`. The proof uses no property of the steels but this one. It
also covers the test of the yes-or-no outcome in `classification`. -/
theorem permutationTest {𝒳 G : Type*} [MeasurableSpace 𝒳] [Group G] [Fintype G] {B : ℕ}
    {X : Ω → 𝒳} {π : Ω → Fin B → G} {act : G → 𝒳 → 𝒳} {T : 𝒳 → ℝ} (hX : Measurable X)
    (hT : Measurable T) (hact : ∀ g, Measurable (act g))
    (act_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (invariant : ∀ g, P.map (fun ω => act g (X ω)) = P.map X) (draws : DrawnAtRandom P X π)
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | pValue (T (X ω)) (fun b => T (act (π ω b) (X ω))) ≤ α} ≤ α := by
  classical
  set c := α * (B + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  let t : (Fin (B + 1) → G) → 𝒳 → Fin (B + 1) → ℝ := fun f x i => T (act (f i) x)
  have mt : ∀ f, Measurable (t f) := fun f => Measurable.of_eval fun i => hT.comp (hact (f i))
  let q : (Fin (B + 1) → G) → Fin (B + 1) → ℝ := fun f i => P.real {ω | t f (X ω) ∈ among c i}
  have mq : ∀ f i, MeasurableSet {ω | t f (X ω) ∈ among c i} := fun f i =>
    hX (mt f (measurableSet_among c i))
  -- one list of permutations
  let E : (Fin B → G) → Set 𝒳 := fun g => {x | pValue (T x) (fun b => T (act (g b) x)) ≤ α}
  have mE : ∀ g, MeasurableSet (E g) := fun g => by
    have : E g = (fun x => Fin.cons (T x) fun b => T (act (g b) x) : 𝒳 → Fin (B + 1) → ℝ) ⁻¹'
        among c 0 := by
      ext x
      exact pValue_le_iff (Fin.cons (T x) fun b => T (act (g b) x)) α
    rw [this]
    refine Measurable.of_eval (fun i => ?_) (measurableSet_among c 0)
    refine Fin.cases ?_ (fun b => ?_) i
    · exact hT
    · exact hT.comp (hact (g b))
  -- the data may be permuted first
  have first : ∀ (g : Fin B → G) (h : G), P.real {ω | X ω ∈ E g} =
      q (Fin.cons h fun b => g b * h) 0 := fun g h => by
    have h1 : P.real {ω | X ω ∈ E g} = P.real {ω | act h (X ω) ∈ E g} := by
      have a := map_measureReal_apply (μ := P) hX (mE g)
      have b := map_measureReal_apply (μ := P) ((hact h).comp hX) (mE g)
      have e := invariant h
      change P.map (act h ∘ X) = _ at e
      rw [e] at b
      exact a.symm.trans b
    rw [h1]
    congr 1
    ext ω
    have := pValue_le_iff (t (Fin.cons h fun b => g b * h) (X ω)) α
    simp only [t, Fin.cons_zero, Fin.cons_succ, act_mul] at this
    exact this
  -- sum over all lists and all first permutations
  have all : (Fintype.card G : ℝ) * ∑ g, P.real {ω | X ω ∈ E g} = ∑ f, q f 0 := by
    have h1 : ∀ h : G, ∑ g, P.real {ω | X ω ∈ E g} = ∑ g : Fin B → G, q (Fin.cons h g) 0 :=
      fun h => by
        exact (Finset.sum_congr rfl fun g _ => first g h).trans
          (Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin B => Equiv.mulRight h)
            fun g => q (Fin.cons h g) 0)
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, Finset.sum_congr rfl fun h _ => h1 h,
      ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv fun _ => G) _ _ fun _ => rfl
  -- every place in the list is as good as the first
  have place : ∀ i, ∑ f, q f i = ∑ f, q f 0 := fun i => by
    rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl G)) fun f => q f i]
    refine Finset.sum_congr rfl fun f _ => ?_
    change P.real _ = P.real _
    congr 1
    ext ω
    have := among_perm (c := c) (i := i) (Equiv.swap 0 i) (t f (X ω))
    rw [Equiv.swap_apply_right] at this
    exact this
  have bound : (B + 1 : ℝ) * ∑ f, q f 0 ≤ c * (Fintype.card G : ℝ) ^ (B + 1) := by
    have h1 : (B + 1 : ℝ) * ∑ f, q f 0 = ∑ f, ∑ i, q f i := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => place i]
      simp
    rw [h1]
    calc ∑ f, ∑ i, q f i ≤ ∑ _f : Fin (B + 1) → G, c := Finset.sum_le_sum fun f _ =>
          sumOfProbabilities P (fun i => mq f i) fun ω => sum_among hc0 (t f (X ω))
      _ = c * (Fintype.card G : ℝ) ^ (B + 1) := by simp [mul_comm]
  have pG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have pB : (0 : ℝ) < B + 1 := by positivity
  have total : ∑ g, P.real {ω | X ω ∈ E g} ≤ α * (Fintype.card G : ℝ) ^ B := by
    rw [← all, hc] at bound
    refine le_of_mul_le_mul_left ?_ (mul_pos pB pG)
    calc _ = (B + 1 : ℝ) * (Fintype.card G * ∑ g, P.real {ω | X ω ∈ E g}) := by ring
      _ ≤ _ := bound
      _ = _ := by ring
  have cover : {ω | pValue (T (X ω)) (fun b => T (act (π ω b) (X ω))) ≤ α} ⊆
      ⋃ g, {ω | X ω ∈ E g ∧ π ω = g} := fun ω hω => mem_iUnion.2 ⟨π ω, hω, rfl⟩
  calc _ ≤ P.real (⋃ g, {ω | X ω ∈ E g ∧ π ω = g}) := measureReal_mono cover
    _ ≤ ∑ g, P.real {ω | X ω ∈ E g ∧ π ω = g} := measureReal_iUnion_fintype_le _
    _ = (∑ g, P.real {ω | X ω ∈ E g}) / (Fintype.card G : ℝ) ^ B := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [draws g _ (mE g)]
        simp
    _ ≤ α := by rw [div_le_iff₀ (by positivity)]; exact total

section Regression
variable {ι K : Type*} [Fintype ι]

/-! The index `h` runs over the compositions. `w` are weights, and `c` is one parameter. -/

/-- Weighted mean. -/
noncomputable def mean (w v : ι → ℝ) : ℝ := (∑ h, w h * v h) / ∑ h, w h

/-- Weighted covariance. -/
noncomputable def cov (w u v : ι → ℝ) : ℝ :=
  (∑ h, w h * ((u h - mean w u) * (v h - mean w v))) / ∑ h, w h

/-- Slope of the regression of `v` on the one parameter `c`, with an intercept. -/
noncomputable def slope (w c v : ι → ℝ) : ℝ := cov w c v / cov w c c

/-- t value of this slope, as in `tvalues`. -/
noncomputable def tValue (w c v : ι → ℝ) : ℝ :=
  slope w c v / √((∑ h, w h * (v h - mean w v - slope w c v * (c h - mean w c)) ^ 2) /
    (Fintype.card ι - 2) / ∑ h, w h * (c h - mean w c) ^ 2)

/-- Weight of a composition. `y h` is its value and the error of the value. `s y` is the standard
deviation between the compositions, estimated from all values and errors (`spread_of`). -/
noncomputable def weight (s : (ι → ℝ × ℝ) → ℝ) (y : ι → ℝ × ℝ) (h : ι) : ℝ :=
  1 / ((y h).2 ^ 2 + s y ^ 2)

/-- t value of one parameter from the values, their errors and the parameter. -/
noncomputable def effect (s : (ι → ℝ × ℝ) → ℝ) (y : ι → ℝ × ℝ) (c : ι → ℝ) : ℝ :=
  tValue (weight s y) c fun h => (y h).1

lemma mean_perm (σ : Equiv.Perm ι) (w v : ι → ℝ) :
    mean (fun h => w (σ h)) (fun h => v (σ h)) = mean w v := by
  unfold mean
  rw [Equiv.sum_comp σ w, Equiv.sum_comp σ fun h => w h * v h]

lemma cov_perm (σ : Equiv.Perm ι) (w u v : ι → ℝ) :
    cov (fun h => w (σ h)) (fun h => u (σ h)) (fun h => v (σ h)) = cov w u v := by
  unfold cov
  simp only [mean_perm]
  rw [Equiv.sum_comp σ w, Equiv.sum_comp σ fun h => w h * ((u h - mean w u) * (v h - mean w v))]

lemma tValue_perm (σ : Equiv.Perm ι) (w c v : ι → ℝ) :
    tValue (fun h => w (σ h)) (fun h => c (σ h)) (fun h => v (σ h)) = tValue w c v := by
  unfold tValue slope
  simp only [mean_perm, cov_perm]
  rw [Equiv.sum_comp σ fun h => w h * (c h - mean w c) ^ 2, Equiv.sum_comp σ fun h =>
    w h * (v h - mean w v - cov w c v / cov w c c * (c h - mean w c)) ^ 2]

lemma effect_perm {s : (ι → ℝ × ℝ) → ℝ} (hs : ∀ y (σ : Equiv.Perm ι), s (fun h => y (σ h)) = s y)
    (σ : Equiv.Perm ι) (y : ι → ℝ × ℝ) (c : ι → ℝ) :
    effect s (fun h => y (σ h)) (fun h => c (σ h)) = effect s y c := by
  have : weight s (fun h => y (σ h)) = fun h => weight s y (σ h) := by
    funext h; rw [weight, weight, hs]
  rw [effect, this]
  exact tValue_perm σ (weight s y) c fun h => (y h).1

lemma measurable_mean {𝒳 : Type*} [MeasurableSpace 𝒳] {w v : 𝒳 → ι → ℝ} (hw : Measurable w)
    (hv : Measurable v) : Measurable fun x => mean (w x) (v x) := by
  unfold mean; fun_prop

lemma measurable_cov {𝒳 : Type*} [MeasurableSpace 𝒳] {w u v : 𝒳 → ι → ℝ} (hw : Measurable w)
    (hu : Measurable u) (hv : Measurable v) : Measurable fun x => cov (w x) (u x) (v x) := by
  have h1 := measurable_mean hw hu
  have h2 := measurable_mean hw hv
  unfold cov; fun_prop

lemma measurable_effect {s : (ι → ℝ × ℝ) → ℝ} (hs : Measurable s) :
    Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => effect s x.1 x.2 := by
  have hw : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => weight s x.1 := by
    refine Measurable.of_eval fun h => ?_
    unfold weight; fun_prop
  have hv : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => fun h => (x.1 h).1 := by fun_prop
  have h1 := measurable_mean hw hv
  have h2 := measurable_mean hw (measurable_snd (α := ι → ℝ × ℝ) (β := ι → ℝ))
  have h3 := measurable_cov hw (measurable_snd (α := ι → ℝ × ℝ) (β := ι → ℝ)) hv
  have h4 := measurable_cov hw (measurable_snd (α := ι → ℝ × ℝ) (β := ι → ℝ)) measurable_snd
  unfold effect tValue slope
  fun_prop

/-- **Theorem 10, several parameters.** `Y` are the values of the compositions with their errors, `C` the
parameters, and `π` the drawn permutations. The program compares each `|t|` with the largest `|t|` of all
parameters after each permutation (`‖·‖` is the largest absolute value).

`N` is a set of parameters. Condition `noRelation`: a permutation of the values, each with its error,
between the compositions does not change their joint distribution with the parameters of `N`. Then the
probability that the program declares an effect of any parameter of `N` is at most `α`, whatever the other
parameters do.

With `N` = all parameters this is the case without any effect. In general the condition is not met by a
parameter that has no effect of its own but is correlated with one that has an effect (Theorem 18). It is
not met either if the compositions of one grade have similar values for a reason that is not among the
parameters, because the parameters differ between the grades. Theorem 22 covers this case. The text uses the
test of this theorem as a description only. -/
theorem familyError [DecidableEq ι] [Fintype K] {B : ℕ} {Y : Ω → ι → ℝ × ℝ} {C : Ω → ι → K → ℝ}
    {π : Ω → Fin B → Equiv.Perm ι} {s : (ι → ℝ × ℝ) → ℝ} {N : Finset K} (hY : Measurable Y)
    (hC : Measurable C) (hs : Measurable s)
    (symmetric : ∀ y (σ : Equiv.Perm ι), s (fun h => y (σ h)) = s y)
    (noRelation : ∀ σ : Equiv.Perm ι,
      P.map (fun ω => (fun h => Y ω (σ h), fun h (k : N) => C ω h k)) =
        P.map fun ω => (Y ω, fun h (k : N) => C ω h k))
    (draws : DrawnAtRandom P (fun ω => (Y ω, C ω)) π) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | ∃ k ∈ N, pValue |effect s (Y ω) fun h => C ω h k|
      (fun b => ‖fun j => effect s (Y ω) fun h => C ω (π ω b h) j‖) ≤ α} ≤ α := by
  classical
  let T : (ι → ℝ × ℝ) × (ι → N → ℝ) → ℝ := fun x => ‖fun k => effect s x.1 fun h => x.2 h k‖
  let act : Equiv.Perm ι → (ι → ℝ × ℝ) × (ι → N → ℝ) → (ι → ℝ × ℝ) × (ι → N → ℝ) :=
    fun σ x => (fun h => x.1 (σ⁻¹ h), x.2)
  let X : Ω → (ι → ℝ × ℝ) × (ι → N → ℝ) := fun ω => (Y ω, fun h k => C ω h k)
  have mX : Measurable X := by fun_prop
  have mT : Measurable T := by
    refine measurable_norm.comp (Measurable.of_eval fun k => ?_)
    exact (measurable_effect hs).comp (f := fun x : (ι → ℝ × ℝ) × (ι → N → ℝ) =>
      (x.1, fun h => x.2 h k)) (by fun_prop)
  have mact : ∀ σ, Measurable (act σ) := fun σ => by fun_prop
  have move : ∀ ω b, T (act (π ω b) (X ω)) =
      ‖fun k : N => effect s (Y ω) fun h => C ω (π ω b h) k‖ := fun ω b => by
    change ‖fun k : N => effect s (fun h => Y ω ((π ω b)⁻¹ h)) fun h => C ω h k‖ = _
    congr 1
    funext k
    rw [← effect_perm symmetric (π ω b)]
    simp
  have test := permutationTest P (X := X) (π := π) (act := act) (T := T) mX mT mact
    (fun g h x => rfl) (fun σ => noRelation σ⁻¹)
    (draws.part P (f := fun x => (x.1, fun h (k : N) => x.2 h k)) (by fun_prop)) hα
  refine (measureReal_mono ?_).trans test
  rintro ω ⟨k, hk, h⟩
  refine (pValue_mono ?_ fun b => ?_).trans h
  · exact norm_le_pi_norm (fun k : N => effect s (Y ω) fun h => C ω h k) ⟨k, hk⟩
  · rw [move]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      norm_le_pi_norm (fun j : K => effect s (Y ω) fun h => C ω (π ω b h) j) j

end Regression

/-! ## Permutations within the grades

`g h` is the grade of the composition `h`. The program centres the values and the parameters on the
weighted mean of the grade, and it permutes the parameters only between compositions of one grade. -/

section Grades
variable {ι J K : Type*} [Fintype ι] [DecidableEq J]

/-- The permutations that leave every composition in its grade. -/
def keeping (g : ι → J) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∀ h, g (σ h) = g h}
  mul_mem' := fun {a b} ha hb h => (ha (b h)).trans (hb h)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha h => by simpa using (ha (a⁻¹ h)).symm

instance (g : ι → J) : DecidablePred (· ∈ keeping g) := fun σ =>
  decidable_of_iff (∀ h, g (σ h) = g h) Iff.rfl

/-- Departure from the weighted mean of the grade (`centre`). -/
noncomputable def inGrade (g : ι → J) (w v : ι → ℝ) (h : ι) : ℝ :=
  v h - (∑ i, if g i = g h then w i * v i else 0) / ∑ i, if g i = g h then w i else 0

/-- Slope within the grades. -/
noncomputable def slopeWithin (g : ι → J) (w c v : ι → ℝ) : ℝ :=
  (∑ h, w h * inGrade g w c h * inGrade g w v h) / ∑ h, w h * inGrade g w c h ^ 2

/-- t value of this slope, as in `tvalues` with the grades. Each grade and the slope take one degree of
freedom. -/
noncomputable def tWithin (g : ι → J) (w c v : ι → ℝ) : ℝ :=
  slopeWithin g w c v / √((∑ h, w h * (inGrade g w v h - slopeWithin g w c v * inGrade g w c h) ^ 2) /
    (Fintype.card ι - (Finset.univ.image g).card - 1) / ∑ h, w h * inGrade g w c h ^ 2)

/-- t value within the grades from the values, their errors and one parameter. -/
noncomputable def effectWithin (g : ι → J) (s : (ι → ℝ × ℝ) → ℝ) (y : ι → ℝ × ℝ) (c : ι → ℝ) : ℝ :=
  tWithin g (weight s y) c fun h => (y h).1

lemma inGrade_perm {g : ι → J} {σ : Equiv.Perm ι} (hσ : σ ∈ keeping g) (w v : ι → ℝ) (h : ι) :
    inGrade g (fun h => w (σ h)) (fun h => v (σ h)) h = inGrade g w v (σ h) := by
  have hg : ∀ i, g (σ i) = g i := hσ
  unfold inGrade
  rw [← Equiv.sum_comp σ fun i => if g i = g (σ h) then w i * v i else 0,
    ← Equiv.sum_comp σ fun i => if g i = g (σ h) then w i else 0]
  simp only [hg]

lemma slopeWithin_perm {g : ι → J} {σ : Equiv.Perm ι} (hσ : σ ∈ keeping g) (w c v : ι → ℝ) :
    slopeWithin g (fun h => w (σ h)) (fun h => c (σ h)) (fun h => v (σ h)) = slopeWithin g w c v := by
  unfold slopeWithin
  simp only [inGrade_perm hσ]
  rw [Equiv.sum_comp σ fun h => w h * inGrade g w c h * inGrade g w v h,
    Equiv.sum_comp σ fun h => w h * inGrade g w c h ^ 2]

lemma tWithin_perm {g : ι → J} {σ : Equiv.Perm ι} (hσ : σ ∈ keeping g) (w c v : ι → ℝ) :
    tWithin g (fun h => w (σ h)) (fun h => c (σ h)) (fun h => v (σ h)) = tWithin g w c v := by
  unfold tWithin
  simp only [slopeWithin_perm hσ, inGrade_perm hσ]
  rw [Equiv.sum_comp σ fun h => w h * inGrade g w c h ^ 2, Equiv.sum_comp σ fun h =>
    w h * (inGrade g w v h - slopeWithin g w c v * inGrade g w c h) ^ 2]

lemma effectWithin_perm {g : ι → J} {s : (ι → ℝ × ℝ) → ℝ}
    (hs : ∀ y, ∀ σ ∈ keeping g, s (fun h => y (σ h)) = s y) {σ : Equiv.Perm ι} (hσ : σ ∈ keeping g)
    (y : ι → ℝ × ℝ) (c : ι → ℝ) :
    effectWithin g s (fun h => y (σ h)) (fun h => c (σ h)) = effectWithin g s y c := by
  have : weight s (fun h => y (σ h)) = fun h => weight s y (σ h) := by
    funext h; rw [weight, weight, hs y σ hσ]
  rw [effectWithin, this]
  exact tWithin_perm hσ (weight s y) c fun h => (y h).1

lemma measurable_inGrade {𝒳 : Type*} [MeasurableSpace 𝒳] {g : ι → J} {w v : 𝒳 → ι → ℝ}
    (hw : Measurable w) (hv : Measurable v) (h : ι) :
    Measurable fun x => inGrade g (w x) (v x) h := by
  have h1 : Measurable fun x => ∑ i, if g i = g h then w x i * v x i else 0 :=
    Finset.measurable_fun_sum _ fun i _ => by split_ifs <;> fun_prop
  have h2 : Measurable fun x => ∑ i, if g i = g h then w x i else 0 :=
    Finset.measurable_fun_sum _ fun i _ => by split_ifs <;> fun_prop
  unfold inGrade; fun_prop

lemma measurable_effectWithin {g : ι → J} {s : (ι → ℝ × ℝ) → ℝ} (hs : Measurable s) :
    Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => effectWithin g s x.1 x.2 := by
  have hw : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => weight s x.1 := by
    refine Measurable.of_eval fun h => ?_
    unfold weight; fun_prop
  have hv : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => fun h => (x.1 h).1 := by fun_prop
  have h1 := measurable_inGrade (g := g) hw hv
  have h2 := measurable_inGrade (g := g) hw (measurable_snd (α := ι → ℝ × ℝ) (β := ι → ℝ))
  have hw' : ∀ h, Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) => weight s x.1 h := fun h =>
    (measurable_pi_apply h).comp hw
  have h3 : Measurable fun x : (ι → ℝ × ℝ) × (ι → ℝ) =>
      slopeWithin g (weight s x.1) x.2 fun h => (x.1 h).1 :=
    (Finset.measurable_fun_sum _ fun h _ => ((hw' h).mul (h2 h)).mul (h1 h)).div
      (Finset.measurable_fun_sum _ fun h _ => (hw' h).mul ((h2 h).pow_const 2))
  exact h3.div (Real.continuous_sqrt.measurable.comp
    (((Finset.measurable_fun_sum _ fun h _ => (hw' h).mul
      (((h1 h).sub (h3.mul (h2 h))).pow_const 2)).div_const _).div
      (Finset.measurable_fun_sum _ fun h _ => (hw' h).mul ((h2 h).pow_const 2))))

/-- **Theorem 22, effects within the grades.** `D` are the tests of the compositions, `C` the parameters
and `π` the drawn permutations, each of which leaves every composition in its grade. `E` is the estimate:
it turns the tests of all compositions into a value with its error for each of them. The estimates may
depend on all compositions, because they share the common curve, but not on the order in which the
compositions are numbered (condition `estimate`).

`N` is a set of parameters. Condition `noRelation`: if the tests are exchanged between compositions of one
grade, their joint distribution with the parameters of `N` does not change. The grades themselves may
differ in any way. Then the probability that the program declares an effect of any parameter of `N` is at
most `α`, for every number of draws. Theorem 10 has the same statement for one grade only.

A declared parameter is therefore related with the values within the grades, or the compositions of a
grade fall into groups that differ for a reason that is not among the parameters. It need not be the cause
(Theorem 18). -/
theorem withinGrades [DecidableEq ι] [Fintype K] {𝒟 : Type*} [MeasurableSpace 𝒟] {B : ℕ}
    {D : Ω → ι → 𝒟} {C : Ω → ι → K → ℝ} {g : ι → J} {π : Ω → Fin B → keeping g}
    {E : (ι → 𝒟) → ι → ℝ × ℝ} {s : (ι → ℝ × ℝ) → ℝ} {N : Finset K} (hD : Measurable D)
    (hC : Measurable C) (hE : Measurable E) (hs : Measurable s)
    (estimate : ∀ d, ∀ σ ∈ keeping g, E (fun h => d (σ h)) = fun h => E d (σ h))
    (symmetric : ∀ y, ∀ σ ∈ keeping g, s (fun h => y (σ h)) = s y)
    (noRelation : ∀ σ ∈ keeping g,
      P.map (fun ω => (fun h => D ω (σ h), fun h (k : N) => C ω h k)) =
        P.map fun ω => (D ω, fun h (k : N) => C ω h k))
    (draws : DrawnAtRandom P (fun ω => (D ω, C ω)) π) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | ∃ k ∈ N, pValue |effectWithin g s (E (D ω)) fun h => C ω h k|
      (fun b => ‖fun j => effectWithin g s (E (D ω)) fun h => C ω ((π ω b).val h) j‖) ≤ α} ≤ α := by
  classical
  let T : (ι → 𝒟) × (ι → N → ℝ) → ℝ := fun x => ‖fun k => effectWithin g s (E x.1) fun h => x.2 h k‖
  let act : keeping g → (ι → 𝒟) × (ι → N → ℝ) → (ι → 𝒟) × (ι → N → ℝ) :=
    fun σ x => (fun h => x.1 (σ.val⁻¹ h), x.2)
  let X : Ω → (ι → 𝒟) × (ι → N → ℝ) := fun ω => (D ω, fun h k => C ω h k)
  have mX : Measurable X := by fun_prop
  have mT : Measurable T := by
    refine measurable_norm.comp (Measurable.of_eval fun k => ?_)
    exact (measurable_effectWithin hs).comp (f := fun x : (ι → 𝒟) × (ι → N → ℝ) =>
      (E x.1, fun h => x.2 h k)) (by fun_prop)
  have mact : ∀ σ, Measurable (act σ) := fun σ => by fun_prop
  have move : ∀ ω b, T (act (π ω b) (X ω)) =
      ‖fun k : N => effectWithin g s (E (D ω)) fun h => C ω ((π ω b).val h) k‖ := fun ω b => by
    change ‖fun k : N => effectWithin g s (E fun h => D ω ((π ω b).val⁻¹ h)) fun h => C ω h k‖ = _
    congr 1
    funext k
    rw [estimate _ _ (inv_mem (π ω b).property), ← effectWithin_perm symmetric (π ω b).property]
    simp
  have test := permutationTest P (X := X) (π := π) (act := act) (T := T) mX mT mact
    (fun _ _ _ => rfl) (fun σ => noRelation σ.val⁻¹ (inv_mem σ.property))
    (draws.part P (f := fun x => (x.1, fun h (k : N) => x.2 h k)) (by fun_prop)) hα
  refine (measureReal_mono ?_).trans test
  rintro ω ⟨k, hk, h⟩
  refine (pValue_mono ?_ fun b => ?_).trans h
  · exact norm_le_pi_norm (fun k : N => effectWithin g s (E (D ω)) fun h => C ω h k) ⟨k, hk⟩
  · rw [move]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      norm_le_pi_norm (fun j : K => effectWithin g s (E (D ω)) fun h => C ω ((π ω b).val h) j) j

end Grades

/-- **Theorem 11, every variant and the further criterion.** An effect that has to be declared in every
variant, and has to reduce the error of prediction by 5 % as well, is not declared more often than in the
planned evaluation alone. -/
theorem everyVariant {V K : Type*} {declared : V → K → Ω → Prop} {gain : V → K → Ω → ℝ}
    {N : Finset K} {planned : V} {α : ℝ} (h : P.real {ω | ∃ k ∈ N, declared planned k ω} ≤ α) :
    P.real {ω | ∃ k ∈ N, ∀ v, declared v k ω ∧ 0.05 ≤ gain v k ω} ≤ α :=
  (measureReal_mono (by rintro ω ⟨k, hk, hv⟩; exact ⟨k, hk, (hv planned).1⟩)).trans h

omit [IsProbabilityMeasure P] in
/-- **Theorem 11, several families.** The level `α` holds for one group and one quantity. For several of
them the probability of any false declaration is at most the sum. -/
theorem severalFamilies {F : Type*} [Fintype F] {E : F → Set Ω} {α : ℝ}
    (h : ∀ f, P.real (E f) ≤ α) : P.real (⋃ f, E f) ≤ Fintype.card F * α := by
  refine (measureReal_iUnion_fintype_le E).trans ?_
  simpa using Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => h f

/-! ## The simulated limit of the likelihood ratio -/

/-- Values of independent data with the same distribution can be exchanged. -/
lemma independentExchange {𝒴 : Type*} [MeasurableSpace 𝒴] {B : ℕ} {Y : Fin (B + 1) → Ω → 𝒴}
    {f : 𝒴 → ℝ} (hY : ∀ i, Measurable (Y i)) (hf : Measurable f) (independent : iIndepFun Y P)
    (sameLaw : ∀ i, P.map (Y i) = P.map (Y 0)) (σ : Equiv.Perm (Fin (B + 1))) :
    P.map (fun ω i => f (Y (σ i) ω)) = P.map fun ω i => f (Y i ω) := by
  have mf : Measurable fun (y : Fin (B + 1) → 𝒴) i => f (y i) := by fun_prop
  have h1 : P.map (fun ω i => Y (σ i) ω) = P.map fun ω i => Y i ω := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hY i).aemeasurable).1 independent,
      (iIndepFun_iff_map_fun_eq_pi_map fun i => (hY (σ i)).aemeasurable).1
        (independent.precomp σ.injective)]
    congr 1
    funext i
    rw [sameLaw, sameLaw i]
  have h2 := congrArg (Measure.map fun (y : Fin (B + 1) → 𝒴) i => f (y i)) h1
  rwa [Measure.map_map mf (Measurable.of_eval fun i => hY (σ i)),
    Measure.map_map mf (Measurable.of_eval fun i => hY i)] at h2

/-- **Theorem 12, simulated limit.** `Y 0` are the observed data and `Y 1` to `Y B` the simulated data.
All are independent and have the same distribution. At least `m` of the `B` simulated ratios are not above
the limit. Then the observed ratio exceeds the limit with a probability of at most
`(B - m + 1) / (B + 1)`. The program takes the fifth largest of 499 values, which has `m = 495`. The bound
is 5/500 = 1 %. The 99 % quantile of 200 values, which was used before, has `m = 198` and the bound
3/201 = 1.5 %. -/
theorem simulatedLimit {𝒴 : Type*} [MeasurableSpace 𝒴] {B m : ℕ} {Y : Fin (B + 1) → Ω → 𝒴}
    {ratio : 𝒴 → ℝ} {limit : Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hr : Measurable ratio)
    (independent : iIndepFun Y P) (sameLaw : ∀ i, P.map (Y i) = P.map (Y 0)) (hm : m ≤ B)
    (below : ∀ ω, m ≤ (Finset.univ.filter fun b : Fin B => ratio (Y b.succ ω) ≤ limit ω).card) :
    P.real {ω | limit ω < ratio (Y 0 ω)} ≤ (B - m + 1) / (B + 1) := by
  have hm' : (m : ℝ) ≤ B := by exact_mod_cast hm
  have test := rankTest P (T := fun i ω => ratio (Y i ω)) (fun i => hr.comp (hY i))
    (independentExchange P hY hr independent sameLaw)
    (α := (B - m + 1) / (B + 1)) (by have := sub_nonneg.2 hm'; positivity)
  refine (measureReal_mono fun ω hω => ?_).trans test
  change pValue _ _ ≤ _
  unfold pValue
  gcongr
  have split : (Finset.univ.filter fun b : Fin B => ratio (Y b.succ ω) ≤ limit ω).card +
      (Finset.univ.filter fun b : Fin B => ratio (Y 0 ω) ≤ ratio (Y b.succ ω)).card ≤ B := by
    rw [← Finset.card_union_of_disjoint]
    · simpa using Finset.card_le_univ (α := Fin B) _
    · refine Finset.disjoint_left.2 fun b h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have : limit ω < ratio (Y 0 ω) := hω
      linarith
  have h1 := below ω
  have h2 : (Finset.univ.filter fun b : Fin B => ratio (Y 0 ω) ≤ ratio (Y b.succ ω)).card + m
      ≤ B := by omega
  have h3 : ((Finset.univ.filter fun b : Fin B => ratio (Y 0 ω) ≤ ratio (Y b.succ ω)).card : ℝ) + m
      ≤ B := by exact_mod_cast h2
  linarith

/-- Logarithms of the lives of all tests if one strength and one activation energy for each heat are
sufficient (`d = 0`, Theorem 3). `F z` is the common curve at the temperature variable `z`. `r` contains
the strengths of the heats, their activation energies and the scatter of the tests. -/
def lives {I H : Type*} (F : ℝ → ℝ → ℝ) (heat : I → H) (x z : I → ℝ)
    (r : (H → ℝ) × (H → ℝ) × (I → ℝ)) (i : I) : ℝ :=
  lnLife (F (z i)) (r.2.1 (heat i) * z i) (r.1 (heat i)) 0 (x i) + r.2.2 i

/-- **Theorem 13, one strength is sufficient.** The strengths, the activation energies and the scatter of
the observed tests, `R 0`, have the distribution from which the simulated ones, `R 1` to `R B`, are
drawn, and all are independent. Then the ratio of the observed data exceeds the limit with a probability
of at most `(B - m + 1) / (B + 1)`. A ratio above the limit is therefore improbable if one strength and one
activation energy for each heat, the common curve `F` and the assumed distributions are all correct. It
does not show which of these is wrong. -/
theorem oneStrength {I H : Type*} {B m : ℕ} {F : ℝ → ℝ → ℝ} {heat : I → H} {x z : I → ℝ}
    {R : Fin (B + 1) → Ω → (H → ℝ) × (H → ℝ) × (I → ℝ)} {ratio : (I → ℝ) → ℝ} {limit : Ω → ℝ}
    (hF : ∀ z, Measurable (F z)) (hR : ∀ i, Measurable (R i)) (hr : Measurable ratio)
    (independent : iIndepFun R P) (sameLaw : ∀ i, P.map (R i) = P.map (R 0)) (hm : m ≤ B)
    (below : ∀ ω, m ≤ (Finset.univ.filter fun b : Fin B =>
      ratio (lives F heat x z (R b.succ ω)) ≤ limit ω).card) :
    P.real {ω | limit ω < ratio (lives F heat x z (R 0 ω))} ≤ (B - m + 1) / (B + 1) := by
  have ml : Measurable (lives F heat x z) := Measurable.of_eval fun i => by
    unfold lives lnLife
    have := hF (z i)
    fun_prop
  refine simulatedLimit P (Y := fun i ω => lives F heat x z (R i ω)) (fun i => ml.comp (hR i)) hr
    (independent.comp _ fun _ => ml) (fun i => ?_) hm below
  have h := congrArg (Measure.map (lives F heat x z)) (sameLaw i)
  rwa [Measure.map_map ml (hR i), Measure.map_map ml (hR 0)] at h

/-- Logarithms of the lives of all tests if the heats have no exponent of their own. `F z` is the common
curve at the temperature variable `z`. `r` contains the factors on time of the heats, their strengths,
their activation energies and the scatter of the tests. -/
def livesEqual {I H : Type*} (F : ℝ → ℝ → ℝ) (heat : I → H) (x z : I → ℝ)
    (r : (H → ℝ) × (H → ℝ) × (H → ℝ) × (I → ℝ)) (i : I) : ℝ :=
  lnLife (F (z i)) (r.1 (heat i) + r.2.2.1 (heat i) * z i) (r.2.1 (heat i)) 0 (x i) + r.2.2.2 i

/-- **Theorem 25, no exponent of its own.** The factors on time, the strengths, the activation energies
and the scatter of the observed tests, `R 0`, have the joint distribution from which the simulated
ones, `R 1` to `R B`, are drawn, and the `B + 1` sets are independent of each other. Within a set nothing
is assumed: the constants of a heat can be correlated in any way, and one of them can be zero in all
heats. Then the ratio of the observed data exceeds the limit with a probability of at most
`(B - m + 1) / (B + 1)`. Theorem 13 is the case without a factor on time. A ratio above the limit does not
show which of the conditions is wrong: the description, the curve `F` or the distributions. -/
theorem equalExponents {I H : Type*} {B m : ℕ} {F : ℝ → ℝ → ℝ} {heat : I → H} {x z : I → ℝ}
    {R : Fin (B + 1) → Ω → (H → ℝ) × (H → ℝ) × (H → ℝ) × (I → ℝ)} {ratio : (I → ℝ) → ℝ}
    {limit : Ω → ℝ} (hF : ∀ z, Measurable (F z)) (hR : ∀ i, Measurable (R i)) (hr : Measurable ratio)
    (independent : iIndepFun R P) (sameLaw : ∀ i, P.map (R i) = P.map (R 0)) (hm : m ≤ B)
    (below : ∀ ω, m ≤ (Finset.univ.filter fun b : Fin B =>
      ratio (livesEqual F heat x z (R b.succ ω)) ≤ limit ω).card) :
    P.real {ω | limit ω < ratio (livesEqual F heat x z (R 0 ω))} ≤ (B - m + 1) / (B + 1) := by
  have ml : Measurable (livesEqual F heat x z) := Measurable.of_eval fun i => by
    unfold livesEqual lnLife
    have := hF (z i)
    fun_prop
  refine simulatedLimit P (Y := fun i ω => livesEqual F heat x z (R i ω)) (fun i => ml.comp (hR i))
    hr (independent.comp _ fun _ => ml) (fun i => ?_) hm below
  have h := congrArg (Measure.map (livesEqual F heat x z)) (sameLaw i)
  rwa [Measure.map_map ml (hR i), Measure.map_map ml (hR 0)] at h

/-! ## Exact test of one strength

The test needs no distribution of the strengths and of the other constants of the heats, and no
estimated constant. It compares sums of squares that remain after a fit. Two heats are fitted at a time,
so that the search for the smallest sum of squares has one unknown only. -/

section Exact
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Sum of squares that remains after the best fit of `y` with a function of the space `L`: the square of
the smallest distance. -/
noncomputable def rest (L : Submodule ℝ V) (y : V) : ℝ := Metric.infDist y L ^ 2

lemma rest_nonneg (L : Submodule ℝ V) (y : V) : 0 ≤ rest L y := sq_nonneg _

lemma rest_mono {L L' : Submodule ℝ V} (h : L ≤ L') (y : V) : rest L' y ≤ rest L y := by
  unfold rest
  have := Metric.infDist_le_infDist_of_subset (x := y) (s := (L : Set V)) (t := (L' : Set V)) h
    L.nonempty
  have h0 := Metric.infDist_nonneg (x := y) (s := (L' : Set V))
  gcongr

open Pointwise in
/-- What a fit with `L` leaves of a function of `L` with scatter is what it leaves of the scatter. -/
lemma rest_scatter {L : Submodule ℝ V} {μ : V} (hμ : μ ∈ L) {s : ℝ} (hs : s ≠ 0) (e : V) :
    rest L (μ + s • e) = s ^ 2 * rest L e := by
  have h1 : Metric.infDist (μ + s • e) (L : Set V) = Metric.infDist (s • e) (L : Set V) := by
    have iso : Isometry fun v : V => μ + v := isometry_add_left μ
    have h := Metric.infDist_image iso (x := s • e) (t := (L : Set V))
    have im : (fun v : V => μ + v) '' (L : Set V) = L := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩; exact L.add_mem hμ hu
      · intro hv; exact ⟨v - μ, L.sub_mem hv hμ, by simp⟩
    rwa [im] at h
  have h2 : Metric.infDist (s • e) (L : Set V) = ‖s‖ * Metric.infDist e (L : Set V) := by
    have h := infDist_smul₀ s (L : Set V) e
    have im : s • (L : Set V) = L := by
      ext v
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs]
      exact ⟨fun h => by simpa [smul_smul, hs] using L.smul_mem s h, fun h => L.smul_mem _ h⟩
    rwa [im] at h
  unfold rest
  rw [h1, h2, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The ratio of the test: a weighted sum over the parts `r j`, divided by what `W` leaves of all. -/
noncomputable def partsRatio {J : Type*} (parts : Finset J) (w : J → ℝ) (r : J → V →L[ℝ] V)
    (C : J → Submodule ℝ V) (W : Submodule ℝ V) (e : V) : ℝ :=
  (∑ j ∈ parts, w j * rest (C j) (r j e)) / rest W e

lemma measurable_partsRatio [MeasurableSpace V] [BorelSpace V] {J : Type*} (parts : Finset J)
    (w : J → ℝ) (r : J → V →L[ℝ] V) (C : J → Submodule ℝ V) (W : Submodule ℝ V) :
    Measurable (partsRatio parts w r C W) := by
  have mr : ∀ L : Submodule ℝ V, Measurable (rest L) := fun L =>
    ((Metric.continuous_infDist_pt (L : Set V)).pow 2).measurable
  exact (Finset.measurable_fun_sum _ fun j _ =>
    ((mr (C j)).comp (r j).continuous.measurable).const_mul (w j)).div (mr W)

/-- **Theorem 23, test with bounds.** The observed values `y` are a function `μ` with scatter `s ε₀`.
`ε₁` to `ε_B` are drawn by the program from the distribution of `ε₀`. `r j` selects a part `j` of the
values, with the weight `w j ≥ 0`. For each part `μ` is a function of one of the spaces `L j m`. Nothing
else is assumed on the function, on `m` or on `s`. `C j` is contained in every `L j m`, and `W` contains
`μ`. `found j` is not above what any `L j m` leaves of the part, as the smallest value over all `m` is.

Then the p value from the ratio `∑ w found / rest W` of the data and the ratios `∑ w rest C / rest W` of
the drawn scatter is at most `α` with a probability of at most `α`, for every number of draws. The parts
may overlap. -/
theorem testWithBounds [MeasurableSpace V] [BorelSpace V] {J M : Type*} {parts : Finset J} {B : ℕ}
    {w : J → ℝ} {r : J → V →L[ℝ] V} {L : J → M → Submodule ℝ V} {C : J → Submodule ℝ V}
    {W : Submodule ℝ V} {ε : Fin (B + 1) → Ω → V} {y : Ω → V} {found : Ω → J → ℝ}
    (hw : ∀ j ∈ parts, 0 ≤ w j) (hε : ∀ i, Measurable (ε i)) (independent : iIndepFun ε P)
    (sameLaw : ∀ i, P.map (ε i) = P.map (ε 0)) (hC : ∀ j ∈ parts, ∀ m, C j ≤ L j m)
    (null : ∀ ω, ∃ μ ∈ W, ∃ s : ℝ, s ≠ 0 ∧ y ω = μ + s • ε 0 ω ∧ ∀ j ∈ parts, ∃ m, r j μ ∈ L j m)
    (smallest : ∀ ω, ∀ j ∈ parts, ∀ m, found ω j ≤ rest (L j m) (r j (y ω))) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | pValue ((∑ j ∈ parts, w j * found ω j) / rest W (y ω))
      (fun b => partsRatio parts w r C W (ε b.succ ω)) ≤ α} ≤ α := by
  have test := rankTest P (T := fun i ω => partsRatio parts w r C W (ε i ω))
    (fun i => (measurable_partsRatio parts w r C W).comp (hε i))
    (independentExchange P hε (measurable_partsRatio parts w r C W) independent sameLaw) hα
  refine (measureReal_mono fun ω hω => ?_).trans test
  refine (pValue_mono ?_ fun b => le_rfl).trans hω
  obtain ⟨μ, hμ, s, hs, hy, hL⟩ := null ω
  have h1 : ∑ j ∈ parts, w j * found ω j ≤
      s ^ 2 * ∑ j ∈ parts, w j * rest (C j) (r j (ε 0 ω)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨m, hm⟩ := hL j hj
    have h := smallest ω j hj m
    rw [hy, map_add, map_smul, rest_scatter hm hs] at h
    have h3 := h.trans (mul_le_mul_of_nonneg_left (rest_mono (hC j hj m) _) (sq_nonneg s))
    exact (mul_le_mul_of_nonneg_left h3 (hw j hj)).trans_eq (mul_left_comm _ _ _)
  have h2 : rest W (y ω) = s ^ 2 * rest W (ε 0 ω) := by rw [hy, rest_scatter hμ hs]
  have h3 : partsRatio parts w r C W (ε 0 ω) = (s ^ 2 * ∑ j ∈ parts, w j * rest (C j) (r j (ε 0 ω))) /
      (s ^ 2 * rest W (ε 0 ω)) :=
    (mul_div_mul_left (∑ j ∈ parts, w j * rest (C j) (r j (ε 0 ω))) (rest W (ε 0 ω))
      (pow_ne_zero 2 hs)).symm
  rw [h2, h3]
  exact div_le_div_of_nonneg_right h1 (mul_nonneg (sq_nonneg s) (rest_nonneg W _))

/-! The spaces of the program. `i` runs over the tests, `s i` is the heat of test `i`, or the heat and
the temperature together. `x` is ln stress and `z` the temperature variable. A pair `(a, b)` stands for
the term `x ^ a * z ^ b`. -/

variable {I S : Type*}

/-- Terms with a constant for each heat. -/
def own [DecidableEq S] (s : I → S) (x z : I → ℝ) (terms : Finset (ℕ × ℕ)) :
    Submodule ℝ (EuclideanSpace ℝ I) :=
  Submodule.span ℝ {f | ∃ k, ∃ p ∈ terms,
    f = WithLp.toLp 2 fun i => if s i = k then x i ^ p.1 * z i ^ p.2 else 0}

/-- The tests of the two heats of a pair. The values of all other tests are replaced by zero. -/
noncomputable def select [DecidableEq S] [Fintype I] (s : I → S) (j : S × S) :
    EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun i => if s i = j.1 ∨ s i = j.2 then y i else 0
      map_add' := fun y y' => by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c y => by ext i; simp }

/-- One curve for the two heats of a pair, where the ln strength of the second heat is higher by `δ`, and
the terms `single` with constants of each of the two heats. -/
def together [DecidableEq S] (s : I → S) (x z : I → ℝ) (curve single : Finset (ℕ × ℕ)) (j : S × S)
    (δ : ℝ) : Submodule ℝ (EuclideanSpace ℝ I) :=
  Submodule.span ℝ {f | ∃ p ∈ curve, f = WithLp.toLp 2 fun i => if s i = j.1 ∨ s i = j.2 then
      (x i - if s i = j.1 then 0 else δ) ^ p.1 * z i ^ p.2 else 0} ⊔
    Submodule.span ℝ {f | ∃ k, (k = j.1 ∨ k = j.2) ∧ ∃ p ∈ single,
      f = WithLp.toLp 2 fun i => if s i = k then x i ^ p.1 * z i ^ p.2 else 0}

/-- The part of `together` that does not depend on `δ` and serves for the limit: the terms of the curve
without the stress, and the terms with constants of each heat. -/
def leastOf [DecidableEq S] (s : I → S) (x z : I → ℝ) (curve single : Finset (ℕ × ℕ)) (j : S × S) :
    Submodule ℝ (EuclideanSpace ℝ I) :=
  together s x z (curve.filter fun p => p.1 = 0) single j 0

lemma leastOf_le [DecidableEq S] {s : I → S} {x z : I → ℝ} {curve single : Finset (ℕ × ℕ)}
    {j : S × S} (δ : ℝ) : leastOf s x z curve single j ≤ together s x z curve single j δ := by
  refine sup_le_sup_right (Submodule.span_mono ?_) _
  rintro f ⟨p, hp, rfl⟩
  obtain ⟨hp, h0⟩ := Finset.mem_filter.1 hp
  exact ⟨p, hp, by simp [h0]⟩

/-- A polynomial of the reduced stress is, for one heat, a polynomial of the stress with constants of
this heat. -/
lemma reduced_mem_own [DecidableEq S] [Finite S] {s : I → S} {x z : I → ℝ} {terms : Finset (ℕ × ℕ)}
    (lower : ∀ p ∈ terms, ∀ a ≤ p.1, (a, p.2) ∈ terms) (γ : S → ℕ × ℕ → ℝ) (m : S → ℝ) :
    (WithLp.toLp 2 fun i => ∑ p ∈ terms, γ (s i) p * ((x i - m (s i)) ^ p.1 * z i ^ p.2) :
      EuclideanSpace ℝ I) ∈ own s x z terms := by
  have := Fintype.ofFinite S
  have h : (WithLp.toLp 2 fun i => ∑ p ∈ terms, γ (s i) p * ((x i - m (s i)) ^ p.1 * z i ^ p.2) :
      EuclideanSpace ℝ I) = ∑ k, ∑ p ∈ terms, ∑ a ∈ Finset.range (p.1 + 1),
        (γ k p * ((-m k) ^ (p.1 - a) * (p.1.choose a : ℝ))) •
        (WithLp.toLp 2 fun i => if s i = k then x i ^ a * z i ^ p.2 else 0 : EuclideanSpace ℝ I) := by
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_zero]
    rw [Finset.sum_eq_single (s i) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp only [ite_true, sub_eq_add_neg, add_pow, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun p hp => Submodule.sum_mem _
    fun a ha => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨k, (a, p.2), lower p hp a (by simpa [Nat.lt_succ_iff] using ha), rfl⟩

/-- For two heats with one curve only the difference of their ln strengths matters. -/
lemma reduced_mem_together [DecidableEq S] [Fintype I] {s : I → S} {x z : I → ℝ}
    {curve single : Finset (ℕ × ℕ)} (lower : ∀ p ∈ curve, ∀ a ≤ p.1, (a, p.2) ∈ curve)
    (γ : S → ℕ × ℕ → ℝ) (κ : S → ℕ × ℕ → ℝ) (m : S → ℝ) {j : S × S} (same : γ j.1 = γ j.2) :
    select s j (WithLp.toLp 2 fun i => ∑ p ∈ curve, γ (s i) p * ((x i - m (s i)) ^ p.1 * z i ^ p.2) +
      ∑ p ∈ single, κ (s i) p * (x i ^ p.1 * z i ^ p.2)) ∈
      together s x z curve single j (m j.2 - m j.1) := by
  have h : select s j (WithLp.toLp 2 fun i =>
        ∑ p ∈ curve, γ (s i) p * ((x i - m (s i)) ^ p.1 * z i ^ p.2) +
        ∑ p ∈ single, κ (s i) p * (x i ^ p.1 * z i ^ p.2)) =
      (∑ p ∈ curve, ∑ a ∈ Finset.range (p.1 + 1),
        (γ j.1 p * ((-m j.1) ^ (p.1 - a) * (p.1.choose a : ℝ))) •
        (WithLp.toLp 2 fun i => if s i = j.1 ∨ s i = j.2 then
          (x i - if s i = j.1 then 0 else m j.2 - m j.1) ^ a * z i ^ p.2 else 0 :
            EuclideanSpace ℝ I)) +
      ∑ k ∈ {j.1, j.2}, ∑ p ∈ single, κ k p •
        (WithLp.toLp 2 fun i => if s i = k then x i ^ p.1 * z i ^ p.2 else 0 : EuclideanSpace ℝ I) := by
    ext i
    simp only [select, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_zero]
    by_cases hi : s i = j.1 ∨ s i = j.2
    · simp only [hi, ite_true]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        have e : x i - m (s i) = (x i - if s i = j.1 then 0 else m j.2 - m j.1) + -m j.1 := by
          rcases hi with hi | hi
          · simp [hi, sub_eq_add_neg]
          · by_cases h1 : s i = j.1
            · simp [h1, sub_eq_add_neg]
            · simp only [h1, ite_false]; rw [hi]; ring
        have g : γ (s i) = γ j.1 := by rcases hi with hi | hi <;> rw [hi]; exact same.symm
        rw [e, g, add_pow, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      · rw [Finset.sum_eq_single (s i) (fun k _ hk => by simp [Ne.symm hk])
          (fun h => absurd (by simpa using hi) h)]
        simp
    · have h1 : ∀ k ∈ ({j.1, j.2} : Finset S), s i ≠ k := by
        intro k hk h; exact hi (by simpa [h] using hk)
      simp only [hi, ite_false, Finset.sum_const_zero, zero_add]
      exact (Finset.sum_eq_zero fun k hk => by simp [h1 k hk]).symm
  rw [h]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun a ha =>
    Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(a, p.2), lower p hp a (by simpa [Nat.lt_succ_iff] using ha), rfl⟩))
    (Submodule.sum_mem _ fun k hk => Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, by simpa using hk, p, hp, rfl⟩))

/-- **Theorem 24, one strength is sufficient.** Every test `i` has the life of a heat with `d = 0`: a
polynomial of the reduced stress and the temperature with the terms `curve`, and the terms `single` with
constants of the heat. The polynomial is the same for all heats of a family `c`. The program compares
heats in pairs, and only within a family (`family`). The difference of the ln strengths of the two heats
of a pair belongs to the set `D`. All constants may have any values (`β`, `κ`, `m`, `σ`, also random ones).
The scatter `σ ε₀` has independent simulated counterparts `ε₁` to `ε_B` with the same distribution.
`found` is the smallest sum of squares of a pair over all differences in `D`.

Then the p value of the program is at most `α` with a probability of at most `α`.

Uses:
* `s` = heat, one family: one strength for each heat at all temperatures. `single` contains `(0, 1)`, an
  activation energy for each heat;
* `s` = heat and temperature, `c` = temperature: each heat has its own strength at each temperature, and
  the curve may depend on the temperature in any way;
* factor on time: `D = {0}` and `single` contains `(0, 0)`. Factor on strength: `single` does not contain
  it. Both factors: it does, and `D` is an interval. -/
theorem oneStrengthExact [Fintype I] [DecidableEq S] [Finite S] {F : Type*} {B : ℕ} {s : I → S}
    {c : S → F} {x z : I → ℝ} {curve single : Finset (ℕ × ℕ)} {pairs : Finset (S × S)}
    {w : S × S → ℝ} {D : Set ℝ} {ε : Fin (B + 1) → Ω → EuclideanSpace ℝ I}
    {y : Ω → EuclideanSpace ℝ I} {found : Ω → S × S → ℝ} {β : Ω → F → ℕ × ℕ → ℝ}
    {κ : Ω → S → ℕ × ℕ → ℝ} {m : Ω → S → ℝ} {σ : Ω → ℝ}
    (lower : ∀ p ∈ curve, ∀ a ≤ p.1, (a, p.2) ∈ curve) (part : single ⊆ curve)
    (family : ∀ j ∈ pairs, c j.1 = c j.2) (hw : ∀ j ∈ pairs, 0 ≤ w j)
    (hε : ∀ i, Measurable (ε i)) (independent : iIndepFun ε P)
    (sameLaw : ∀ i, P.map (ε i) = P.map (ε 0)) (hm : ∀ ω, ∀ j ∈ pairs, m ω j.2 - m ω j.1 ∈ D)
    (hσ : ∀ ω, σ ω ≠ 0)
    (life : ∀ ω i, y ω i = lnLife (fun u => ∑ p ∈ curve, β ω (c (s i)) p * (u ^ p.1 * z i ^ p.2))
      (∑ p ∈ single, κ ω (s i) p * (x i ^ p.1 * z i ^ p.2)) (m ω (s i)) 0 (x i) + σ ω * ε 0 ω i)
    (smallest : ∀ ω, ∀ j ∈ pairs, ∀ δ ∈ D,
      found ω j ≤ rest (together s x z curve single j δ) (select s j (y ω)))
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | pValue ((∑ j ∈ pairs, w j * found ω j) / rest (own s x z curve) (y ω))
      (fun b => partsRatio pairs w (select s) (leastOf s x z curve single) (own s x z curve)
        (ε b.succ ω)) ≤ α} ≤ α := by
  refine testWithBounds P (M := D) (L := fun j δ => together s x z curve single j δ)
    (r := select s) hw hε independent sameLaw (fun j _ δ => leastOf_le _) (fun ω => ?_)
    (fun ω j hj δ => smallest ω j hj δ δ.property) hα
  have h1 := reduced_mem_own (x := x) (z := z) lower (fun k => β ω (c k)) (m ω) (s := s)
  have h2 := reduced_mem_own (x := x) (z := z) lower
    (fun k p => if p ∈ single then κ ω k p else 0) (fun _ => 0) (s := s)
  refine ⟨WithLp.toLp 2 fun i =>
    ∑ p ∈ curve, β ω (c (s i)) p * ((x i - m ω (s i)) ^ p.1 * z i ^ p.2) +
      ∑ p ∈ single, κ ω (s i) p * (x i ^ p.1 * z i ^ p.2), ?_, σ ω, hσ ω, ?_, fun j hj =>
    ⟨⟨_, hm ω j hj⟩, reduced_mem_together lower (fun k => β ω (c k)) (κ ω) (m ω)
      (congrArg (β ω) (family j hj))⟩⟩
  · convert Submodule.add_mem _ h1 h2 using 1
    ext i
    simp only [PiLp.add_apply, sub_zero, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 part]
  · ext i
    rw [life ω i]
    simp [lnLife]

end Exact

/-! ## Prediction for compositions left out -/

section Prediction
variable {ι : Type*} [Fintype ι]

/-- Predicted fraction as in `left_out`: one minus the weighted sum of the squared errors divided by that
of the squared departures from a reference. -/
noncomputable def share (w v guess reference : ι → ℝ) : ℝ :=
  1 - (∑ h, w h * (v h - guess h) ^ 2) / ∑ h, w h * (v h - reference h) ^ 2

/-- **Theorem 14, predicted fraction.** It is positive if and only if the prediction has a smaller mean
squared error than the reference. The root of the mean squared error is smaller by at least the fraction
`g` if and only if the quantity `smaller error` of the program is at least `g`. -/
theorem shareIff {w v guess reference : ι → ℝ} {g : ℝ}
    (positive : 0 < ∑ h, w h * (v h - reference h) ^ 2) :
    (0 < share w v guess reference ↔
      ∑ h, w h * (v h - guess h) ^ 2 < ∑ h, w h * (v h - reference h) ^ 2) ∧
    (g ≤ 1 - √(1 - share w v guess reference) ↔
      √(∑ h, w h * (v h - guess h) ^ 2) ≤ (1 - g) * √(∑ h, w h * (v h - reference h) ^ 2)) := by
  unfold share
  constructor
  · rw [sub_pos, div_lt_one positive]
  · rw [sub_sub_cancel, Real.sqrt_div' _ positive.le, ← div_le_iff₀ (Real.sqrt_pos.2 positive)]
    exact le_sub_comm

/-- Weighted mean of the other compositions: the reference of the program. -/
noncomputable def others [DecidableEq ι] (w v : ι → ℝ) (i : ι) : ℝ :=
  (∑ h ∈ Finset.univ.erase i, w h * v h) / ∑ h ∈ Finset.univ.erase i, w h

/-- The departure from the mean of the others is larger than that from the mean of all. -/
lemma meanOfOthers [DecidableEq ι] {w v : ι → ℝ} {i : ι} (all : ∑ h, w h ≠ 0)
    (rest : ∑ h, w h - w i ≠ 0) :
    v i - others w v i = (∑ h, w h) / (∑ h, w h - w i) * (v i - mean w v) := by
  have h1 := Finset.sum_erase_eq_sub (f := w) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_eq_sub (f := fun h => w h * v h) (Finset.mem_univ i)
  rw [others, h1, h2, mean]
  field_simp
  ring

/-- **Theorem 15, fraction of the variance.** For equal weights and `n` compositions, the part that is not
predicted is larger by the factor `(n / (n - 1))²` if it is referred to the variance between all
compositions and not to the mean of the others. -/
theorem shareOfVariance [DecidableEq ι] {w v guess : ι → ℝ} {c : ℝ} (hc : c ≠ 0)
    (equal : ∀ h, w h = c) (two : 1 < Fintype.card ι) :
    1 - share w v guess (fun _ => mean w v) =
      ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ^ 2 * (1 - share w v guess (others w v)) := by
  have n1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast two
  have sum : ∑ h, w h = Fintype.card ι * c := by simp [equal]
  have all : ∑ h, w h ≠ 0 := by rw [sum]; exact mul_ne_zero (by linarith) hc
  have rest : ∀ i, ∑ h, w h - w i = (Fintype.card ι - 1) * c := fun i => by
    rw [sum, equal]; ring
  have n2 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have step : ∀ i, v i - others w v i =
      (Fintype.card ι : ℝ) / (Fintype.card ι - 1) * (v i - mean w v) := fun i => by
    rw [meanOfOthers all (by rw [rest]; exact mul_ne_zero n2 hc), rest, sum,
      mul_div_mul_right _ _ hc]
  have bottom : ∑ h, w h * (v h - others w v h) ^ 2 =
      ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ^ 2 * ∑ h, w h * (v h - mean w v) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [step]; ring
  have n3 : ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (by linarith) n2)
  unfold share
  rw [bottom, sub_sub_cancel, sub_sub_cancel, mul_div_assoc', mul_div_mul_left _ _ n3]

omit [IsProbabilityMeasure P] in
/-- **Theorem 16, new composition.** `Z` are the values, errors and parameters of the compositions, and
`loss z i` is the error of the prediction for the composition `i` from the others. Conditions: the order of
the compositions does not change their joint distribution, and the loss does not depend on the order in
which they are listed. Then the mean loss of the left-out predictions has the same expected value as the
loss for a new composition that is predicted from `n - 1` others, if it belongs to the same population. A
composition of a grade that is not represented does not. For such a composition the units are the grades. -/
theorem newComposition {𝒵 : Type*} [MeasurableSpace 𝒵] {Z : Ω → ι → 𝒵} {loss : (ι → 𝒵) → ι → ℝ}
    (hZ : Measurable Z) (hl : ∀ i, Measurable fun z => loss z i)
    (exchangeable : ∀ σ : Equiv.Perm ι, P.map (fun ω i => Z ω (σ i)) = P.map Z)
    (noOrder : ∀ (σ : Equiv.Perm ι) z i, loss (fun j => z (σ j)) i = loss z (σ i))
    (finite : ∀ i, Integrable (fun ω => loss (Z ω) i) P) (new : ι) :
    ∫ ω, (∑ i, loss (Z ω) i) / Fintype.card ι ∂P = ∫ ω, loss (Z ω) new ∂P := by
  classical
  have same : ∀ i, ∫ ω, loss (Z ω) i ∂P = ∫ ω, loss (Z ω) new ∂P := fun i => by
    have h1 := exchangeable (Equiv.swap new i)
    have h2 := integral_map (μ := P) hZ.aemeasurable (hl new).aestronglyMeasurable
    have h3 := integral_map (μ := P) (φ := fun ω j => Z ω (Equiv.swap new i j)) (by fun_prop)
      (hl new).aestronglyMeasurable
    rw [h1, h2] at h3
    simp only [noOrder, Equiv.swap_apply_left] at h3
    exact h3.symm
  have pos : (Fintype.card ι : ℝ) ≠ 0 := by
    have : Nonempty ι := ⟨new⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [integral_div, integral_finsetSum _ fun i _ => finite i, Finset.sum_congr rfl fun i _ => same i,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ pos]

omit [IsProbabilityMeasure P] in
/-- **Theorem 17, largest possible fraction.** The error of an estimate is not correlated with the error of
the prediction. Then no prediction has a smaller expected squared error than the estimate itself. The
bound holds for the expected value and not for each set of data. -/
theorem largestPossible {truth error guess : Ω → ℝ} (h1 : MemLp (fun ω => truth ω - guess ω) 2 P)
    (h2 : MemLp error 2 P) (uncorrelated : ∫ ω, (truth ω - guess ω) * error ω ∂P = 0) :
    ∫ ω, (truth ω + error ω - guess ω) ^ 2 ∂P =
      ∫ ω, (truth ω - guess ω) ^ 2 ∂P + ∫ ω, error ω ^ 2 ∂P := by
  have e : ∀ ω, (truth ω + error ω - guess ω) ^ 2 =
      (truth ω - guess ω) ^ 2 + error ω ^ 2 + 2 * ((truth ω - guess ω) * error ω) :=
    fun ω => by ring
  have i3 : Integrable (fun ω => (truth ω - guess ω) * error ω) P := h1.integrable_mul h2
  simp only [e]
  have i1 : Integrable (fun ω => (truth ω - guess ω) ^ 2 + error ω ^ 2) P :=
    h1.integrable_sq.add h2.integrable_sq
  rw [integral_add i1 (i3.const_mul 2), integral_add h1.integrable_sq h2.integrable_sq,
    integral_const_mul, uncorrelated, mul_zero, add_zero]

end Prediction

/-! ## Correlated parameters and shares of variance -/

section Shares
variable {ι : Type*} [Fintype ι]

/-- **Theorem 18, one parameter at a time.** The values depend on two parameters with the effects `b₁` and
`b₂`. The slope of the regression on the first parameter alone is its own effect, plus the other effect
times the slope of the second parameter on the first, plus a part from the scatter `e`. -/
theorem singleParameter {w c₁ c₂ v e : ι → ℝ} {a b₁ b₂ : ℝ} (all : ∑ h, w h ≠ 0)
    (varies : cov w c₁ c₁ ≠ 0) (model : ∀ h, v h = a + b₁ * c₁ h + b₂ * c₂ h + e h) :
    slope w c₁ v = b₁ + b₂ * (cov w c₁ c₂ / cov w c₁ c₁) + cov w c₁ e / cov w c₁ c₁ := by
  have m : mean w v = a + b₁ * mean w c₁ + b₂ * mean w c₂ + mean w e := by
    unfold mean
    field_simp
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by rw [model]; ring
  have k : cov w c₁ v = b₁ * cov w c₁ c₁ + b₂ * cov w c₁ c₂ + cov w c₁ e := by
    unfold cov
    rw [m, mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun h _ => by rw [model]; ring
  rw [slope, k]
  field_simp

omit [Fintype ι] in
/-- If one parameter is a linear function of the other, different effects give the same values, and no
data can separate them. -/
lemma sameValues {c₁ c₂ : ι → ℝ} {a₀ l : ℝ} (collinear : ∀ h, c₂ h = a₀ + l * c₁ h)
    (a b₁ b₂ t : ℝ) (h : ι) :
    a + b₁ * c₁ h + b₂ * c₂ h = (a + a₀ * t) + (b₁ + l * t) * c₁ h + (b₂ - t) * c₂ h := by
  rw [collinear]; ring

/-- **Theorem 19, share of variance.** `S` are the functions that the regression can represent, and they
contain the constants. `p` is the one with the smallest sum of squares. Then the sum of squares of `y` is
that of `p` plus that of the remainder, the mean of the remainder is zero, and the share lies between 0
and 1. -/
theorem sharesOfVariance {S : Submodule ℝ (ι → ℝ)} {y p : ι → ℝ} (constant : (fun _ => 1) ∈ S)
    (hp : p ∈ S) (least : ∀ q ∈ S, ∑ h, (y h - p h) ^ 2 ≤ ∑ h, (y h - q h) ^ 2)
    (varies : 0 < ∑ h, (y h - mean 1 y) ^ 2) :
    ∑ h, (y h - mean 1 y) ^ 2 = ∑ h, (p h - mean 1 y) ^ 2 + ∑ h, (y h - p h) ^ 2 ∧
      ∑ h, (y h - p h) = 0 ∧
      share 1 y p (fun _ => mean 1 y) ∈ Icc (0 : ℝ) 1 := by
  have orthogonal : ∀ q ∈ S, ∑ h, (y h - p h) * q h = 0 := fun q hq => by
    set A := ∑ h, (y h - p h) * q h
    set Q := ∑ h, q h ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun h _ => sq_nonneg _
    have h1 : ∀ t : ℝ, 0 ≤ t ^ 2 * Q - 2 * t * A := fun t => by
      have h2 := least (p + t • q) (S.add_mem hp (S.smul_mem t hq))
      have h3 : ∑ h, (y h - (p + t • q) h) ^ 2 =
          ∑ h, (y h - p h) ^ 2 + (t ^ 2 * Q - 2 * t * A) := by
        simp only [A, Q, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h _ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith
    have h4 := h1 (A / (Q + 1))
    have h5 : (A / (Q + 1)) ^ 2 * Q - 2 * (A / (Q + 1)) * A = -(A ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by
      field_simp; ring
    rw [h5, le_div_iff₀ (by positivity)] at h4
    have h6 : A ^ 2 = 0 := by nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) hQ]
    exact pow_eq_zero_iff two_ne_zero |>.1 h6
  have sum0 : ∑ h, (y h - p h) = 0 := by simpa using orthogonal _ constant
  have total : ∑ h, (y h - mean 1 y) ^ 2 =
      ∑ h, (p h - mean 1 y) ^ 2 + ∑ h, (y h - p h) ^ 2 := by
    have h1 := orthogonal p hp
    have h2 : ∑ h, (y h - mean 1 y) ^ 2 = ∑ h, (p h - mean 1 y) ^ 2 + ∑ h, (y h - p h) ^ 2 +
        2 * (∑ h, (y h - p h) * p h - mean 1 y * ∑ h, (y h - p h)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [h2, h1, sum0]; ring
  refine ⟨total, sum0, ?_⟩
  have h1 : 0 ≤ ∑ h, (y h - p h) ^ 2 := Finset.sum_nonneg fun h _ => sq_nonneg _
  have h2 : 0 ≤ ∑ h, (p h - mean 1 y) ^ 2 := Finset.sum_nonneg fun h _ => sq_nonneg _
  unfold share
  simp only [Pi.one_apply, one_mul]
  exact ⟨sub_nonneg.2 ((div_le_one varies).2 (by linarith)), sub_le_self _ (by positivity)⟩

end Shares

/-! ## Comparison of models -/

/-- Penalty of AICc for `k` constants and `n` tests. -/
noncomputable def penalty (n k : ℝ) : ℝ := 2 * k + 2 * k * (k + 1) / (n - k - 1)

/-- AICc. `deviance` is minus twice the logarithm of the largest likelihood. -/
noncomputable def aicc (deviance n k : ℝ) : ℝ := deviance + penalty n k

/-- **Theorem 20, larger model.** `f` and `g` are minus twice the logarithm of the likelihood of two models.
The second contains the first. At the constants of its largest likelihood it has no smaller likelihood than
the first at any constants. A program that reports the opposite has not found the largest likelihood. -/
theorem largerModel {Small Large : Type*} {f : Small → ℝ} {g : Large → ℝ} {embed : Small → Large}
    {best : Large} (contains : ∀ θ, g (embed θ) = f θ) (least : ∀ θ, g best ≤ g θ) (θ : Small) :
    g best ≤ f θ := contains θ ▸ least (embed θ)

/-- **Theorem 21, AICc.** The model with the lower AICc is the one whose gain exceeds the difference of the
penalties. For models with the same number of constants, such as one factor on strength and one factor on
time, the difference is that of the likelihoods alone. No probability belongs to it. -/
theorem aiccDifference (A B n j k : ℝ) :
    (aicc A n j < aicc B n k ↔ penalty n j - penalty n k < B - A) ∧
      (j = k → aicc A n j - aicc B n k = A - B) := by
  unfold aicc
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
  rintro rfl; ring

/-! ## Examples with numbers

Each theorem is applied to a case in which all its conditions hold together. -/

section Curves

/-- Common curve `- exp u`: the exponent increases with stress. The heat has the strength 1/2 and the
exponent constant 1/10. At equal life its exponent is 1.1 times that of the average heat (Theorem 1). -/
theorem Example.exponent_applied (x y : ℝ) (same : lnLife (fun u => -Real.exp u) 0 0 0 y =
    lnLife (fun u => -Real.exp u) 0 (1 / 2) (1 / 10) x) :
    exponent (lnLife (fun u => -Real.exp u) 0 (1 / 2) (1 / 10)) x =
      11 / 10 * exponent (lnLife (fun u => -Real.exp u) 0 0 0) y := by
  have anti : StrictAnti fun u => -Real.exp u := fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h)
  have h := (equalLife (anti.strictAntiOn univ) (mem_univ _) (mem_univ _)).2 same
  linarith

/-- The same heat: at the life that the average heat has at the stress `x = 1`, the logarithm of the
strength ratio is 1/2 - 1/11 and not 1/2 (Theorem 2). -/
theorem Example.strengthAtLife_applied (x : ℝ) (same : lnLife (fun u => -Real.exp u) 0 (1 / 2) (1 / 10) x = -Real.exp 1) :
    x - 1 = 1 / 2 - 1 / 11 := by
  have anti : StrictAnti fun u => -Real.exp u := fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h)
  rw [strengthAtLife (anti.strictAntiOn univ) (by norm_num) (mem_univ _) (mem_univ _) same]
  norm_num

/-- The same heat is not described by one strength between the stresses 0 and 1 (Theorem 3). -/
theorem Example.oneStrengthIff_applied : ¬ ∃ s, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ x, (1 + 1 / 10) * (x - 1 / 2) ∈ Ioo (0 : ℝ) 1 →
    lnLife (fun u => -Real.exp u) 0 (1 / 2) (1 / 10) x = -Real.exp y → x - y = s := by
  have anti : StrictAnti fun u => -Real.exp u := fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h)
  rw [oneStrengthIff (anti.strictAntiOn _) one_pos (by norm_num)]
  norm_num

/-- Two heats with `m = ±1` and `d / (1 + d) = ±1`: their strength ratio changes with life, and the sum
of squares of ln strength between them is the same at the two lives `y = 0` and `y = 2`. -/
theorem Example.equalFit_otherConstants : ((1 : ℝ) - 0 * 1) ^ 2 + (-1 - 0 * -1) ^ 2 = (1 - 2 * 1) ^ 2 + (-1 - 2 * -1) ^ 2 ∧
    ((1 : ℝ) - 0 * 1) - (-1 - 0 * -1) ≠ (1 - 2 * 1) - (-1 - 2 * -1) := by norm_num

lemma exponentSquare (u : ℝ) : exponent (fun u => -(5 * u + u ^ 2)) u = 5 + 2 * u := by
  have h1 : HasDerivAt (fun u : ℝ => -(5 * u + u ^ 2)) (-(5 + 2 * u)) u := by
    simpa using (((hasDerivAt_id' u).const_mul 5).fun_add (hasDerivAt_pow 2 u)).fun_neg
  rw [exponent, h1.deriv, neg_neg]

/-- Common exponent `5 + 2 x`, `d = 1/10`. The exponent of the heat is 5.5 at the reference stress. At
`x = 1` it differs from 1.1 times the common exponent by at most 0.22 (Theorem 4). -/
theorem Example.exponent_applied_2 : exponent (lnLife (fun u => -(5 * u + u ^ 2)) 0 0 (1 / 10)) 0 = 5.5 ∧
    |exponent (lnLife (fun u => -(5 * u + u ^ 2)) 0 0 (1 / 10)) 1 - (1 + 1 / 10) * 7| ≤ 0.22 := by
  have h := equalStress (P := fun u => -(5 * u + u ^ 2)) (S := univ) (c := 0) (d := 1 / 10) (x := 1)
    (L := 2) (fun y _ z _ => by
      rw [exponentSquare, exponentSquare, show 5 + 2 * y - (5 + 2 * z) = 2 * (y - z) by ring, abs_mul]
      norm_num) (mem_univ _) (mem_univ _)
  rw [exponentSquare, exponentSquare] at h
  refine ⟨h.1.trans (by norm_num), ?_⟩
  have h2 := h.2
  norm_num [abs_of_pos] at h2 ⊢
  exact h2

/-- The same curve at `x = 1`: a small `d` changes the exponent 7 by `9 d`, which is `1.29 d` of it. -/
theorem Example.exponent_applied_3 : HasDerivAt (fun d => exponent (lnLife (fun u => -(5 * u + u ^ 2)) 0 0 d) 1) 9 0 := by
  have h : HasDerivAt (exponent fun u => -(5 * u + u ^ 2)) 2 1 := by
    have e : (exponent fun u => -(5 * u + u ^ 2)) = fun u => 5 + 2 * u := funext exponentSquare
    rw [e]
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul 2).const_add 5
  refine (equalStressSlope (c := 0) h).congr_deriv ?_
  rw [exponentSquare]; norm_num

/-- The same heat is not described by one factor on time. -/
theorem Example.timeIff_applied : ¬ ∃ k, ∀ x ∈ Ioo (-1 : ℝ) 1,
    lnLife (fun u => -(5 * u + u ^ 2)) 0 0 (1 / 10) x = -(5 * x + x ^ 2) + k := by
  rw [timeIff (by norm_num) (by rw [exponentSquare]; norm_num)]
  norm_num

/-- A heat with `c = 1/2` has the exponent 3/2 and 1.5 times the stress at the life at which the average
heat has the exponent 1. -/
theorem Example.differentEnergies_applied :
    exponent (lnLife (fun u => -Real.exp u) (1 / 2) 0 0) (Real.log (3 / 2)) = 3 / 2 ∧
      Real.exp (Real.log (3 / 2) - 0) = 3 / 2 := by
  have h := differentEnergies (c := 1 / 2) (x := Real.log (3 / 2)) (y := 0) (by
    simp only [lnLife, add_zero, one_mul, sub_zero, Real.exp_zero]
    rw [Real.exp_log (by norm_num)]; norm_num)
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp [exponentOfHeat, exponentExp]; norm_num
  · norm_num

/-- Constant exponent 5: a factor on time with the logarithm 1 and a factor on strength with the
logarithm 1/5 give the same life at every stress (Theorem 5). -/
theorem Example.constantExponent_applied (x : ℝ) : lnLife (fun u => 10 - 5 * u) 1 0 0 x = lnLife (fun u => 10 - 5 * u) 0 (1 / 5) 0 x :=
  constantExponent.2 (by norm_num) x

end Curves

section Examples

local instance everyOrder (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Distribution of `n` independent values, each normal with mean 0 and standard deviation 1. -/
noncomputable abbrev normal (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma normal_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (normal n).map (fun x h => x (σ h)) = normal n :=
  (measurePreserving_arrowCongr' (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1) σ.symm
    (MeasurableEquiv.refl ℝ) fun _ => MeasurePreserving.id _).map_eq

/-- The same values together with `B` random permutations, all or those of a subgroup `G`. -/
noncomputable abbrev withDraws (n B : ℕ) (G : Type := Equiv.Perm (Fin n)) [MeasurableSpace G] :
    Measure ((Fin n → ℝ) × (Fin B → G)) := (normal n).prod (uniformOn univ)

lemma drawn (n B : ℕ) (G : Type := Equiv.Perm (Fin n)) [MeasurableSpace G] [Fintype G]
    [MeasurableSingletonClass G] [Nonempty G] : DrawnAtRandom (withDraws n B G) Prod.fst Prod.snd := by
  intro d A hA
  have h1 : {ω : (Fin n → ℝ) × (Fin B → G) | ω.1 ∈ A ∧ ω.2 = d} = A ×ˢ {d} := by
    ext; simp
  have h2 : {ω : (Fin n → ℝ) × (Fin B → G) | ω.1 ∈ A} = A ×ˢ univ := by
    ext; simp
  rw [h1, h2, measureReal_prod_prod, measureReal_prod_prod]
  have h3 : (uniformOn univ : Measure (Fin B → G)).real {d} =
      1 / Fintype.card (Fin B → G) := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
    simp
  rw [h3]; simp [div_eq_mul_inv]

lemma drawn_perm {n B : ℕ} {G : Type} [MeasurableSpace G] [Finite G] [Nonempty G] {𝒴 : Type*}
    [MeasurableSpace 𝒴] {f : (Fin n → ℝ) → 𝒴} (hf : Measurable f) (σ : Equiv.Perm (Fin n)) :
    (withDraws n B G).map (fun ω => f fun h => ω.1 (σ h)) =
      (withDraws n B G).map fun ω => f ω.1 := by
  have h1 : (withDraws n B G).map Prod.fst = normal n := by
    rw [Measure.map_fst_prod]; simp
  have m1 : Measurable fun (x : Fin n → ℝ) h => x (σ h) := by fun_prop
  have h2 := Measure.map_map (μ := withDraws n B G) (hf.comp m1) measurable_fst
  have h3 := Measure.map_map (μ := withDraws n B G) hf measurable_fst
  rw [h1, ← Measure.map_map hf m1, normal_perm] at h2
  rw [h1] at h3
  exact h2.symm.trans h3

/-- Four normal values, the difference between the first two and the last two, and `B` random permutations
(Theorem 9). The program uses `B` = 5,000. -/
theorem Example.permutationTest_applied (B : ℕ) : (withDraws 4 B).real {ω | pValue |ω.1 0 + ω.1 1 - ω.1 2 - ω.1 3|
    (fun b => |ω.1 ((ω.2 b)⁻¹ 0) + ω.1 ((ω.2 b)⁻¹ 1) - ω.1 ((ω.2 b)⁻¹ 2) - ω.1 ((ω.2 b)⁻¹ 3)|)
      ≤ 0.05} ≤ 0.05 :=
  permutationTest (withDraws 4 B) (X := Prod.fst) (π := Prod.snd) (act := fun σ x h => x (σ⁻¹ h))
    (T := fun x => |x 0 + x 1 - x 2 - x 3|) measurable_fst (by fun_prop) (fun _ => by fun_prop)
    (fun _ _ _ => rfl) (fun σ => drawn_perm measurable_id σ⁻¹) (drawn 4 B) (by norm_num)

/-- Two parameters of four compositions. -/
def content : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![1, 0], ![2, 0], ![3, 1]]

/-- Four values with the error 1/10. -/
noncomputable def measured (x : Fin 4 → ℝ) (h : Fin 4) : ℝ × ℝ := (x h, 1 / 10)

lemma measurable_measured : Measurable measured := by unfold measured; fun_prop

/-- Values that do not depend on the two parameters: one of the parameters is declared with a probability of
at most 5 % (Theorem 10). -/
lemma exampleError (B : ℕ) : (withDraws 4 B).real {ω | ∃ k ∈ (Finset.univ : Finset (Fin 2)),
    pValue |effect (fun _ => 1 / 5) (measured ω.1) fun h => content h k|
      (fun b => ‖fun j => effect (fun _ => 1 / 5) (measured ω.1) fun h => content (ω.2 b h) j‖)
      ≤ 0.05} ≤ 0.05 :=
  familyError (withDraws 4 B) (Y := fun ω => measured ω.1) (s := fun _ => 1 / 5)
    (C := fun _ => content) (measurable_measured.comp measurable_fst) measurable_const
    measurable_const (fun _ _ => rfl)
    (fun σ => drawn_perm (f := fun x : Fin 4 → ℝ => (measured x,
      fun (h : Fin 4) (k : (Finset.univ : Finset (Fin 2))) => content h k))
      (measurable_measured.prodMk measurable_const) σ)
    ((drawn 4 B).part _ (f := fun x => (measured x, content))
      (measurable_measured.prodMk measurable_const)) (by norm_num)

/-- Two grades with two compositions each. -/
def twoGrades : Fin 4 → Fin 2 := ![0, 0, 1, 1]

local instance : MeasurableSpace (keeping twoGrades) := ⊤

/-- Values that differ by 5 between the grades and do not depend on the parameters: one of the parameters
is declared with a probability of at most 5 % (Theorem 22). -/
theorem Example.withinGrades_applied (B : ℕ) : (withDraws 4 B (keeping twoGrades)).real {ω | ∃ k ∈ (Finset.univ : Finset (Fin 2)),
    pValue |effectWithin twoGrades (fun _ => 1 / 5) (measured fun h => ω.1 h + 5 * (twoGrades h : ℕ))
        fun h => content h k|
      (fun b => ‖fun j => effectWithin twoGrades (fun _ => 1 / 5)
        (measured fun h => ω.1 h + 5 * (twoGrades h : ℕ)) fun h => content ((ω.2 b).val h) j‖)
      ≤ 0.05} ≤ 0.05 := by
  have move : ∀ σ ∈ keeping twoGrades, ∀ h, twoGrades (σ h) = twoGrades h := fun _ hσ => hσ
  have m1 : Measurable fun (x : Fin 4 → ℝ) h => x h + 5 * ((twoGrades h : ℕ) : ℝ) := by fun_prop
  refine withinGrades (withDraws 4 B (keeping twoGrades)) (g := twoGrades) (π := Prod.snd)
    (D := fun ω h => ω.1 h + 5 * ((twoGrades h : ℕ) : ℝ)) (E := measured) (s := fun _ => 1 / 5)
    (C := fun _ => content) (m1.comp measurable_fst) measurable_const measurable_measured
    measurable_const (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun σ hσ => ?_)
    ((drawn 4 B (keeping twoGrades)).part _
      (f := fun x => (fun h => x h + 5 * ((twoGrades h : ℕ) : ℝ), content))
      (m1.prodMk measurable_const)) (by norm_num)
  have h := drawn_perm (B := B) (G := keeping twoGrades) (f := fun x : Fin 4 → ℝ =>
    (fun h => x h + 5 * ((twoGrades h : ℕ) : ℝ),
      fun (h : Fin 4) (k : (Finset.univ : Finset (Fin 2))) => content h k))
    (m1.prodMk measurable_const) σ
  simpa only [move σ hσ] using h

/-- With a second evaluation that always declares the effect, and the further criterion always met, the
bound remains (Theorem 11). -/
theorem Example.everyVariant_applied (B : ℕ) : (withDraws 4 B).real {ω | ∃ k ∈ (Finset.univ : Finset (Fin 2)), ∀ v : Bool,
    (v = true → pValue |effect (fun _ => 1 / 5) (measured ω.1) fun h => content h k|
      (fun b => ‖fun j => effect (fun _ => 1 / 5) (measured ω.1) fun h => content (ω.2 b h) j‖)
      ≤ 0.05) ∧ 0.05 ≤ (fun _ => (1 : ℝ)) ω} ≤ 0.05 :=
  everyVariant (withDraws 4 B) (planned := true) (gain := fun _ _ _ => 1)
    (declared := fun v k ω => v = true → pValue |effect (fun _ => 1 / 5) (measured ω.1)
      fun h => content h k| (fun b => ‖fun j => effect (fun _ => 1 / 5) (measured ω.1)
        fun h => content (ω.2 b h) j‖) ≤ 0.05) (by simpa using exampleError B)

omit [IsProbabilityMeasure P] in
/-- Five groups and three quantities give 15 families. With the level 5 % for each of them the
probability of any false declaration is at most 75 %. -/
theorem Example.severalFamilies_applied (E : Fin 5 × Fin 3 → Set Ω) (h : ∀ f, P.real (E f) ≤ 0.05) : P.real (⋃ f, E f) ≤ 0.75 :=
  (severalFamilies P h).trans (by norm_num [Fintype.card_prod])

omit [IsProbabilityMeasure P] in
/-- With the level 0.05/15 for each family it is at most 5 %. The word "established" has this meaning. -/
theorem Example.severalFamilies_applied_2 (E : Fin 5 × Fin 3 → Set Ω) (h : ∀ f, P.real (E f) ≤ 0.05 / 15) :
    P.real (⋃ f, E f) ≤ 0.05 :=
  (severalFamilies P h).trans (by norm_num [Fintype.card_prod])

/-- Two tests, one for each parameter, with the level 5 %: one of them or both declare their parameter with a
probability of at most 10 %. -/
theorem Example.severalFamilies_applied_3 (B : ℕ) : (withDraws 4 B).real (⋃ k : Fin 2, {ω |
    pValue |effect (fun _ => 1 / 5) (measured ω.1) fun h => content h k|
      (fun b => ‖fun j => effect (fun _ => 1 / 5) (measured ω.1) fun h => content (ω.2 b h) j‖)
      ≤ 0.05}) ≤ 0.1 := by
  refine (severalFamilies (withDraws 4 B) (α := 0.05) fun k => ?_).trans (by norm_num)
  refine le_trans (measureReal_mono ?_) (exampleError B)
  exact fun ω h => ⟨k, Finset.mem_univ k, h⟩

/-- Two heats and three tests, observed once and simulated `B` times: strengths, activation energies and
scatter are independent and normal. -/
noncomputable abbrev repeated (B : ℕ) :
    Measure (Fin (B + 1) → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 3 → ℝ)) :=
  Measure.pi fun _ => (normal 2).prod ((normal 2).prod (normal 3))

/-- The limit is the largest simulated value (`‖·‖`), so that `m = B` in Theorem 13. -/
lemma exampleLimit (B : ℕ) (heat : Fin 3 → Fin 2) (x z : Fin 3 → ℝ) :
    (repeated B).real {ω | ‖fun b : Fin B =>
        (lives (fun _ u => -5 * u) heat x z (ω b.succ) 0) ^ 2‖ <
      (lives (fun _ u => -5 * u) heat x z (ω 0) 0) ^ 2} ≤ 1 / (B + 1) := by
  have h := oneStrength (repeated B) (F := fun _ u => -5 * u) (heat := heat) (x := x) (z := z)
    (R := fun i ω => ω i) (ratio := fun y => y 0 ^ 2) (m := B)
    (limit := fun ω => ‖fun b : Fin B => (lives (fun _ u => -5 * u) heat x z (ω b.succ) 0) ^ 2‖)
    (fun _ => by fun_prop) (fun i => measurable_pi_apply i) (by fun_prop)
    (iIndepFun_pi (X := fun _ r => r) fun _ => aemeasurable_id)
    (fun i => by
      rw [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ 0).map_eq]) le_rfl
    (fun ω => by
      rw [Finset.filter_true_of_mem]
      · simp
      · intro b _
        exact (le_abs_self _).trans (norm_le_pi_norm (fun b : Fin B =>
          (lives (fun _ u => -5 * u) heat x z (ω b.succ) 0) ^ 2) b))
  rwa [sub_self, zero_add] at h

/-- With 200 simulated data sets the observed value is the largest with a probability of at most 1/201.
This example applies Theorems 8, 12 and 13. -/
theorem Example.exampleLimit_applied : (repeated 200).real {ω | ‖fun b : Fin 200 =>
    (lives (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 0, 0] (ω b.succ) 0) ^ 2‖ <
      (lives (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 0, 0] (ω 0) 0) ^ 2} ≤ 1 / 201 := by
  refine (exampleLimit 200 ![0, 0, 1] ![4, 5, 5] ![0, 0, 0]).trans ?_
  norm_num

/-- Correlated constants of two heats from two independent normal values for each: the factor on time is
the first value `a`, the strength is `a + b`, and the activation energy is `b`. -/
def correlated (r : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 3 → ℝ) :=
  (r.1, r.1 + r.2.1, r.2.1, r.2.2)

/-- Theorem 25 for these constants and the curve `ln t = -5 u`, with 200 simulated data sets and the
largest simulated value as the limit: probability at most 1/201. -/
theorem Example.equalExponents_applied : (repeated 200).real {ω | ‖fun b : Fin 200 =>
    (livesEqual (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 1, 0] (correlated (ω b.succ)) 0) ^ 2‖ <
      (livesEqual (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 1, 0] (correlated (ω 0)) 0) ^ 2}
        ≤ 1 / 201 := by
  have mc : Measurable correlated := by unfold correlated; fun_prop
  have h := equalExponents (repeated 200) (F := fun _ u => -5 * u) (heat := ![0, 0, 1])
    (x := ![4, 5, 5]) (z := ![0, 1, 0]) (R := fun i ω => correlated (ω i)) (ratio := fun y => y 0 ^ 2)
    (m := 200) (limit := fun ω => ‖fun b : Fin 200 => (livesEqual (fun _ u => -5 * u) ![0, 0, 1]
      ![4, 5, 5] ![0, 1, 0] (correlated (ω b.succ)) 0) ^ 2‖)
    (fun _ => by fun_prop) (fun i => mc.comp (measurable_pi_apply i)) (by fun_prop)
    (iIndepFun_pi (X := fun _ r => correlated r) fun _ => mc.aemeasurable)
    (fun i => by
      have e (j : Fin 201) : (repeated 200).map (fun ω => correlated (ω j)) =
          ((normal 2).prod ((normal 2).prod (normal 3))).map correlated := by
        have one := (measurePreserving_eval
          (fun _ : Fin 201 => (normal 2).prod ((normal 2).prod (normal 3))) j).map_eq
        rw [← one, Measure.map_map mc (measurable_pi_apply j)]
        rfl
      rw [e, e]) le_rfl
    (fun ω => by
      rw [Finset.filter_true_of_mem]
      · simp
      · intro b _
        exact (le_abs_self _).trans (norm_le_pi_norm (fun b : Fin 200 => (livesEqual
          (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 1, 0] (correlated (ω b.succ)) 0) ^ 2) b))
  exact h.trans (by norm_num)

/-- Six tests of two heats, observed once and simulated `B` times. The scatter is normal. -/
noncomputable abbrev scattered (B : ℕ) : Measure (Fin (B + 1) → EuclideanSpace ℝ (Fin 6)) :=
  Measure.pi fun _ => (normal 6).map (WithLp.toLp 2)

/-- Heat and ln stress of the six tests, the terms of a straight curve, and the only pair of heats. -/
def heatOf : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]
def stressOf : Fin 6 → ℝ := ![4, 5, 6, 4, 5, 6]
def straight : Finset (ℕ × ℕ) := {(0, 0), (1, 0)}
def onePair : Finset (Fin 2 × Fin 2) := {(0, 1)}

/-- Logarithms of the lives for the strengths `m` and the common curve `10 - 5 u`. -/
noncomputable def sixLives (m : Fin 2 → ℝ) (e : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i => 10 - 5 * (stressOf i - m (heatOf i)) + 1 / 2 * e i

/-- Two heats whose strengths differ by a factor of at most 10, three stresses each. The p value for one
strength is at most 1 % with a probability of at most 1 % (Theorems 23 and 24). The program uses
`B` = 999. `⨅` is the smallest value over all differences. -/
lemma exampleExact (B : ℕ) {m : Fin 2 → ℝ} (hm : m 1 - m 0 ∈ Icc (-Real.log 10) (Real.log 10)) :
    (scattered B).real {ω | pValue
      ((∑ j ∈ onePair, 1 * ⨅ δ : Icc (-Real.log 10) (Real.log 10),
          rest (together heatOf stressOf 0 straight ∅ j δ) (select heatOf j (sixLives m (ω 0)))) /
        rest (own heatOf stressOf 0 straight) (sixLives m (ω 0)))
      (fun b => partsRatio onePair (fun _ => 1) (select heatOf) (leastOf heatOf stressOf 0 straight ∅)
        (own heatOf stressOf 0 straight) (ω b.succ)) ≤ 0.01} ≤ 0.01 := by
  refine oneStrengthExact (scattered B) (c := fun _ => ()) (w := fun _ => 1)
    (D := Icc (-Real.log 10) (Real.log 10)) (ε := fun i ω => ω i) (σ := fun _ => 1 / 2)
    (y := fun ω => sixLives m (ω 0)) (found := fun ω j => ⨅ δ : Icc (-Real.log 10) (Real.log 10),
      rest (together heatOf stressOf 0 straight ∅ j δ) (select heatOf j (sixLives m (ω 0))))
    (β := fun _ _ p => if p = (0, 0) then 10 else -5) (κ := fun _ _ _ => 0) (m := fun _ => m)
    (by decide) (by decide) (fun _ _ => rfl) (fun _ _ => zero_le_one)
    (fun i => measurable_pi_apply i) (iIndepFun_pi (X := fun _ r => r) fun _ => aemeasurable_id)
    (fun i => by rw [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ 0).map_eq])
    (fun _ j hj => ?_) (fun _ => by norm_num) (fun ω i => ?_)
    (fun ω j _ δ hδ => ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact rest_nonneg _ _⟩
      (⟨δ, hδ⟩ : Icc (-Real.log 10) (Real.log 10))) (by norm_num)
  · rw [Finset.mem_singleton.1 hj]; exact hm
  · simp only [lnLife, straight, sixLives]
    rw [Finset.sum_insert (by decide)]
    simp
    ring

/-- The second heat has the higher strength, by a factor of e = 2.7. -/
theorem Example.exampleExact_applied : (scattered 999).real {ω | pValue
      ((∑ j ∈ onePair, 1 * ⨅ δ : Icc (-Real.log 10) (Real.log 10),
          rest (together heatOf stressOf 0 straight ∅ j δ)
            (select heatOf j (sixLives ![0, 1] (ω 0)))) /
        rest (own heatOf stressOf 0 straight) (sixLives ![0, 1] (ω 0)))
      (fun b => partsRatio onePair (fun _ => 1) (select heatOf) (leastOf heatOf stressOf 0 straight ∅)
        (own heatOf stressOf 0 straight) (ω b.succ)) ≤ 0.01} ≤ 0.01 := by
  refine exampleExact 999 ?_
  have h : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, sub_zero, mem_Icc]
  exact ⟨by linarith, h⟩

/-- Three normal values, each predicted by the mean of the others (Theorem 16). -/
theorem Example.newComposition_applied : ∫ x : Fin 3 → ℝ, (∑ i, (x i - (∑ j, x j - x i) / 2) ^ 2) / (Fintype.card (Fin 3) : ℝ)
    ∂(normal 3) = ∫ x : Fin 3 → ℝ, (x 2 - (∑ j, x j - x 2) / 2) ^ 2 ∂(normal 3) := by
  have one : ∀ i, MemLp (fun x : Fin 3 → ℝ => x i) 2 (normal 3) := fun i =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) i)
  refine newComposition (normal 3) (Z := fun x => x)
    (loss := fun x i => (x i - (∑ j, x j - x i) / 2) ^ 2) measurable_id (fun i => by fun_prop)
    (fun σ => by rw [normal_perm]; exact Measure.map_id.symm)
    (fun σ z i => by rw [Equiv.sum_comp σ z]) (fun i => ?_) 2
  have all : MemLp (fun x : Fin 3 → ℝ => ∑ j, x j) 2 (normal 3) :=
    memLp_finsetSum _ fun j _ => one j
  have := ((one i).sub ((all.sub (one i)).const_mul (1 / 2))).integrable_sq
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

/-- Truth and error independent and normal, prediction 0 (Theorem 17). -/
theorem Example.largestPossible_applied : ∫ ω : ℝ × ℝ, (ω.1 + ω.2 - 0) ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
    ∫ ω : ℝ × ℝ, (ω.1 - 0) ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) +
      ∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine largestPossible _ ?_ ?_ ?_
  · simp only [sub_zero]
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving measurePreserving_fst
  · exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving measurePreserving_snd
  · simp only [sub_zero]
    rw [integral_prod_mul (fun x : ℝ => x) fun y : ℝ => y, integral_id_gaussianReal, zero_mul]

/-- Two grades with two compositions each. The values 0, 0, 1, 1 depend on the grade only. The other
composition of the grade predicts every value exactly, and the fraction is 1. If the whole grade is left
out, the prediction is the value of the other grade, and the fraction is 0. So a large fraction for
compositions left out says nothing about a new grade. -/
theorem Example.share_limits : share 1 ![0, 0, 1, 1] ![0, 0, 1, 1] (others 1 ![0, 0, 1, 1]) = 1 ∧
    share 1 ![0, 0, 1, 1] ![1, 1, 0, 0] ![1, 1, 0, 0] = 0 := by
  constructor
  · simp [share]
  · simp [share, Fin.sum_univ_four]; norm_num

/-- Against the mean of the others, a prediction with half the error of the reference is better, and its
error is smaller by 50 % (Theorem 14). -/
theorem Example.shareIff_applied : 0 < share 1 ![0, 2] ![1, 1] ![2, 0] ∧
    0.5 ≤ 1 - √(1 - share 1 ![0, 2] ![1, 1] ![2, 0]) := by
  have h := shareIff (w := 1) (v := ![0, 2]) (guess := ![1, 1]) (reference := ![2, 0]) (g := 0.5)
    (by simp)
  refine ⟨h.1.2 (by norm_num [Fin.sum_univ_two]), h.2.2 ?_⟩
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by simp)]
  norm_num [Fin.sum_univ_two]

/-- Two compositions: the part that is not predicted is four times as large if it is referred to the
variance (Theorem 15). For 43, 23 and 17 compositions the factor is 1.05, 1.09 and 1.13. -/
theorem Example.shareOfVariance_applied : 1 - share (fun _ : Fin 2 => 1) ![0, 1] ![0, 1 / 2] (fun _ => mean (fun _ => 1) ![0, 1]) =
    (2 / (2 - 1)) ^ 2 * (1 - share (fun _ : Fin 2 => 1) ![0, 1] ![0, 1 / 2]
      (others (fun _ => 1) ![0, 1])) := by
  simpa using shareOfVariance (w := fun _ : Fin 2 => 1) (v := ![0, 1]) (guess := ![0, 1 / 2])
    one_ne_zero (fun _ => rfl) (by simp)

/-- The values are equal to the second parameter. The first has no effect of its own, is correlated with the
second, and its slope is -1/2 (Theorem 18). -/
theorem Example.singleParameter_applied : slope 1 ![-1, -1, 1, 1] ![1, 1, -1, 1] = -1 / 2 := by
  have h := singleParameter (w := 1) (c₁ := ![-1, -1, 1, 1]) (c₂ := ![1, 1, -1, 1])
    (v := ![1, 1, -1, 1]) (e := 0) (a := 0) (b₁ := 0) (b₂ := 1) (by simp)
    (by simp [cov, mean, Fin.sum_univ_four]; norm_num) (by simp)
  rw [h]
  simp [cov, mean, Fin.sum_univ_four]
  norm_num

/-- Four tests at the stresses -1, 0, 0, 1 with the values 0, 0, 1, 1. The line through them has the smallest
sum of squares (Theorem 19). -/
theorem Example.sharesOfVariance_applied : share 1 ![0, 0, 1, 1] ![0, 1 / 2, 1 / 2, 1] (fun _ => mean 1 ![0, 0, 1, 1]) ∈
    Icc (0 : ℝ) 1 := by
  refine (sharesOfVariance (S := Submodule.span ℝ {fun _ => 1, ![-1, 0, 0, 1]})
    (Submodule.subset_span (by simp)) ?_ ?_ ?_).2.2
  · refine Submodule.mem_span_pair.2 ⟨1 / 2, 1 / 2, ?_⟩
    funext i; fin_cases i <;> norm_num
  · intro q hq
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hq
    simp [Fin.sum_univ_four]
    nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2)]
  · simp [mean, Fin.sum_univ_four]; norm_num

/-- The same four tests. Stress alone gives a share of 1/2. The first two tests are of one heat and the last
two of another, and the heat alone gives a share of 1. So the remainder of the first share is not the share
of the heat, if the heats were tested at different stresses. -/
theorem Example.share_half : share 1 ![0, 0, 1, 1] ![0, 1 / 2, 1 / 2, 1] (fun _ => mean 1 ![0, 0, 1, 1]) = 1 / 2 ∧
    share 1 ![0, 0, 1, 1] (fun i => ![0, 1] ((![0, 0, 1, 1] : Fin 4 → Fin 2) i))
      (fun _ => mean 1 ![0, 0, 1, 1]) = 1 := by
  constructor
  · simp [share, mean, Fin.sum_univ_four]; norm_num
  · simp [share, Fin.sum_univ_four]

/-- A constant and a line fitted to the values 0 and 2 at the stresses 0 and 1, with the sum of squares in
the place of the likelihood (Theorem 20). -/
theorem Example.largerModel_applied (a : ℝ) : (0 - (0 + 0 * 2 : ℝ)) ^ 2 + (2 - (0 + 1 * 2)) ^ 2 ≤ (0 - a) ^ 2 + (2 - a) ^ 2 :=
  largerModel (f := fun a : ℝ => (0 - a) ^ 2 + (2 - a) ^ 2)
    (g := fun c : ℝ × ℝ => (0 - (c.1 + 0 * c.2)) ^ 2 + (2 - (c.1 + 1 * c.2)) ^ 2)
    (embed := fun a => (a, 0)) (best := (0, 2)) (fun a => by ring)
    (fun c => by norm_num; positivity) a

/-- 709 tests and ten constants in each of two models: the difference of AICc is that of the deviances
(Theorem 21). -/
theorem Example.aiccDifference_applied : aicc 1340 709 10 - aicc 1409 709 10 = -69 :=
  ((aiccDifference 1340 1409 709 10 10).2 rfl).trans (by norm_num)

end Examples

end StatisticalInference
