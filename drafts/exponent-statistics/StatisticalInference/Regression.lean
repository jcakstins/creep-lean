module

public import Mathlib

/-!
# The regression equation

All statements hold at one temperature. `x` is the logarithm of the stress divided by the reference
stress `exp x0` of the program, the geometric mean of the stresses of the group. `P` is the common
curve at this temperature, as a function of the reduced stress `u = (1 + d) (x - m)`. The constant
`c` stands for `k + q z` and is zero if `k = 0` at the reference temperature, where `z = 0`.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace StatisticalInference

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

/-- **Equal life.** The life decreases with the reduced stress on `S`, which contains the reduced
stresses of both tests, and both heats have the same `c`. Then two heats have the same life if and
only if they have the same reduced stress, and there their exponents have the ratio `(1 + dB) / (1 +
dA)`. Against the average heat, `d` is the relative difference of the exponent. -/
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

/-- **Strength at a given life.** `x` is the stress at which the heat has the life that the average
heat has at the stress `y`, both as logarithms. Then the logarithm of the strength ratio is `m - y d
/ (1 + d)`. It is `m` only at the life that the average heat has at the reference stress. -/
theorem strengthAtLife {P : ℝ → ℝ} {S : Set ℝ} {m d x y : ℝ} (hP : StrictAntiOn P S)
    (hd : 0 < 1 + d) (hx : (1 + d) * (x - m) ∈ S) (hy : y ∈ S) (same : lnLife P 0 m d x = P y) :
    x - y = m - y * (d / (1 + d)) := by
  have h : (1 + d) * (x - m) = y := hP.injOn hx hy (by simpa [lnLife] using same)
  have h1 : x - m = y / (1 + d) := by rw [eq_div_iff hd.ne']; linarith
  have h2 : y / (1 + d) = y - y * (d / (1 + d)) := by field_simp; ring
  linarith

/-- **One strength.** With `k = 0`, the strength ratio of a heat is the same at every life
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

/-- **Equal stress.** In the regression without `m`, the exponent of a heat is `1 + d` times that of
the average heat at the reference stress `x = 0`. At another stress it differs from this by at most
`(1 + d) L |d x|`, where `L` is the largest change of the common exponent per unit of `x`. -/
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

/-- **Rate of the difference.** For a small `d` the relative difference of the exponent at equal
stress is `d (1 + x n' / n)`, with the exponent `n` and its derivative `n'` of the common curve at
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

/-- **Factor on time.** In the regression without `m`, a heat differs from the average heat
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

/-- **Constant exponent.** If the common exponent `n` is constant, two sets of heat constants give
the same life at every stress if and only if they agree in `n (1 + d)` and in `k + n (1 + d) m`.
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

/-- **Change of the reference stress.** If the reference stress is multiplied by `exp b`, `x`
becomes `x - b`. The life of every heat is then described by the same common curve, shifted by `b`,
with the same constants `c` and `d` and another `m`. The new `m` contains `d`. -/
theorem otherReference {P : ℝ → ℝ} {c m d b x : ℝ} (hd : d ≠ -1) :
    lnLife P c m d x = lnLife (fun u => P (u + b)) c (m - d / (1 + d) * b) d (x - b) := by
  have h : 1 + d ≠ 0 := fun h => hd (by linarith)
  unfold lnLife
  congr 2
  field_simp
  ring

/-- Heats without a factor on strength, `m = 0`, have different values of the new `m` if their `d`
are different. The new `m` is then not independent of `d`. -/
theorem otherReferenceDiffers {d d' b : ℝ} (hb : b ≠ 0) (hd : d ≠ -1) (hd' : d' ≠ -1) :
    0 - d / (1 + d) * b = 0 - d' / (1 + d') * b ↔ d = d' := by
  have h : 1 + d ≠ 0 := fun h => hd (by linarith)
  have h' : 1 + d' ≠ 0 := fun h => hd' (by linarith)
  rw [sub_right_inj, mul_left_inj' hb, div_eq_div_iff h h']
  constructor <;> intro e <;> linarith

lemma exponentExp (u : ℝ) : exponent (fun u => -Real.exp u) u = Real.exp u := by
  unfold exponent
  rw [deriv.fun_neg, Real.deriv_exp, neg_neg]

/-- **Basis of comparison.** There is a common curve with an exponent that increases with stress,
and a stronger heat, for which the exponent is smaller than that of the average heat at equal stress
and larger at equal life, at every life. -/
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

/-- At a low stress a heat with any `d > 0` can have a smaller exponent than the average heat at
equal stress, although it has the larger one at the reference stress. -/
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

/-- **Strength that depends on temperature.** Here `z` is the temperature variable. There is a heat
with one strength at each temperature, constant in time, whose lives no regression equation with one
factor on time `k`, one strength `m` and one activation energy `q` describes. The exponent depends
on stress. So a rejection of that equation with tests at several temperatures does not show that the
strength changes with time. -/
theorem strengthWithTemperature : ∃ (P : ℝ → ℝ) (s : ℝ → ℝ), StrictAnti P ∧
    ¬ ∃ k m q : ℝ, ∀ x z, lnLife P 0 (s z) 0 x = lnLife P (k + q * z) m 0 x := by
  refine ⟨fun u => -Real.exp u, fun z => z, fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h), ?_⟩
  rintro ⟨k, m, q, h⟩
  simp only [lnLife, add_zero, one_mul] at h
  -- the change between the stresses 0 and 1 is free of `k` and `q`, and differs between
  -- `z = 0` and `z = 1`
  have h1 := h 0 0
  have h2 := h 1 0
  have h3 := h 0 1
  have h4 := h 1 1
  simp only [sub_self, sub_zero, Real.exp_zero] at h1 h2 h3 h4
  have e1 := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  have e2 : Real.exp (0 - 1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have e3 : Real.exp (0 - 1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- **Different activation energies.** Common curve `- exp u`. A heat with the strength and the
exponent constant zero has another constant `c = q z` than the average heat. Where both have the
same life, its exponent is larger by `c`, and the ratio of the stresses, `1 + c exp (-y)`, depends
on the life. So `d = 0` does not mean equal exponents at equal life, or one strength at all lives,
if `c` is not the same. -/
theorem differentEnergies {c x y : ℝ}
    (same : lnLife (fun u => -Real.exp u) c 0 0 x = lnLife (fun u => -Real.exp u) 0 0 0 y) :
    exponent (lnLife (fun u => -Real.exp u) c 0 0) x =
        exponent (lnLife (fun u => -Real.exp u) 0 0 0) y + c ∧
      Real.exp (x - y) = 1 + c * Real.exp (-y) := by
  simp only [lnLife, add_zero, one_mul, sub_zero] at same
  have h : Real.exp x = Real.exp y + c := by linarith
  refine ⟨by simp [exponentOfHeat, exponentExp, h], ?_⟩
  rw [sub_eq_add_neg, Real.exp_add, h, add_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

end StatisticalInference
