module

public import CrackLife.Growth
public import CrackLifeNotes.OneStep

/-!
# Growth of cracks in many steps

* `uneven`, `high`: estimates of the creep power with errors, and what the sum of the slopes makes
  of them.
* `falling_slopes`: for slopes that fall, the sum of `Growth.life` can exceed the time.
* `partition_error`, `sum_le_integral`: how far the sum lies below the exact time.
* `step_error`: the same error for a crack tip parameter that is a power of the uncut share.
* `root_le`, `le_root`: bounds of powers with a fraction as exponent, for the numbers of the text.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-- The mean of `(1+2e)^(-q)` and `(1-2e)^(-q)` is above 1. -/
theorem uneven {q e : ℝ} (hq : 0 < q) (e0 : 0 < e) (e1 : e < 1 / 2) :
    1 < ((1 + 2 * e) ^ (-q) + (1 - 2 * e) ^ (-q)) / 2 := by
  have a := tangent_lt hq (y := 1 + 2 * e) (by linarith) (by linarith)
  have b := tangent_lt hq (y := 1 - 2 * e) (by linarith) (by linarith)
  linarith

/-- The estimates of the next theorem: exact at the start and at the end, too high in the middle. -/
def high (a c e Ω₀ : ℝ) (i : ℕ) : ℝ :=
  Ω₀ + c * a * if i = 0 then 0 else if i = 1 then 1 / 2 + e else 1

/-- **`Growth.life` is false without the condition that the slopes do not fall.** A front at the
constant `C* = c` grows by the area `a`. The estimate in the middle is too high by `e c a`. All
other conditions of `Growth.life` hold. The sum over the two steps is longer than the true time `T`.
-/
theorem falling_slopes {D q S T c e : ℝ} (hD : 0 < D) (hq : 0 < q) (hS : 0 < S) (hT : 0 < T)
    (hc : 0 < c) (e0 : 0 < e) (e1 : e < 1 / 2) :
    let g := steady D q S T c hD.le hS.le hc
    let a := g.area T
    let α : ℕ → ℝ := fun i => i * (a / 2)
    let U := high a c e (g.Ω 0)
    let p : ℕ → ℝ := fun i => if i = 0 then c * (1 + 2 * e) else c * (1 - 2 * e)
    α 0 = 0 ∧ StrictMono α ∧ α 2 ≤ g.area T ∧ U 0 ≤ g.Ω 0 ∧
      (∀ i < 2, ∀ t ∈ Icc 0 T, g.area t = α (i + 1) → g.Ω t ≤ U (i + 1)) ∧
      (∀ i < 2, 0 < p i) ∧ (∀ i < 2, p i * (α (i + 1) - α i) = U (i + 1) - U i) ∧
      D * S * T < ∑ i ∈ Finset.range 2, (α (i + 1) - α i) * p i ^ (-q) := by
  intro g a α U p
  have ha : a = S * (D * c ^ q) * T := steady_area hD.le hS.le hc hT.le
  have a0 : 0 < a := by
    rw [ha]
    positivity
  have hΩ : ∀ t ∈ Icc 0 T, g.Ω t = g.Ω 0 + c * g.area t := by
    intro t ht
    rw [show g.area t = S * (D * c ^ q) * t from steady_area hD.le hS.le hc ht.1]
    change S * (c * (D * c ^ q)) * t = S * (c * (D * c ^ q)) * 0 + _
    ring
  refine ⟨by simp [α], fun i j h => ?_, ?_, by simp [U, high], ?_, ?_, ?_, ?_⟩
  · have : (i : ℝ) < j := by exact_mod_cast h
    exact mul_lt_mul_of_pos_right this (by positivity)
  · simp only [α]
    push_cast
    linarith
  · intro i hi t ht h
    rw [hΩ t ht, h]
    have k := mul_pos hc a0
    interval_cases i <;> simp [α, U, high] <;> nlinarith
  · intro i hi
    interval_cases i <;> simp only [p] <;> norm_num <;> nlinarith
  · intro i hi
    interval_cases i <;> simp [α, U, p, high] <;> ring
  · have u := uneven hq e0 e1
    have cq : 0 < c ^ q := by positivity
    have e2 : ∑ i ∈ Finset.range 2, (α (i + 1) - α i) * p i ^ (-q)
        = D * S * T * (((1 + 2 * e) ^ (-q) + (1 - 2 * e) ^ (-q)) / 2) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, α, p]
      norm_num
      rw [Real.mul_rpow hc.le (by linarith), Real.mul_rpow hc.le (by linarith), ha,
        Real.rpow_neg hc.le]
      field_simp
      ring
    rw [e2]
    have : 0 < D * S * T := by positivity
    nlinarith

/-- The width of a step, if all steps are equal. -/
theorem step_width (i : ℕ) (w : ℝ) : ((i + 1 : ℕ) : ℝ) * w - i * w = w := by
  push_cast
  ring

/-- **Error of the sum over steps.** `C` is the crack tip parameter of a front as a function of the
grown area. It is continuous and does not fall. `p i` is its mean value in step `i`, and no step is
longer than `δ`. Then the sum of `Growth.life` differs from the integral, which is `D S` times the
true time, by at most `δ (C(0)^(-q) - C(A)^(-q))`. -/
theorem partition_error {q A δ : ℝ} {C : ℝ → ℝ} (hq : 0 < q) (hC : ContinuousOn C (Icc 0 A))
    (mono : MonotoneOn C (Icc 0 A)) (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α)
    (αk : α k = A) (pos : 0 < C 0) (step : ∀ i < k, α (i + 1) - α i ≤ δ)
    (mean : ∀ i < k, p i * (α (i + 1) - α i) = ∫ x in α i..α (i + 1), C x) :
    |∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) - ∫ x in (0 : ℝ)..A, C x ^ (-q)|
      ≤ δ * (C 0 ^ (-q) - C A ^ (-q)) := by
  have A0 : 0 ≤ A := by
    rw [← αk, ← α0]
    exact αm.monotone (Nat.zero_le k)
  have mem : ∀ i ≤ k, α i ∈ Icc 0 A := fun i hi =>
    ⟨α0.symm.trans_le (αm.monotone (Nat.zero_le i)), (αm.monotone hi).trans_eq αk⟩
  have cpos : ∀ x ∈ Icc 0 A, 0 < C x := fun x hx => pos.trans_le (mono ⟨le_rfl, A0⟩ hx hx.1)
  have cf : ContinuousOn (fun x => C x ^ (-q)) (Icc 0 A) :=
    hC.rpow_const fun x hx => Or.inl (cpos x hx).ne'
  have anti : ∀ x ∈ Icc 0 A, ∀ y ∈ Icc 0 A, x ≤ y → C y ^ (-q) ≤ C x ^ (-q) := fun x hx y hy h =>
    Real.rpow_le_rpow_of_nonpos (cpos x hx) (mono hx hy h) (by linarith)
  have sub : ∀ i < k, Icc (α i) (α (i + 1)) ⊆ Icc 0 A := fun i hi =>
    Icc_subset_Icc (mem i hi.le).1 (mem (i + 1) hi).2
  have iv : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 A) → ∀ i < k,
      IntervalIntegrable f volume (α i) (α (i + 1)) := by
    intro f hf i hi
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (αm (Nat.lt_succ_self i)).le]
    exact hf.mono (sub i hi)
  have bound : ∀ (f : ℝ → ℝ) (l u : ℝ), ContinuousOn f (Icc 0 A) → ∀ i < k,
      (∀ x ∈ Icc (α i) (α (i + 1)), l ≤ f x ∧ f x ≤ u) →
      l * (α (i + 1) - α i) ≤ ∫ x in α i..α (i + 1), f x ∧
        ∫ x in α i..α (i + 1), f x ≤ u * (α (i + 1) - α i) := by
    intro f l u hf i hi h
    have le := (αm (Nat.lt_succ_self i)).le
    have h1 := intervalIntegral.integral_mono_on le (intervalIntegrable_const (c := l))
      (iv f hf i hi) fun x hx => (h x hx).1
    have h2 := intervalIntegral.integral_mono_on le (iv f hf i hi)
      (intervalIntegrable_const (c := u)) fun x hx => (h x hx).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1 h2
    exact ⟨h1, h2⟩
  have total : ∑ i ∈ Finset.range k, ∫ x in α i..α (i + 1), C x ^ (-q)
      = ∫ x in (0 : ℝ)..A, C x ^ (-q) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i hi => iv _ cf i hi, α0, αk]
  rw [← total, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have tele : ∑ i ∈ Finset.range k, δ * (C (α i) ^ (-q) - C (α (i + 1)) ^ (-q))
      = δ * (C 0 ^ (-q) - C A ^ (-q)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => C (α i) ^ (-q)), α0, αk]
  rw [← tele]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h0 : 0 < α (i + 1) - α i := by linarith [αm (Nat.lt_succ_self i)]
  have m0 := mem i hi.le
  have m1 := mem (i + 1) hi
  have c0 := cpos _ m0
  have bC := bound C (C (α i)) (C (α (i + 1))) hC i hi fun x hx =>
    ⟨mono m0 (sub i hi hx) hx.1, mono (sub i hi hx) m1 hx.2⟩
  rw [← mean i hi] at bC
  have pl : C (α i) ≤ p i := le_of_mul_le_mul_right bC.1 h0
  have pu : p i ≤ C (α (i + 1)) := le_of_mul_le_mul_right bC.2 h0
  have fu : p i ^ (-q) ≤ C (α i) ^ (-q) := Real.rpow_le_rpow_of_nonpos c0 pl (by linarith)
  have fl : C (α (i + 1)) ^ (-q) ≤ p i ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos (c0.trans_le pl) pu (by linarith)
  have bf := bound _ (C (α (i + 1)) ^ (-q)) (C (α i) ^ (-q)) cf i hi fun x hx =>
    ⟨anti x (sub i hi hx) _ m1 hx.2, anti _ m0 x (sub i hi hx) hx.1⟩
  have d0 : 0 ≤ C (α i) ^ (-q) - C (α (i + 1)) ^ (-q) := by linarith
  have st := step i hi
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right st d0, mul_le_mul_of_nonneg_left fu h0.le,
    mul_le_mul_of_nonneg_left fl h0.le, bf.1, bf.2]

/-- **The sum of `Growth.life` is at most the integral.** `p i` is the mean value of `C` in step
`i`. -/
theorem sum_le_integral {q A : ℝ} {C : ℝ → ℝ} (hq : 0 < q) (hC : ContinuousOn C (Icc 0 A))
    (pos : ∀ x ∈ Icc 0 A, 0 < C x) (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α)
    (αk : α k = A) (mean : ∀ i < k, p i * (α (i + 1) - α i) = ∫ x in α i..α (i + 1), C x) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ ∫ x in (0 : ℝ)..A, C x ^ (-q) := by
  have sub : ∀ i < k, Icc (α i) (α (i + 1)) ⊆ Icc 0 A := fun i hi =>
    Icc_subset_Icc (α0.symm.trans_le (αm.monotone (Nat.zero_le i)))
      ((αm.monotone hi).trans_eq αk)
  have cf : ContinuousOn (fun x => C x ^ (-q)) (Icc 0 A) :=
    hC.rpow_const fun x hx => Or.inl (pos x hx).ne'
  rw [← αk, ← α0, ← intervalIntegral.sum_integral_adjacent_intervals fun i hi => ?_]
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have lt := αm (Nat.lt_succ_self i)
    have h := mean_le hq lt (hC.mono (sub i hi)) fun x hx => pos x (sub i hi hx)
    have e : (∫ x in α i..α (i + 1), C x) / (α (i + 1) - α i) = p i := by
      rw [← mean i hi]
      exact mul_div_cancel_right₀ _ (sub_pos.2 lt).ne'
    rwa [Nat.succ_eq_add_one, e] at h
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (αm (Nat.lt_succ_self i)).le]
    exact cf.mono (sub i hi)

/-- A root between two numbers, from whole powers. -/
theorem root_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (a b : ℕ) (hb : b ≠ 0) (h : x ^ a ≤ r ^ b) :
    x ^ ((a : ℝ) / b) ≤ r := by
  rwa [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast,
    Real.rpow_inv_le_iff_of_pos (by positivity) hr (by positivity), Real.rpow_natCast]

/-- The same from below. -/
theorem le_root {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (a b : ℕ) (hb : b ≠ 0) (h : r ^ b ≤ x ^ a) :
    r ≤ x ^ ((a : ℝ) / b) := by
  rwa [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast,
    Real.le_rpow_inv_iff_of_pos hr (by positivity) (by positivity), Real.rpow_natCast]

/-- **Exercise on many steps.** `C` rises from `c` to `10 c`, and the growth `A` is divided into `k`
equal steps. With `q = 0.85` the sum is below the time by at most `0.86 T₀ / k`, where
`T₀ = A / (D S c^q)`. -/
theorem step_error {A D S c : ℝ} {C : ℝ → ℝ} (hA : 0 < A) (hD : 0 < D) (hS : 0 < S) (hc : 0 < c)
    (hC : ContinuousOn C (Icc 0 A)) (mono : MonotoneOn C (Icc 0 A)) (c0 : C 0 = c)
    (c1 : C A = 10 * c) (k : ℕ) (hk : 0 < k) (p : ℕ → ℝ)
    (mean : ∀ i < k, p i * (A / k) = ∫ x in i * (A / k)..(i + 1 : ℕ) * (A / k), C x) :
    (∫ x in (0 : ℝ)..A, C x ^ (-(0.85 : ℝ))) / (D * S)
        - (∑ i ∈ Finset.range k, A / k * p i ^ (-(0.85 : ℝ))) / (D * S)
      ≤ 0.86 * (A / (D * S * c ^ (0.85 : ℝ))) / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := partition_error (q := 0.85) (δ := A / k) (by norm_num) hC mono k
    (fun i => i * (A / k)) p (by simp)
    (fun i j h => mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity)) (by field_simp)
    (hc.trans_eq c0.symm) (fun i _ => (step_width i _).le) fun i hi => by
      rw [step_width]
      exact mean i hi
  simp only [step_width] at h
  have n : (0.14 : ℝ) ≤ 10 ^ (-(0.85 : ℝ)) := by
    have := root_le (x := 10) (r := 50 / 7) (by norm_num) (by norm_num) 17 20 (by norm_num)
      (by norm_num)
    rw [Real.rpow_neg (by norm_num), show (0.14 : ℝ) = (50 / 7 : ℝ)⁻¹ by norm_num]
    refine inv_anti₀ (by positivity) (le_trans (le_of_eq ?_) this)
    norm_num
  have e : C 0 ^ (-(0.85 : ℝ)) - C A ^ (-(0.85 : ℝ))
      = (1 - 10 ^ (-(0.85 : ℝ))) * (c ^ (0.85 : ℝ))⁻¹ := by
    rw [c0, c1, Real.mul_rpow (by norm_num) hc.le, ← Real.rpow_neg hc.le]
    ring
  rw [e] at h
  have g := (abs_le.1 h).1
  have cq : 0 < c ^ (0.85 : ℝ) := by positivity
  rw [← sub_div, div_le_iff₀ (by positivity)]
  calc _ ≤ A / k * ((1 - 10 ^ (-(0.85 : ℝ))) * (c ^ (0.85 : ℝ))⁻¹) := by linarith
    _ ≤ A / k * (0.86 * (c ^ (0.85 : ℝ))⁻¹) := by
        gcongr
        linarith
    _ = _ := by field_simp

end CrackLifeNotes
