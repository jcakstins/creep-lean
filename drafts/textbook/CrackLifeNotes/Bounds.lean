module

public import CrackLife.CreepPower

/-!
# Bounds of the creep power from a stress and from a motion

Every stress in equilibrium gives an upper bound of the creep power, and every motion gives a lower
bound. The integrands are convex, which the rules for the integrals need.

* `dissipation`, `power_le`: the dissipation per volume, and the inequality at one point.
* `velocity_bound_ae`, `velocity_bound`: the lower bound from a motion that keeps the volume.
* `norton_convex`, `dissipation_convex`: both integrands are convex.
* `best_multiple`, `best_multiple_greatest`: the best multiple of a motion.
* `balance_ratio`: a test of the rise of the creep power that a calculation reports.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-! ## The dissipation and the lower bound -/

/-- Creep power per volume as a function of the strain rate. -/
def dissipation (A n : ℝ) (e : Tensor) : ℝ :=
  n / (n + 1) * A ^ (-(1 / n)) * (√(2 / 3) * ‖e‖) ^ ((n + 1) / n)

/-- The definition of `dissipation`, as an equation. -/
theorem dissipation_eq {A n : ℝ} (e : Tensor) : dissipation A n e
    = n / (n + 1) * A ^ (-(1 / n)) * (√(2 / 3) * ‖e‖) ^ ((n + 1) / n) := rfl

/-- At one point, for every stress and every strain rate that keeps the volume. -/
theorem power_le {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (s e : Tensor) (h : trace e = 0) :
    inner ℝ s e ≤ norton A n s + dissipation A n e := by
  set y := √(2 / 3) * ‖e‖ with hy
  have y0 : 0 ≤ y := by positivity
  have h1 : inner ℝ s e ≤ mises s * y := inner_le_mises s e h
  have d0 : 0 ≤ y / A := by positivity
  have yo := mul_le_mul_of_nonneg_left
    (young_two hn (mises_nonneg s) (Real.rpow_nonneg d0 (1 / n))) hA.le
  rw [← Real.rpow_mul d0, ← Real.rpow_mul d0, one_div_mul_cancel hn.ne', Real.rpow_one,
    show 1 / n * (n + 1) = (n + 1) / n by ring, Real.div_rpow y0 hA.le] at yo
  have pa : A * (A ^ ((n + 1) / n))⁻¹ = A ^ (-(1 / n)) := by
    rw [← Real.rpow_neg hA.le]
    nth_rewrite 1 [← Real.rpow_one A]
    rw [← Real.rpow_add hA]
    congr 1
    field_simp
    ring
  refine h1.trans ?_
  have l : A * (mises s * (y / A)) = mises s * y := by field_simp
  rw [l] at yo
  refine yo.trans (le_of_eq ?_)
  rw [norton, dissipation, ← pa, ← hy]
  ring

/-- A lower bound from a motion, where the volume is kept at almost every point. -/
theorem velocity_bound_ae {B : Type*} [MeasurableSpace B] {vol : Measure B}
    {K : Set (Motion B Tensor)} {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {m : Motion B Tensor}
    (hm : m ∈ K) (keep : ∀ᵐ x ∂vol, trace (m.rate x) = 0)
    (hi : Integrable (fun x => dissipation A n (m.rate x)) vol)
    (hne : (powers vol (norton A n) K).Nonempty) :
    m.load - ∫ x, dissipation A n (m.rate x) ∂vol ≤ creepPower vol (norton A n) K := by
  refine le_csInf hne ?_
  rintro e ⟨σ, hb, h, rfl⟩
  obtain ⟨h1, h2⟩ := hb m hm
  rw [← h2, sub_le_iff_le_add, ← integral_add h hi]
  refine integral_mono_ae h1 (h.add hi) ?_
  filter_upwards [keep] with x hx using power_le hA hn (σ x) _ hx

/-- **Lower bound of the creep power.** Every motion `m` that the body can make and that keeps the
volume at every point gives a lower bound. -/
theorem velocity_bound {B : Type*} [MeasurableSpace B] {vol : Measure B} {K : Set (Motion B Tensor)}
    {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {m : Motion B Tensor} (hm : m ∈ K)
    (keep : ∀ x, trace (m.rate x) = 0) (hi : Integrable (fun x => dissipation A n (m.rate x)) vol)
    (hne : (powers vol (norton A n) K).Nonempty) :
    m.load - ∫ x, dissipation A n (m.rate x) ∂vol ≤ creepPower vol (norton A n) K :=
  velocity_bound_ae hA hn hm (Filter.Eventually.of_forall keep) hi hne

/-! ## Convexity -/

/-- The deviator is linear. -/
theorem dev_comb (a b : ℝ) (s t : Tensor) : dev (a • s + b • t) = a • dev s + b • dev t := by
  ext i
  simp only [dev, trace, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split <;> ring

theorem dev_cont : Continuous dev := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  unfold trace
  split_ifs <;> fun_prop

/-- The equivalent stress is convex. -/
theorem mises_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s t : Tensor) :
    mises (a • s + b • t) ≤ a * mises s + b * mises t := by
  unfold mises
  rw [dev_comb]
  have := norm_add_le (a • dev s) (b • dev t)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
  calc _ ≤ √(3 / 2) * (a * ‖dev s‖ + b * ‖dev t‖) := by gcongr
    _ = _ := by ring

/-- A power above 1 of a function that is convex and not negative is convex. -/
theorem power_comb {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) {g : Tensor → ℝ} (g0 : ∀ s, 0 ≤ g s)
    (h : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ s t, g (a • s + b • t) ≤ a * g s + b * g t) :
    ConvexOn ℝ univ fun s => c * g s ^ p := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  have j := (convexOn_rpow hp).2 (mem_Ici.2 (g0 s)) (mem_Ici.2 (g0 t)) ha hb hab
  simp only [smul_eq_mul] at j ⊢
  calc c * g (a • s + b • t) ^ p ≤ c * (a * g s + b * g t) ^ p := by
        have := g0 (a • s + b • t)
        have := h a b ha hb s t
        gcongr
    _ ≤ c * (a * g s ^ p + b * g t ^ p) := by gcongr
    _ = _ := by ring

/-- The creep power per volume is convex in the stress. -/
theorem norton_convex {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) : ConvexOn ℝ univ (norton A n) := by
  have := power_comb (p := n + 1) (c := A / (n + 1)) (by linarith) (by positivity) mises_nonneg
    fun a b ha hb s t => mises_comb ha hb s t
  refine this.congr fun s _ => ?_
  simp only [norton]
  ring

/-- The dissipation per volume is convex in the strain rate. -/
theorem dissipation_convex {A n : ℝ} (hA : 0 < A) (hn : 0 < n) :
    ConvexOn ℝ univ (dissipation A n) := by
  refine power_comb ?_ (by positivity) (fun s => by positivity) fun a b ha hb s t => ?_
  · rw [le_div_iff₀ hn]
    linarith
  have := norm_add_le (a • s) (b • t)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
  calc _ ≤ √(2 / 3) * (a * ‖s‖ + b * ‖t‖) := by gcongr
    _ = _ := by ring

theorem norton_cont {A n : ℝ} (hn : 0 < n) : Continuous (norton A n) := by
  unfold norton mises
  exact ((continuous_const.mul ((continuous_const.mul dev_cont.norm).rpow_const
    fun _ => Or.inr (by linarith))).div_const _)

theorem dissipation_cont {A n : ℝ} (hn : 0 < n) : Continuous (dissipation A n) := by
  unfold dissipation
  exact continuous_const.mul ((continuous_const.mul continuous_norm).rpow_const
    fun _ => Or.inr (by positivity))

/-- The dissipation grows with the power `(n+1)/n` of the strain rate. -/
theorem dissipation_smul {A n a : ℝ} (ha : 0 ≤ a) (e : Tensor) :
    dissipation A n (a • e) = a ^ ((n + 1) / n) * dissipation A n e := by
  unfold dissipation
  rw [norm_smul, Real.norm_of_nonneg ha, show √(2 / 3) * (a * ‖e‖) = a * (√(2 / 3) * ‖e‖) by ring,
    Real.mul_rpow ha (by positivity)]
  ring

/-! ## The best multiple of a motion -/

/-- **The best multiple of a motion.** `L` is the power of the loads and `D` the dissipation. The
multiple `c` has the dissipation `c^((n+1)/n) D`. At the value of `c` below, the lower bound is that
on the right. -/
theorem best_multiple {n L D : ℝ} (hn : 0 < n) (hL : 0 ≤ L) (hD : 0 < D) :
    let c := (n * L / ((n + 1) * D)) ^ n
    c * L - c ^ ((n + 1) / n) * D = c * L / (n + 1) := by
  intro c
  have x0 : 0 ≤ n * L / ((n + 1) * D) := by positivity
  have e : c ^ ((n + 1) / n) = c * (n * L / ((n + 1) * D)) := by
    simp only [c]
    rw [← Real.rpow_mul x0, show n * ((n + 1) / n) = n + 1 by field_simp,
      Real.rpow_add_one' x0 (by positivity)]
  rw [e]
  field_simp
  ring

/-- No multiple `k ≥ 0` gives a larger value than that of `best_multiple`. -/
theorem best_multiple_greatest {n L D k : ℝ} (hn : 0 < n) (hL : 0 ≤ L) (hD : 0 < D) (hk : 0 ≤ k) :
    k * L - k ^ ((n + 1) / n) * D ≤ (n * L / ((n + 1) * D)) ^ n * L / (n + 1) := by
  have n1 : 0 < n + 1 := by linarith
  set p := (n + 1) / n with hp
  have p0 : 0 < p := by positivity
  have conj : p.HolderConjugate (n + 1) := Real.holderConjugate_iff.2
    ⟨by rw [hp, lt_div_iff₀ hn]; linarith, by rw [hp]; field_simp⟩
  have s0 : 0 < p * D := by positivity
  have r0 : 0 < (p * D) ^ (1 / p) := Real.rpow_pos_of_pos s0 _
  have y := Real.young_inequality_of_nonneg (mul_nonneg hk r0.le) (div_nonneg hL r0.le) conj
  have e0 : k * (p * D) ^ (1 / p) * (L / (p * D) ^ (1 / p)) = k * L := by field_simp
  have e1 : (k * (p * D) ^ (1 / p)) ^ p / p = k ^ p * D := by
    rw [Real.mul_rpow hk r0.le, ← Real.rpow_mul s0.le, one_div_mul_cancel p0.ne', Real.rpow_one]
    field_simp
  have e2 : (L / (p * D) ^ (1 / p)) ^ (n + 1) = (n * L / ((n + 1) * D)) ^ n * L := by
    have a : 1 / p * (n + 1) = n := by
      rw [hp]
      field_simp
    have b : n * L / ((n + 1) * D) = L / (p * D) := by
      rw [hp]
      field_simp
    rw [Real.div_rpow hL r0.le, ← Real.rpow_mul s0.le, a, b, Real.div_rpow hL s0.le,
      Real.rpow_add_one' hL n1.ne']
    ring
  rw [e0, e1, e2] at y
  linarith

/-! ## A test of the energy balance -/

/-- **Test of the energy balance.** `α` is the grown area, `R` the released part of the creep power
and `E` the rise that a calculation reports. The guaranteed time of `Growth.one_step` with `E` is at
most `(R/E)^q` times the true time `T`. If it is `r` times as long, then `R/E` is at least
`r^(1/q)`. -/
theorem balance_ratio {α D S T R E q r : ℝ} (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) (hR : 0 < R)
    (hE : 0 < E) (hq : 0 < q) (h : α ^ (1 + q) ≤ D * S * T * R ^ q) :
    α ^ (1 + q) / (D * S * E ^ q) ≤ T * (R / E) ^ q ∧
      (0 ≤ r → r * T ≤ α ^ (1 + q) / (D * S * E ^ q) → r ^ (1 / q) ≤ R / E) := by
  have a : α ^ (1 + q) / (D * S * E ^ q) ≤ T * (R / E) ^ q := by
    rw [Real.div_rpow hR.le hE.le, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    field_simp
  refine ⟨a, fun r0 hr => ?_⟩
  have b : r ≤ (R / E) ^ q := by
    have := hr.trans a
    rw [mul_comm] at this
    exact le_of_mul_le_mul_left this hT
  have c := Real.rpow_le_rpow r0 b (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one] at c

end CrackLifeNotes
