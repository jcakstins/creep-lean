module

public import Mathlib

/-!
# Creep power of a cracked body

The complementary creep power of a body in steady creep, as the least value over all stress fields
in equilibrium, and the estimates that follow.

* `Motion`, `Balances`, `powers`, `creepPower`: the definition, for any body and any material.
* `creepPower_le`, `le_creepPower`: a stress field gives an upper bound and a motion a lower bound.
* `creepPower_mono`: more cracks never lower the creep power.
* `Tensor`, `mises`, `norton`: stresses in three dimensions and Norton creep.
* `inner_le_mises`, `young_two`: the two inequalities behind every lower bound.
* `tension`, `stretch`, `norton_young`: uniaxial tension and the lower bound that goes with it.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLife

/-! ## The creep power of a cracked body -/

/-- A virtual motion of a body: its strain-rate field, and the power that the loads do in it. -/
structure Motion (B E : Type*) where
  /-- strain rate at each point of the body -/
  rate : B → E
  /-- power of the loads in this motion -/
  load : ℝ

section Body
variable {B E : Type*} [MeasurableSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A stress field is in equilibrium with the loads if its power is that of the loads in every
motion that the cracked body can make. -/
def Balances (vol : Measure B) (K : Set (Motion B E)) (σ : B → E) : Prop :=
  ∀ m ∈ K, Integrable (fun x => inner ℝ (σ x) (m.rate x)) vol ∧
    ∫ x, inner ℝ (σ x) (m.rate x) ∂vol = m.load

/-- The values of `∫ w(σ)` over all stress fields in equilibrium. -/
def powers (vol : Measure B) (w : E → ℝ) (K : Set (Motion B E)) : Set ℝ :=
  {e | ∃ σ, Balances vol K σ ∧ Integrable (fun x => w (σ x)) vol ∧ e = ∫ x, w (σ x) ∂vol}

/-- The complementary creep power in steady creep: the least of these values. It is 0 by convention
if no stress field is in equilibrium. -/
def creepPower (vol : Measure B) (w : E → ℝ) (K : Set (Motion B E)) : ℝ := sInf (powers vol w K)

variable {vol : Measure B} {w : E → ℝ} {K K' : Set (Motion B E)}

/-- No stress field has a negative power. -/
theorem powers_bddBelow (hw : ∀ s, 0 ≤ w s) : BddBelow (powers vol w K) := by
  refine ⟨0, ?_⟩
  rintro e ⟨σ, _, _, rfl⟩
  exact integral_nonneg fun x => hw _

/-- Every stress field in equilibrium gives an upper bound. -/
theorem creepPower_le (hw : ∀ s, 0 ≤ w s) {σ : B → E} (h : Balances vol K σ)
    (hi : Integrable (fun x => w (σ x)) vol) : creepPower vol w K ≤ ∫ x, w (σ x) ∂vol :=
  csInf_le (powers_bddBelow hw) ⟨σ, h, hi, rfl⟩

/-- A crack, a longer crack or cracks that join allow more motions. If a stress field with finite
power is in equilibrium with the new cracks, they never lower the power. -/
theorem creepPower_mono (hw : ∀ s, 0 ≤ w s) (h : K ⊆ K') (hne : (powers vol w K').Nonempty) :
    creepPower vol w K ≤ creepPower vol w K' :=
  csInf_le_csInf (powers_bddBelow hw) hne
    fun _ ⟨σ, hb, hi, he⟩ => ⟨σ, fun m hm => hb m (h hm), hi, he⟩

/-- Every motion gives a lower bound. `d` is a dissipation function that goes with `w`. -/
theorem le_creepPower {d : E → ℝ} {m : Motion B E} (hm : m ∈ K)
    (hd : ∀ x s, inner ℝ s (m.rate x) ≤ w s + d (m.rate x))
    (hdi : Integrable (fun x => d (m.rate x)) vol) (hne : (powers vol w K).Nonempty) :
    m.load - ∫ x, d (m.rate x) ∂vol ≤ creepPower vol w K := by
  refine le_csInf hne ?_
  rintro e ⟨σ, hb, hi, rfl⟩
  obtain ⟨h1, h2⟩ := hb m hm
  rw [← h2, sub_le_iff_le_add, ← integral_add hi hdi]
  exact integral_mono h1 (hi.add hdi) fun x => hd x (σ x)

end Body

/-! ## Stresses and Norton creep -/

/-- Stresses and strain rates in three dimensions. -/
abbrev Tensor := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- The sum of the three normal components. -/
def trace (s : Tensor) : ℝ := s (0, 0) + s (1, 1) + s (2, 2)

/-- The deviator. -/
def dev (s : Tensor) : Tensor := WithLp.toLp 2 fun i => s i - if i.1 = i.2 then trace s / 3 else 0

/-- The equivalent stress of von Mises. -/
def mises (s : Tensor) : ℝ := √(3 / 2) * ‖dev s‖

/-- Complementary creep power per volume in Norton creep, `rate = A (stress)^n`. -/
def norton (A n : ℝ) (s : Tensor) : ℝ := A * mises s ^ (n + 1) / (n + 1)

/-- Uniaxial tension along the third axis. -/
def tension (s : ℝ) : Tensor := WithLp.toLp 2 fun i => if i = (2, 2) then s else 0

/-- Uniaxial stretching at constant volume. -/
def stretch (e : ℝ) : Tensor :=
  WithLp.toLp 2 fun i => if i = (2, 2) then e else if i = (0, 0) ∨ i = (1, 1) then -(e / 2) else 0

theorem mises_nonneg (s : Tensor) : 0 ≤ mises s := by
  unfold mises
  positivity

theorem norton_nonneg {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n) (s : Tensor) : 0 ≤ norton A n s := by
  have := mises_nonneg s
  unfold norton
  positivity

theorem mises_zero : mises 0 = 0 := by
  have : dev 0 = 0 := by
    ext i
    simp [dev, trace]
  rw [mises, this, norm_zero, mul_zero]

theorem norton_zero (A : ℝ) {n : ℝ} (hn : 0 ≤ n) : norton A n 0 = 0 := by
  rw [norton, mises_zero, Real.zero_rpow (by positivity), mul_zero, zero_div]

/-- Only the deviator of a stress does work in a motion that keeps the volume. -/
theorem inner_dev (s e : Tensor) (h : trace e = 0) : inner ℝ s e = inner ℝ (dev s) e := by
  have : e (0, 0) + e (1, 1) + e (2, 2) = 0 := h
  simp [PiLp.inner_apply, dev, trace, Fintype.sum_prod_type, Fin.sum_univ_three]
  linear_combination (s (0, 0) + s (1, 1) + s (2, 2)) / 3 * this

/-- No stress does more work at the strain rate `e`, which keeps the volume, than its equivalent
stress times the equivalent strain rate `√(2/3) ‖e‖`. -/
theorem inner_le_mises (s e : Tensor) (h : trace e = 0) :
    inner ℝ s e ≤ mises s * (√(2 / 3) * ‖e‖) := by
  have k : √(3 / 2) * √(2 / 3) = (1 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [inner_dev s e h]
  calc inner ℝ (dev s) e ≤ ‖dev s‖ * ‖e‖ := real_inner_le_norm _ _
    _ = (√(3 / 2) * √(2 / 3)) * (‖dev s‖ * ‖e‖) := by rw [k, one_mul]
    _ = mises s * (√(2 / 3) * ‖e‖) := by
        rw [mises]
        ring

/-- Young's inequality for two numbers that are not negative. -/
theorem young_two {n x y : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ n ≤ x ^ (n + 1) / (n + 1) + n / (n + 1) * y ^ (n + 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (n + 1)) (w₂ := n / (n + 1))
    (p₁ := x ^ (n + 1)) (p₂ := y ^ (n + 1)) (by positivity) (by positivity)
    (by positivity) (by positivity) (by field_simp; ring)
  rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, show (n + 1) * (1 / (n + 1)) = 1 by field_simp,
    show (n + 1) * (n / (n + 1)) = n by field_simp, Real.rpow_one] at h
  linear_combination h

/-! ## Uniaxial tension -/

/-- The equivalent stress in uniaxial tension is the tension. -/
theorem mises_tension {s : ℝ} (hs : 0 ≤ s) : mises (tension s) = s := by
  have h : ‖dev (tension s)‖ = √(2 / 3 * s ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, dev, tension, trace]
    ring
  rw [mises, h, ← Real.sqrt_mul (by norm_num), show 3 / 2 * (2 / 3 * s ^ 2) = s ^ 2 by ring,
    Real.sqrt_sq hs]

/-- Only the axial strain rate counts for the work of a uniaxial tension. -/
theorem inner_tension (s : ℝ) (e : Tensor) : inner ℝ (tension s) e = s * e (2, 2) := by
  simp [PiLp.inner_apply, tension]
  ring

theorem stretch_axial (e : ℝ) : stretch e (2, 2) = e := by simp [stretch]

/-- In a uniaxial stretching no stress does more work than its equivalent stress times the rate. -/
theorem inner_stretch_le (s : Tensor) {e : ℝ} (he : 0 ≤ e) :
    inner ℝ s (stretch e) ≤ mises s * e := by
  have h : ‖stretch e‖ = √(3 / 2) * e := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq he, ← Real.sqrt_mul (by norm_num),
      Real.sqrt_sq he]
    congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, stretch]
    ring
  have t : trace (stretch e) = 0 := by
    simp [trace, stretch]
    ring
  refine (inner_le_mises s _ t).trans_eq ?_
  rw [h, ← mul_assoc √(2 / 3), ← Real.sqrt_mul (by norm_num)]
  norm_num

/-- `σ : ε ≤ w(σ) + (n/(n+1)) s₀ e` for a stretching at the rate `e = A s₀^n`. -/
theorem norton_young {A n s₀ : ℝ} (hA : 0 < A) (hn : 0 < n) (hs : 0 ≤ s₀) (s : Tensor) :
    inner ℝ s (stretch (A * s₀ ^ n)) ≤ norton A n s + n / (n + 1) * (A * s₀ ^ (n + 1)) := by
  have h := mul_le_mul_of_nonneg_left (young_two hn (mises_nonneg s) hs) hA.le
  calc inner ℝ s (stretch (A * s₀ ^ n)) ≤ mises s * (A * s₀ ^ n) :=
        inner_stretch_le s (by positivity)
    _ = A * (mises s * s₀ ^ n) := by ring
    _ ≤ _ := h
    _ = _ := by
        unfold norton
        ring

end CrackLife
