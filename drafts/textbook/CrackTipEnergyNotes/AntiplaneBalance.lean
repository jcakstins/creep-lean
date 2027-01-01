module

public import CrackTipEnergyNotes.PolarBalance

/-!
# The energy balance in anti-plane shear

`IsAntiplaneCrack` adds equilibrium and compatibility to the conditions of T1. Then the divergence
of the energy flux is the dissipation of creep divided by the speed (`antiplane_divergence`), and
the flux falls towards the tip by what creep dissipates (`antiplane_balance`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

variable {A v n R G : ℝ}

/-- **A growing crack in anti-plane shear** with equilibrium and compatibility. `sx, sy` are the
shear stresses `τ_xz, τ_yz`, and `cx, cy` the creep strains. In the disc of radius `R`, off the line
`y = 0`, the fields are differentiable, the stresses are in equilibrium, the strains belong to a
displacement, and the creep law holds. The fields are bounded outside every circle around the tip.
Along every circle the traction `τ_yz` vanishes at both faces, and `τ_yz` and the strain `γ_xz` do
not jump ahead of the tip. -/
structure IsAntiplaneCrack (G A v n R : ℝ) (sx sy cx cy : ℝ × ℝ → ℝ) : Prop where
  /-- The fields are differentiable off the line. -/
  smooth : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    DifferentiableAt ℝ sx p ∧ DifferentiableAt ℝ sy p ∧
    DifferentiableAt ℝ cx p ∧ DifferentiableAt ℝ cy p
  /-- Equilibrium, `∂τ_xz/∂x + ∂τ_yz/∂y = 0`. -/
  equilibrium : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ sx p (1, 0) + fderiv ℝ sy p (0, 1) = 0
  /-- Compatibility, `∂γ_xz/∂y = ∂γ_yz/∂x`. -/
  compatible : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ sx p (0, 1) / G + fderiv ℝ cx p (0, 1) =
      fderiv ℝ sy p (1, 0) / G + fderiv ℝ cy p (1, 0)
  /-- The creep law in steady growth, `∂γᶜ/∂x = -(A/v)·|τ|^(n-1)·τ`. -/
  creep : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ cx p (1, 0) = -(A / v * √(sx p ^ 2 + sy p ^ 2) ^ (n - 1) * sx p) ∧
    fderiv ℝ cy p (1, 0) = -(A / v * √(sx p ^ 2 + sy p ^ 2) ^ (n - 1) * sy p)
  /-- Stresses and `cx` are bounded outside every circle around the tip. -/
  bounded : ∀ r₁ : ℝ, 0 < r₁ → ∃ C : ℝ, ∀ p : ℝ × ℝ, p.2 ≠ 0 → r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 →
    p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → |sx p| ≤ C ∧ |sy p| ≤ C ∧ |cx p| ≤ C
  /-- Both faces of the crack are free of traction. -/
  faces : ∀ r ∈ Ioo 0 R, Tendsto (fun h => sy (pol r (π - h))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => sy (pol r (-π + h))) (𝓝[>] 0) (𝓝 0)
  /-- Ahead of the tip `τ_yz` and the strain `γ_xz = τ_xz/G + cx` do not jump. -/
  ahead : ∀ r ∈ Ioo 0 R, Tendsto (fun h => sy (pol r h) - sy (pol r (-h))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => (sx (pol r h) / G + cx (pol r h)) - (sx (pol r (-h)) / G + cx (pol r (-h))))
      (𝓝[>] 0) (𝓝 0)

/-- The energy flux in anti-plane shear, `Φ(r)`, for stresses and creep strains given by
components. -/
noncomputable def antiplaneFlux (G : ℝ) (sx sy cx : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  circleFlux (fun p => (sx p ^ 2 + sy p ^ 2) / (2 * G) - sx p * (sx p / G + cx p))
    (fun p => -(sy p * (sx p / G + cx p))) r

/-- It is the flux of T1. -/
theorem antiplaneFlux_eq (τ c : ℂ → ℂ) (r : ℝ) :
    antiplaneFlux G (fun p => (τ ⟨p.1, p.2⟩).re) (fun p => (τ ⟨p.1, p.2⟩).im)
      (fun p => (c ⟨p.1, p.2⟩).re) r = energyFlux G τ c r := by
  rw [antiplaneFlux, circleFlux, energyFlux]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [fluxDensity, Complex.sq_norm, Complex.normSq_apply, point, pol]
  ring

/-- **The divergence of the energy flux is the dissipation** of creep, `A·|τ|^(n+1)` per volume and
time, divided by the speed. -/
theorem antiplane_divergence {sx sy cx cy : ℝ × ℝ → ℝ} (h : IsAntiplaneCrack G A v n R sx sy cx cy)
    (hn : 1 ≤ n) {p : ℝ × ℝ} (hp : p.2 ≠ 0) (hpR : p.1 ^ 2 + p.2 ^ 2 < R ^ 2) :
    ∃ V' W' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p => (sx p ^ 2 + sy p ^ 2) / (2 * G) - sx p * (sx p / G + cx p)) V' p ∧
      HasFDerivAt (fun p => -(sy p * (sx p / G + cx p))) W' p ∧
      V' (1, 0) + W' (0, 1) = A / v * √(sx p ^ 2 + sy p ^ 2) ^ (n + 1) := by
  obtain ⟨d1, d2, d3, -⟩ := h.smooth p hp hpR
  have e1 := h.equilibrium p hp hpR
  have e2 := h.compatible p hp hpR
  obtain ⟨e3, e4⟩ := h.creep p hp hpR
  have a1 := d1.hasFDerivAt
  have a2 := d2.hasFDerivAt
  have g := (a1.mul_const G⁻¹).add d3.hasFDerivAt
  have hV := (((a1.pow 2).add (a2.pow 2)).mul_const (2 * G)⁻¹).sub (a1.mul g)
  have hW := (a2.mul g).neg
  refine ⟨_, _, hV.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_),
    hW.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_), ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv]
  · simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv]
  have hT : 0 ≤ sx p ^ 2 + sy p ^ 2 := by positivity
  have key : √(sx p ^ 2 + sy p ^ 2) ^ (n + 1) =
      √(sx p ^ 2 + sy p ^ 2) ^ (n - 1) * (sx p ^ 2 + sy p ^ 2) := by
    rcases hT.eq_or_lt with h0 | h0
    · rw [← h0, sqrt_zero, mul_zero, zero_rpow (by linarith)]
    · rw [show n + 1 = n - 1 + 2 by ring, rpow_add (sqrt_pos.2 h0), rpow_two, sq_sqrt hT]
  rw [key]
  set m := √(sx p ^ 2 + sy p ^ 2) ^ (n - 1)
  simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul]
  simp only [div_eq_mul_inv] at *
  norm_num
  have hh : (2 * G)⁻¹ = 2⁻¹ * G⁻¹ := mul_inv _ _
  linear_combination (-(sx p * G⁻¹ + cx p)) * e1 - sy p * e2 - sx p * e3 - sy p * e4

/-- **Energy balance (1) in anti-plane shear.** Between two circles the flux falls by the energy
that creep dissipates, `A·|τ|^(n+1)` per volume and time, divided by the speed. So it does not
increase towards the tip. -/
theorem antiplane_balance {sx sy cx cy : ℝ × ℝ → ℝ} (h : IsAntiplaneCrack G A v n R sx sy cx cy)
    (hG : 0 < G) (hA : 0 ≤ A) (hv : 0 < v) (hn : 1 ≤ n) {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ ≤ r₂)
    (h2 : r₂ < R) :
    antiplaneFlux G sx sy cx r₂ - antiplaneFlux G sx sy cx r₁ =
      1 / v * ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π,
        q.1 * (A * √(sx (pol q.1 q.2) ^ 2 + sy (pol q.1 q.2) ^ 2) ^ (n + 1)) ∧
    antiplaneFlux G sx sy cx r₁ ≤ antiplaneFlux G sx sy cx r₂ := by
  obtain ⟨C, hC⟩ := h.bounded r₁ h0
  have c0 : 0 ≤ |C| := abs_nonneg C
  have rng : ∀ r ∈ Ico r₁ R, r ∈ Ioo 0 R := fun r hr => ⟨h0.trans_le hr.1, hr.2⟩
  have by' : ∀ p : ℝ × ℝ, p.2 ≠ 0 → r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
      |sy p| ≤ |C| / G + |C| := fun p a b c =>
    ((hC p a b c).2.1.trans (le_abs_self C)).trans (le_add_of_nonneg_left (by positivity))
  have bg : ∀ p : ℝ × ℝ, p.2 ≠ 0 → r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
      |sx p / G + cx p| ≤ |C| / G + |C| := fun p a b c => by
    obtain ⟨b1, -, b3⟩ := hC p a b c
    refine (abs_add_le _ _).trans (add_le_add ?_ (b3.trans (le_abs_self C)))
    rw [abs_div, abs_of_pos hG]
    exact div_le_div_of_nonneg_right (b1.trans (le_abs_self C)) hG.le
  set M := |C| / G + |C| with hM
  obtain ⟨bal, mono⟩ := disc_balance
    (D := fun p => A / v * √(sx p ^ 2 + sy p ^ 2) ^ (n + 1))
    (C := (C ^ 2 + C ^ 2) / (2 * G) + M * M + A / v * √(C ^ 2 + C ^ 2) ^ (n + 1)) h0 h12 h2
    (fun p hp hpR => antiplane_divergence h hn hp hpR)
    (fun p hp hpR => by
      obtain ⟨d1, d2, -, -⟩ := h.smooth p hp hpR
      exact continuousAt_const.mul (((d1.continuousAt.pow 2).add
        (d2.continuousAt.pow 2)).sqrt.rpow_const (Or.inr (by linarith))))
    (fun p => by positivity)
    (fun p a b c => by
      obtain ⟨b1, b2, -⟩ := hC p a b c
      have s1 := sq_le_sq' (abs_le.1 b1).1 (abs_le.1 b1).2
      have s2 := sq_le_sq' (abs_le.1 b2).1 (abs_le.1 b2).2
      have g := bg p a b c
      have x1 : |(sx p ^ 2 + sy p ^ 2) / (2 * G)| ≤ (C ^ 2 + C ^ 2) / (2 * G) := by
        rw [abs_of_nonneg (by positivity)]
        gcongr
      have x2 : |sx p * (sx p / G + cx p)| ≤ M * M := by
        have : |sx p| ≤ M :=
          (b1.trans (le_abs_self C)).trans (le_add_of_nonneg_left (by positivity))
        rw [abs_mul]
        gcongr
      have x3 : |sy p * (sx p / G + cx p)| ≤ M * M := by
        have := by' p a b c
        rw [abs_mul]
        gcongr
      have x4 : |A / v * √(sx p ^ 2 + sy p ^ 2) ^ (n + 1)| ≤
          A / v * √(C ^ 2 + C ^ 2) ^ (n + 1) := by
        rw [abs_of_nonneg (by positivity)]
        gcongr
      have y1 := (abs_nonneg _).trans x1
      have y2 := (abs_nonneg _).trans x2
      have y4 := (abs_nonneg _).trans x4
      refine ⟨?_, ?_, by linarith⟩
      · linarith [abs_sub ((sx p ^ 2 + sy p ^ 2) / (2 * G)) (sx p * (sx p / G + cx p))]
      · rw [abs_neg]
        linarith)
    (fun r hr => by
      have b := near_line h0 hr bg
      obtain ⟨f1, f2⟩ := h.faces r (rng r hr)
      exact ⟨by simpa using (face_mul (b.mono fun t h => h.2.1) f1).neg,
        by simpa using (face_mul (b.mono fun t h => h.2.2) f2).neg⟩)
    (fun r hr => by
      obtain ⟨a1, a2⟩ := h.ahead r (rng r hr)
      have := (jump_mul ((near_line h0 hr by').mono fun t h => h.1.2)
        ((near_line h0 hr bg).mono fun t h => h.1.1) a1 a2).neg
      rw [neg_zero] at this
      exact this.congr fun t => by ring)
  refine ⟨bal.trans ?_, mono⟩
  rw [← integral_const_mul]
  congr 1
  funext q
  ring

end CrackTipNotes
