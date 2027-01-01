module

public import CrackTipEnergy.PlaneFlux
public import CrackTipEnergyNotes.PolarBalance

/-!
# The energy balance for loading in the plane

`IsBalancedCrack` has the further conditions of the balance. Under them the divergence of the energy
flux is the dissipation of creep divided by the speed (`plane_divergence`), and the flux falls
towards the tip by what creep dissipates (`plane_balance`). So the flux does not increase towards
the tip (`plane_flux_monotone`), which is what statement (c) of T3 asks for. With the conditions of
T3 as well, the flux vanishes at the tip (`planeFlux_tendsto_zero_of_balanced`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

variable {A v n R E ν : ℝ} {F : PlaneFields} {czz : ℝ × ℝ → ℝ}

/-- **Further conditions for the energy balance.** Horizontal equilibrium, displacements with
continuous second derivatives, the creep strain `czz` along the crack front, and plane stress or a
constant strain `ε_zz`. Stresses and `∂u/∂x` are bounded outside every circle. Along every circle
both tractions `σ_yy`, `σ_xy` vanish at the faces, and the tractions and `∂u/∂x` do not jump ahead
of the tip. -/
structure IsBalancedCrack (E ν A v n R : ℝ) (F : PlaneFields) (czz : ℝ × ℝ → ℝ) : Prop where
  /-- Off the line the stresses are differentiable, the displacements twice, with continuous second
  derivatives. -/
  smooth : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    DifferentiableAt ℝ F.σxx p ∧ DifferentiableAt ℝ F.σyy p ∧
    DifferentiableAt ℝ F.σxy p ∧ DifferentiableAt ℝ F.σzz p ∧
    ContDiffAt ℝ 2 F.ux p ∧ ContDiffAt ℝ 2 F.uy p
  /-- Horizontal equilibrium, `∂σ_xx/∂x + ∂σ_xy/∂y = 0`. -/
  horizontal : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ F.σxx p (1, 0) + fderiv ℝ F.σxy p (0, 1) = 0
  /-- Vertical equilibrium, `∂σ_xy/∂x + ∂σ_yy/∂y = 0`. -/
  vertical : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ F.σxy p (1, 0) + fderiv ℝ F.σyy p (0, 1) = 0
  /-- The strains of the displacement are elastic strain plus creep strain. -/
  strain : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    F.uxx p = F.exx E ν p + F.cxx p ∧ F.uyy p = F.eyy E ν p + F.cyy p ∧
    F.uxy p + F.uyx p = 2 * (F.exy E ν p + F.cxy p)
  /-- The creep law in steady growth, also for the strain `czz` along the crack front. -/
  flow : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 < R ^ 2 →
    HasDerivAt (fun s => F.cxx (s, y))
      (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σxx (x, y) - F.mean (x, y)))) x ∧
    HasDerivAt (fun s => F.cyy (s, y))
      (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σyy (x, y) - F.mean (x, y)))) x ∧
    HasDerivAt (fun s => F.cxy (s, y))
      (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * F.σxy (x, y))) x ∧
    HasDerivAt (fun s => czz (s, y))
      (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σzz (x, y) - F.mean (x, y)))) x
  /-- Plane stress, or a strain `ε_zz` with the same value everywhere. -/
  thickness : (∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → F.σzz p = 0) ∨
    ∃ k : ℝ, ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → F.ezz E ν p + czz p = k
  /-- Stresses and `∂u/∂x` are bounded outside every circle around the tip. -/
  bounded : ∀ r₁ : ℝ, 0 < r₁ → ∃ C : ℝ, ∀ p : ℝ × ℝ, p.2 ≠ 0 → r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 →
    p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    |F.σxx p| ≤ C ∧ |F.σyy p| ≤ C ∧ |F.σxy p| ≤ C ∧ |F.σzz p| ≤ C ∧ |F.uxx p| ≤ C ∧ |F.uyx p| ≤ C
  /-- Both faces of the crack are free of traction. -/
  faces : ∀ r ∈ Ioo 0 R, ∀ g ∈ ({F.σyy, F.σxy} : Set (ℝ × ℝ → ℝ)),
    Tendsto (fun h => g (pol r (π - h))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => g (pol r (-π + h))) (𝓝[>] 0) (𝓝 0)
  /-- Ahead of the tip the tractions and `∂u/∂x` do not jump. -/
  ahead : ∀ r ∈ Ioo 0 R, ∀ g ∈ ({F.σyy, F.σxy, F.uxx, F.uyx} : Set (ℝ × ℝ → ℝ)),
    Tendsto (fun h => g (pol r h) - g (pol r (-h))) (𝓝[>] 0) (𝓝 0)

/-- The conditions in a disc hold in every smaller disc. -/
theorem IsBalancedCrack.mono {r : ℝ} (h : IsBalancedCrack E ν A v n R F czz) (hr0 : 0 ≤ r)
    (hr : r ≤ R) : IsBalancedCrack E ν A v n r F czz := by
  have k : ∀ {s : ℝ}, s < r ^ 2 → s < R ^ 2 := fun hs => hs.trans_le (pow_le_pow_left₀ hr0 hr 2)
  exact
  { smooth := fun p hp h1 => h.smooth p hp (k h1)
    horizontal := fun p hp h1 => h.horizontal p hp (k h1)
    vertical := fun p hp h1 => h.vertical p hp (k h1)
    strain := fun p hp h1 => h.strain p hp (k h1)
    flow := fun x y hy h1 => h.flow x y hy (k h1)
    thickness := h.thickness.imp (fun g p hp h1 => g p hp (k h1))
      fun ⟨c, g⟩ => ⟨c, fun p hp h1 => g p hp (k h1)⟩
    bounded := fun s hs => (h.bounded s hs).imp fun C g p hp h1 h2 => g p hp h1 (k h2)
    faces := fun s hs => h.faces s ⟨hs.1, hs.2.trans_le hr⟩
    ahead := fun s hs => h.ahead s ⟨hs.1, hs.2.trans_le hr⟩ }

/-- The derivatives of a column of the displacement gradient. -/
theorem grad_deriv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 u p) :
    ∃ L M : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun q => fderiv ℝ u q (1, 0)) L p ∧
      HasFDerivAt (fun q => fderiv ℝ u q (0, 1)) M p ∧ L (0, 1) = M (1, 0) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := h.isSymmSndFDerivAt (by simp)
  have a := h1.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) p)
  have b := h1.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) p)
  refine ⟨_, _, a, b, ?_⟩
  simpa using hs (0, 1) (1, 0)

/-- The derivative along `x`. -/
theorem along {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {x y : ℝ} (h : HasFDerivAt f f' (x, y)) :
    HasDerivAt (fun s => f (s, y)) (f' (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun t => (t, y)) x
    h ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

/-- **The divergence of the energy flux is the dissipation**, `A·σ_e^(n+1)` per volume and time,
divided by the speed. -/
theorem plane_divergence (h : IsBalancedCrack E ν A v n R F czz) (hn : 1 ≤ n) {p : ℝ × ℝ}
    (hp : p.2 ≠ 0) (hpR : p.1 ^ 2 + p.2 ^ 2 < R ^ 2) :
    ∃ V' W' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p => F.energy E ν p - F.σxx p * F.uxx p - F.σxy p * F.uyx p) V' p ∧
      HasFDerivAt (fun p => -(F.σxy p * F.uxx p) - F.σyy p * F.uyx p) W' p ∧
      V' (1, 0) + W' (0, 1) = A / v * F.mises p ^ (n + 1) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h.smooth _ hp hpR
  obtain ⟨X, X2, gX, gX2, sX⟩ := grad_deriv d5
  obtain ⟨Y, Y2, gY, gY2, sY⟩ := grad_deriv d6
  have a1 := d1.hasFDerivAt
  have a2 := d2.hasFDerivAt
  have a3 := d3.hasFDerivAt
  have a4 := d4.hasFDerivAt
  obtain ⟨f1, f2, f3, f4⟩ := h.flow x y hp hpR
  have e1 := h.horizontal _ hp hpR
  have e2 := h.vertical _ hp hpR
  -- the energy
  have hU := ((((a1.mul ((a1.sub ((a2.add a4).const_mul ν)).mul_const E⁻¹)).add
    (a2.mul ((a2.sub ((a1.add a4).const_mul ν)).mul_const E⁻¹))).add
    (a4.mul ((a4.sub ((a1.add a2).const_mul ν)).mul_const E⁻¹))).add
    ((a3.const_mul 2).mul ((a3.const_mul (1 + ν)).mul_const E⁻¹))).mul_const (2 : ℝ)⁻¹
  have hV := (hU.sub (a1.mul gX)).sub (a3.mul gY)
  have hW := (a3.mul gX).neg.sub (a2.mul gY)
  refine ⟨_, _, hV.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_),
    hW.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_), ?_⟩
  · simp only [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz,
      PlaneFields.exy, PlaneFields.uxx, PlaneFields.uyx, Pi.sub_apply, Pi.add_apply,
      Pi.mul_apply, div_eq_mul_inv]
  · simp only [PlaneFields.uxx, PlaneFields.uyx, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
  -- the strains along the line
  have near : ∀ᶠ s in 𝓝 x, (s, y).1 ^ 2 + (s, y).2 ^ 2 < R ^ 2 :=
    (by fun_prop : Continuous fun s : ℝ => s ^ 2 + y ^ 2).continuousAt.eventually_lt
      continuousAt_const hpR
  have s1 : X (1, 0) =
      (fderiv ℝ F.σxx (x, y) (1, 0)
        - ν * (fderiv ℝ F.σyy (x, y) (1, 0) + fderiv ℝ F.σzz (x, y) (1, 0))) * E⁻¹
      + -(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σxx (x, y) - F.mean (x, y))) := by
    have d := (((along a1).sub (((along a2).add (along a4)).const_mul ν)).mul_const E⁻¹).add f1
    refine (along gX).unique (d.congr_of_eventuallyEq ?_)
    filter_upwards [near] with s hs
    have := (h.strain (s, y) hp hs).1
    simp only [PlaneFields.uxx, PlaneFields.exx, div_eq_mul_inv] at this
    simpa using this
  have s2 : Y2 (1, 0) =
      (fderiv ℝ F.σyy (x, y) (1, 0)
        - ν * (fderiv ℝ F.σxx (x, y) (1, 0) + fderiv ℝ F.σzz (x, y) (1, 0))) * E⁻¹
      + -(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σyy (x, y) - F.mean (x, y))) := by
    have d := (((along a2).sub (((along a1).add (along a4)).const_mul ν)).mul_const E⁻¹).add f2
    refine (along gY2).unique (d.congr_of_eventuallyEq ?_)
    filter_upwards [near] with s hs
    have := (h.strain (s, y) hp hs).2.1
    simp only [PlaneFields.uyy, PlaneFields.eyy, div_eq_mul_inv] at this
    simpa using this
  have s3 : X2 (1, 0) + Y (1, 0) = 2 * (((1 + ν) * fderiv ℝ F.σxy (x, y) (1, 0)) * E⁻¹
      + -(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * F.σxy (x, y))) := by
    have d := ((((along a3).const_mul (1 + ν)).mul_const E⁻¹).add f3).const_mul 2
    refine ((along gX2).add (along gY)).unique (d.congr_of_eventuallyEq ?_)
    filter_upwards [near] with s hs
    have := (h.strain (s, y) hp hs).2.2
    simp only [PlaneFields.uxy, PlaneFields.uyx, PlaneFields.exy, div_eq_mul_inv] at this
    simpa using this
  have s4 : F.σzz (x, y) *
      ((fderiv ℝ F.σzz (x, y) (1, 0)
        - ν * (fderiv ℝ F.σxx (x, y) (1, 0) + fderiv ℝ F.σyy (x, y) (1, 0))) * E⁻¹
      + -(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σzz (x, y) - F.mean (x, y)))) = 0 := by
    rcases h.thickness with h0 | ⟨k, hk⟩
    · rw [h0 _ hp hpR, zero_mul]
    · refine mul_eq_zero_of_right _ ?_
      have d := (((along a4).sub (((along a1).add (along a2)).const_mul ν)).mul_const E⁻¹).add f4
      refine d.unique ((hasDerivAt_const x k).congr_of_eventuallyEq ?_)
      filter_upwards [near] with s hs
      have := hk (s, y) hp hs
      simp only [PlaneFields.ezz, div_eq_mul_inv] at this
      simpa using this
  have hm2 : F.mises (x, y) ^ 2 =
      ((F.σxx (x, y) - F.σyy (x, y)) ^ 2 + (F.σyy (x, y) - F.σzz (x, y)) ^ 2
        + (F.σzz (x, y) - F.σxx (x, y)) ^ 2) / 2 + 3 * F.σxy (x, y) ^ 2 := sq_sqrt (by positivity)
  have key : F.mises (x, y) ^ (n + 1) = F.mises (x, y) ^ (n - 1) * F.mises (x, y) ^ 2 := by
    have hm0 : 0 ≤ F.mises (x, y) := sqrt_nonneg _
    rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow (by linarith)]
      norm_num
    · rw [show n + 1 = n - 1 + 2 by ring, rpow_add h0, rpow_two]
  simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  rw [key, hm2]
  simp only [PlaneFields.mean] at s1 s2 s3 s4
  set m := F.mises (x, y) ^ (n - 1)
  linear_combination (-(fderiv ℝ F.ux (x, y) (1, 0))) * e1 - (fderiv ℝ F.uy (x, y) (1, 0)) * e2
    - F.σxx (x, y) * s1 - F.σyy (x, y) * s2 - F.σxy (x, y) * s3 + s4
    - F.σxy (x, y) * sX - F.σyy (x, y) * sY

theorem planeFlux_eq (F : PlaneFields) (r : ℝ) : planeFlux E ν F r
    = circleFlux (fun p => F.energy E ν p - F.σxx p * F.uxx p - F.σxy p * F.uyx p)
      (fun p => -(F.σxy p * F.uxx p) - F.σyy p * F.uyx p) r := by
  rw [planeFlux, circleFlux]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [planeDensity, pol]
  ring

theorem mises_continuousAt {p : ℝ × ℝ} (h1 : ContinuousAt F.σxx p) (h2 : ContinuousAt F.σyy p)
    (h3 : ContinuousAt F.σxy p) (h4 : ContinuousAt F.σzz p) : ContinuousAt F.mises p := by
  unfold PlaneFields.mises
  exact (((((h1.sub h2).pow 2).add ((h2.sub h4).pow 2)).add ((h4.sub h1).pow 2)).div_const 2
    |>.add (continuousAt_const.mul (h3.pow 2))).sqrt

/-- **Energy balance (1) for loading in the plane.** Between two circles the flux falls by the
energy that creep dissipates, `A·σ_e^(n+1)` per volume and time, divided by the speed. So it does
not increase towards the tip. -/
theorem plane_balance (h : IsBalancedCrack E ν A v n R F czz) (hE : 0 < E) (hA : 0 ≤ A)
    (hv : 0 < v) (hn : 1 ≤ n) {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ < R) :
    planeFlux E ν F r₂ - planeFlux E ν F r₁ =
      1 / v * ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * (A * F.mises (pol q.1 q.2) ^ (n + 1)) ∧
    planeFlux E ν F r₁ ≤ planeFlux E ν F r₂ := by
  obtain ⟨C, hC⟩ := h.bounded r₁ h0
  have rng : ∀ r ∈ Ico r₁ R, r ∈ Ioo 0 R := fun r hr => ⟨h0.trans_le hr.1, hr.2⟩
  have hm0 : ∀ p, 0 ≤ F.mises p := fun p => sqrt_nonneg _
  set K := 5 / 2 * C * ((1 + 2 * |ν|) / E * C) with hK
  have near {r : ℝ} (hr : r ∈ Ico r₁ R) :
      (∀ᶠ t in 𝓝[>] (0 : ℝ), (|F.uxx (pol r t)| ≤ C ∧ |F.uxx (pol r (-t))| ≤ C) ∧
        |F.uxx (pol r (π - t))| ≤ C ∧ |F.uxx (pol r (-π + t))| ≤ C) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (|F.uyx (pol r t)| ≤ C ∧ |F.uyx (pol r (-t))| ≤ C) ∧
        |F.uyx (pol r (π - t))| ≤ C ∧ |F.uyx (pol r (-π + t))| ≤ C :=
    ⟨near_line h0 hr fun p a b c => (hC p a b c).2.2.2.2.1,
      near_line h0 hr fun p a b c => (hC p a b c).2.2.2.2.2⟩
  obtain ⟨bal, mono⟩ := disc_balance (D := fun p => A / v * F.mises p ^ (n + 1))
    (C := K + 2 * (C * C) + A / v * (3 * C) ^ (n + 1)) h0 h12 h2
    (fun p hp hpR => plane_divergence h hn hp hpR)
    (fun p hp hpR => by
      obtain ⟨d1, d2, d3, d4, -, -⟩ := h.smooth p hp hpR
      exact continuousAt_const.mul ((mises_continuousAt d1.continuousAt d2.continuousAt
        d3.continuousAt d4.continuousAt).rpow_const (Or.inr (by linarith))))
    (fun p => by
      have := hm0 p
      positivity)
    (fun p a b c => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC p a b c
      have prod : ∀ {x y : ℝ}, |x| ≤ C → |y| ≤ C → |x * y| ≤ C * C := fun {x y} hx hy => by
        rw [abs_mul]
        exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
      have hU : |F.energy E ν p| ≤ K := (hooke_bounds F hE p b1 b2 b3 b4).2.2.2
      have hD : |A / v * F.mises p ^ (n + 1)| ≤ A / v * (3 * C) ^ (n + 1) := by
        have := hm0 p
        rw [abs_of_nonneg (by positivity)]
        gcongr
        exact (mises_bounds b1 b2 b4 b3).1
      have k0 := (abs_nonneg _).trans hU
      have k1 := (abs_nonneg _).trans hD
      have p1 := abs_le.1 (prod b1 b5)
      have p2 := abs_le.1 (prod b3 b6)
      have p3 := abs_le.1 (prod b3 b5)
      have p4 := abs_le.1 (prod b2 b6)
      have u := abs_le.1 hU
      refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, by linarith [mul_self_nonneg C]⟩
      · linarith [p1.2, p2.2, u.1]
      · linarith [p1.1, p2.1, u.2]
      · linarith [p3.2, p4.2]
      · linarith [p3.1, p4.1])
    (fun r hr => by
      obtain ⟨g1, g2⟩ := near hr
      obtain ⟨f1, f2⟩ := h.faces r (rng r hr) F.σxy (by simp)
      obtain ⟨f3, f4⟩ := h.faces r (rng r hr) F.σyy (by simp)
      have up := (face_mul (g1.mono fun t h => h.2.1) f1).neg.sub
        (face_mul (g2.mono fun t h => h.2.1) f3)
      have low := (face_mul (g1.mono fun t h => h.2.2) f2).neg.sub
        (face_mul (g2.mono fun t h => h.2.2) f4)
      exact ⟨by simpa using up, by simpa using low⟩)
    (fun r hr => by
      obtain ⟨g1, g2⟩ := near hr
      have a := h.ahead r (rng r hr)
      have j1 := jump_mul
        ((near_line h0 hr fun p a b c => (hC p a b c).2.2.1).mono fun t h => h.1.2)
        (g1.mono fun t h => h.1.1) (a F.σxy (by simp)) (a F.uxx (by simp))
      have j2 := jump_mul
        ((near_line h0 hr fun p a b c => (hC p a b c).2.1).mono fun t h => h.1.2)
        (g2.mono fun t h => h.1.1) (a F.σyy (by simp)) (a F.uyx (by simp))
      have := j1.neg.sub j2
      rw [neg_zero, sub_zero] at this
      exact this.congr fun t => by ring)
  rw [planeFlux_eq, planeFlux_eq]
  refine ⟨bal.trans ?_, mono⟩
  rw [← integral_const_mul]
  congr 1
  funext q
  ring

/-- So the flux does not increase towards the tip. This is the condition of T3 (c). -/
theorem plane_flux_monotone (h : IsBalancedCrack E ν A v n R F czz) (hE : 0 < E) (hA : 0 ≤ A)
    (hv : 0 < v) (hn : 1 ≤ n) : MonotoneOn (planeFlux E ν F) (Ioo 0 R) :=
  fun _ h1 _ h2 h12 => (plane_balance h hE hA hv hn h1.1 h12 h2.2).2

/-- **The flux vanishes at the tip** for `n ≥ 3`, if the crack meets the conditions of T3 and those
of the energy balance. The balance gives the condition of statement (c) of T3, so nothing has to be
assumed of the flux itself. -/
theorem planeFlux_tendsto_zero_of_balanced {T : ℝ → ℝ} (h : IsPlaneEnvelope n R F T)
    (hc : IsPlaneCrack E ν A v n R F) (hb : IsBalancedCrack E ν A v n R F czz) (hE : 0 < E)
    (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) :
    Tendsto (planeFlux E ν F) (𝓝[>] 0) (𝓝 0) :=
  planeFlux_tendsto_zero h hc hE hA hv hn hR (plane_flux_monotone hb hE hA hv (by linarith))

end CrackTipNotes
