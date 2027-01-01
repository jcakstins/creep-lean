module

public import CrackTipEnergy.MaterialLine

/-!
# The plane problem

The fields of a crack that is loaded in its plane, the conditions of T3 (`IsPlaneCrack`,
`IsPlaneEnvelope`), and two consequences: a bound of the creep strains near the tip
(`plane_creep_bound`), and the form of the flux in which its rotation is part of a divergence
(`hasFDerivAt_jacobian`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

/-- The fields of a plane problem: the stresses, the creep strains in the plane and the
displacements. -/
structure PlaneFields where
  /-- The normal stress in the direction of growth. -/
  σxx : ℝ × ℝ → ℝ
  /-- The normal stress that opens the crack. -/
  σyy : ℝ × ℝ → ℝ
  /-- The shear stress in the plane. -/
  σxy : ℝ × ℝ → ℝ
  /-- The normal stress along the front of the crack, zero in plane stress. -/
  σzz : ℝ × ℝ → ℝ
  /-- The creep strain `ε_xx`. -/
  cxx : ℝ × ℝ → ℝ
  /-- The creep strain `ε_yy`. -/
  cyy : ℝ × ℝ → ℝ
  /-- The creep strain `ε_xy`, half of the shear angle. -/
  cxy : ℝ × ℝ → ℝ
  /-- The displacement in the direction of growth. -/
  ux : ℝ × ℝ → ℝ
  /-- The displacement across the crack. -/
  uy : ℝ × ℝ → ℝ

namespace PlaneFields
variable (F : PlaneFields) (E ν : ℝ) (p : ℝ × ℝ)

/-- The von Mises stress. -/
noncomputable def mises : ℝ :=
  √(((F.σxx p - F.σyy p) ^ 2 + (F.σyy p - F.σzz p) ^ 2 + (F.σzz p - F.σxx p) ^ 2) / 2
    + 3 * F.σxy p ^ 2)

/-- The mean normal stress. -/
noncomputable def mean : ℝ := (F.σxx p + F.σyy p + F.σzz p) / 3

/-- The elastic strains by Hooke's law, with Young's modulus `E` and Poisson's ratio `ν`. -/
noncomputable def exx : ℝ := (F.σxx p - ν * (F.σyy p + F.σzz p)) / E
@[inherit_doc exx] noncomputable def eyy : ℝ := (F.σyy p - ν * (F.σxx p + F.σzz p)) / E
@[inherit_doc exx] noncomputable def ezz : ℝ := (F.σzz p - ν * (F.σxx p + F.σyy p)) / E
@[inherit_doc exx] noncomputable def exy : ℝ := (1 + ν) * F.σxy p / E

/-- The elastic energy per unit volume. -/
noncomputable def energy : ℝ :=
  (F.σxx p * F.exx E ν p + F.σyy p * F.eyy E ν p + F.σzz p * F.ezz E ν p
    + 2 * F.σxy p * F.exy E ν p) / 2

/-- The gradient of the displacement, `∂u_x/∂x`. It is zero where `u_x` has no derivative. -/
noncomputable def uxx : ℝ := fderiv ℝ F.ux p (1, 0)
/-- The gradient of the displacement, `∂u_x/∂y`. It is zero where `u_x` has no derivative. -/
noncomputable def uxy : ℝ := fderiv ℝ F.ux p (0, 1)
/-- The gradient of the displacement, `∂u_y/∂x`. It is zero where `u_y` has no derivative. -/
noncomputable def uyx : ℝ := fderiv ℝ F.uy p (1, 0)
/-- The gradient of the displacement, `∂u_y/∂y`. It is zero where `u_y` has no derivative. -/
noncomputable def uyy : ℝ := fderiv ℝ F.uy p (0, 1)

end PlaneFields

/-- **Steady growing crack in the plane**, plane strain or plane stress, with Young's modulus `E`,
Poisson's ratio `ν` and the von Mises form of Norton creep, `ċ_ij = 3/2·A·σ_e^(n-1)·s_ij`. A point
`(x, y)` is seen from the tip, the crack lies on `y = 0, x < 0` and grows towards positive `x` at
the speed `v`. Everything is said within the distance `R` of the tip and off the line `y = 0`.

* `smooth`: `σ_yy`, `σ_xy` and the displacements are differentiable.
* `equilibrium`: the vertical forces on a small element balance. Horizontal equilibrium is not
  needed.
* `strain`: the strain of the displacements is the elastic strain and the creep strain.
* `flow`: the field moves with the tip, so that `∂c/∂x = -ċ/v`.
* `entry`: material enters the front of the disc with a bounded creep strain.
* `faces`: the faces of the crack carry no normal traction.
* `ahead`: `σ_yy` and `u_y` do not jump over the line ahead of the tip.
* `bounded`, `integrable`: away from the tip the displacements are bounded and `∂u_y/∂x` is
  integrable.
* `measurable`: stresses and creep strains are measurable functions. -/
structure IsPlaneCrack (E ν A v n R : ℝ) (F : PlaneFields) : Prop where
  /-- The fields that are differentiated have a derivative off the line `y = 0`. -/
  smooth : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    DifferentiableAt ℝ F.σyy p ∧ DifferentiableAt ℝ F.σxy p ∧
    DifferentiableAt ℝ F.ux p ∧ DifferentiableAt ℝ F.uy p
  /-- The vertical forces balance. -/
  equilibrium : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ F.σxy p (1, 0) + fderiv ℝ F.σyy p (0, 1) = 0
  /-- The strain of the displacements is the sum of the elastic strain and the creep strain. -/
  strain : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    F.uxx p = F.exx E ν p + F.cxx p ∧ F.uyy p = F.eyy E ν p + F.cyy p ∧
    F.uxy p + F.uyx p = 2 * (F.exy E ν p + F.cxy p)
  /-- The creep law along the lines `y = const ≠ 0` inside the disc. -/
  flow : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 →
    HasDerivAt (fun s => F.cxx (s, y))
      (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σxx (x, y) - F.mean (x, y)))) x ∧
    HasDerivAt (fun s => F.cyy (s, y))
      (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σyy (x, y) - F.mean (x, y)))) x ∧
    HasDerivAt (fun s => F.cxy (s, y))
      (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * F.σxy (x, y))) x
  /-- One bound holds for the creep strains at all points of entry. -/
  entry : ∃ c₀ : ℝ, ∀ y : ℝ, y ≠ 0 → |y| ≤ R →
    |F.cxx (√(R ^ 2 - y ^ 2), y)| ≤ c₀ ∧ |F.cyy (√(R ^ 2 - y ^ 2), y)| ≤ c₀ ∧
    |F.cxy (√(R ^ 2 - y ^ 2), y)| ≤ c₀
  /-- The normal traction on the faces of the crack is zero, from both sides. -/
  faces : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => F.σyy (x, y)) (𝓝[≠] 0) (𝓝 0)
  /-- Ahead of the tip neither `σ_yy` nor `u_y` jumps. -/
  ahead : ∀ x ∈ Ioo 0 R, Tendsto (fun y => F.σyy (x, y) - F.σyy (x, -y)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y => F.uy (x, y) - F.uy (x, -y)) (𝓝[>] 0) (𝓝 0)
  /-- Outside every smaller disc the displacements are bounded. -/
  bounded : ∀ r ∈ Ioo 0 R, ∃ b : ℝ, ∀ p : ℝ × ℝ, p.2 ≠ 0 → r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 →
    p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → |F.ux p| ≤ b ∧ |F.uy p| ≤ b
  /-- Outside every smaller disc `∂u_y/∂x` is integrable. -/
  integrable : ∀ r ∈ Ioo 0 R, IntegrableOn F.uyx {p | r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧
    p.1 ^ 2 + p.2 ^ 2 < R ^ 2}
  /-- The stresses and the creep strains are measurable. -/
  measurable : Measurable F.σxx ∧ Measurable F.σyy ∧ Measurable F.σxy ∧ Measurable F.σzz ∧
    Measurable F.cxx ∧ Measurable F.cyy ∧ Measurable F.cxy

/-- **Envelope of finite dissipation** in the plane problem. No stress component is above `T(r)` in
size, `T` does not increase with the distance `r` from the tip, and the integral of `T^(n+1)·r` is
finite. -/
structure IsPlaneEnvelope (n R : ℝ) (F : PlaneFields) (T : ℝ → ℝ) : Prop where
  /-- The envelope does not increase with the distance from the tip. -/
  anti : AntitoneOn T (Ioc 0 R)
  /-- Every stress component off the line `y = 0` is at most the envelope at the same distance. -/
  bound : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 →
    |F.σxx p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧ |F.σyy p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧
    |F.σxy p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧ |F.σzz p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2))
  /-- The dissipation that belongs to the envelope is finite. -/
  finite : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ}

theorem IsPlaneEnvelope.nonneg (h : IsPlaneEnvelope n R F T) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    0 ≤ T r := by
  have := (h.bound (0, r) hr.1.ne' (by simpa using pow_le_pow_left₀ hr.1.le hr.2 2)).1
  simp only [zero_pow two_ne_zero, zero_add, sqrt_sq hr.1.le] at this
  exact (abs_nonneg _).trans this

theorem IsPlaneEnvelope.scalar (h : IsPlaneEnvelope n R F T) :
    IsEnvelope n R (fun z => if z.im = 0 then 0 else ((T ‖z‖ : ℝ) : ℂ)) T :=
  ⟨h.anti, fun z hz hzR => by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hz (by simp [h])
    simp only [hz, ite_false]
    rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (h.nonneg ⟨hz0, hzR⟩)], h.finite⟩

/-- The deviatoric stress and the von Mises stress are of the order of the envelope. -/
theorem mises_bounds {a b c d t : ℝ} (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t) (hd : |d| ≤ t) :
    √(((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 + 3 * d ^ 2) ≤ 3 * t ∧
      |a - (a + b + c) / 3| ≤ 2 * t ∧ |b - (a + b + c) / 3| ≤ 2 * t ∧ |d| ≤ 2 * t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans ha
  rw [abs_le] at ha hb hc
  have hd2 : d ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h1 : ∀ x y : ℝ, -t ≤ x ∧ x ≤ t → -t ≤ y ∧ y ≤ t → (x - y) ^ 2 ≤ (2 * t) ^ 2 :=
    fun x y hx hy => sq_le_sq' (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1])
  refine ⟨sqrt_le_iff.2 ⟨by linarith, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, by linarith⟩
  · nlinarith [h1 a b ha hb, h1 b c hb hc, h1 c a hc ha]
  all_goals linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

/-- The creep strains near the tip are bounded but for a multiple of `|y|^(-(n-1)/(n+1))`. -/
theorem plane_creep_bound (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hA : 0 ≤ A) (hv : 0 < v) (hn : 1 < n) (hR : 0 < R) :
    ∃ M, 0 ≤ M ∧ ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 →
      |F.cxx p| ≤ M + |p.2| ^ (1 - 2 * n / (n + 1)) ∧
      |F.cyy p| ≤ M + |p.2| ^ (1 - 2 * n / (n + 1)) ∧
      |F.cxy p| ≤ M + |p.2| ^ (1 - 2 * n / (n + 1)) := by
  obtain ⟨c₀, hc₀⟩ := hc.entry
  set B := 3 / 2 * (A / v) * 3 ^ (n - 1) * 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have rate : ∀ x y s : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 → |s| ≤ 2 * T (√(x ^ 2 + y ^ 2)) →
      ‖-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * s)‖ ≤ B * T (√(x ^ 2 + y ^ 2)) ^ n := by
    intro x y s hy hxy hs
    obtain ⟨b1, b2, b3, b4⟩ := h.bound (x, y) hy hxy
    simp only at b1 b2 b3 b4
    set t := T (√(x ^ 2 + y ^ 2))
    have ht : 0 ≤ t := (abs_nonneg _).trans b1
    have hm : F.mises (x, y) ≤ 3 * t := (mises_bounds b1 b2 b4 b3).1
    have hm0 : 0 ≤ F.mises (x, y) := sqrt_nonneg _
    have ht1 : t ^ (n - 1) * t = t ^ n := by
      rcases ht.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, zero_rpow (by linarith)]
      · rw [← rpow_add_one h0.ne', sub_add_cancel]
    have hp : F.mises (x, y) ^ (n - 1) ≤ 3 ^ (n - 1) * t ^ (n - 1) := by
      rw [← mul_rpow (by norm_num) ht]
      exact rpow_le_rpow hm0 hm (by linarith)
    rw [norm_neg, norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 3 / 2 * (A / v) * (3 ^ (n - 1) * t ^ (n - 1)) * (2 * t) := by gcongr
      _ = B * (t ^ (n - 1) * t) := by rw [hB]; ring
      _ = _ := by rw [ht1]
  -- the same for every component `f`, with the deviatoric stress `s`
  have one : ∀ f s : ℝ × ℝ → ℝ, (∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 →
        HasDerivAt (fun t => f (t, y))
          (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * s (x, y))) x ∧
        |s (x, y)| ≤ 2 * T (√(x ^ 2 + y ^ 2))) →
      (∀ y : ℝ, y ≠ 0 → |y| ≤ R → |f (√(R ^ 2 - y ^ 2), y)| ≤ c₀) →
      ∃ M, 0 ≤ M ∧ ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 →
        |f p| ≤ M + |p.2| ^ (1 - 2 * n / (n + 1)) := by
    intro f s hs hf
    obtain ⟨M, hM, H⟩ := line_bound h.scalar (c := fun x y => f (x, y)) hB0
      (fun x y hy hxy => (hs x y hy hxy).1)
      (fun x y hy hxy => rate x y _ hy hxy (hs x y hy hxy).2) ⟨c₀, hf⟩ hn hR one_pos
    exact ⟨M, hM, fun p hp hpR => by simpa using H p.1 p.2 hp hpR⟩
  obtain ⟨M₁, hM₁, H₁⟩ := one F.cxx (fun p => F.σxx p - F.mean p) (fun x y hy hxy => by
    obtain ⟨b1, b2, b3, b4⟩ := h.bound (x, y) hy hxy
    exact ⟨(hc.flow x y hy hxy).1, (mises_bounds b1 b2 b4 b3).2.1⟩)
    fun y hy hyR => (hc₀ y hy hyR).1
  obtain ⟨M₂, hM₂, H₂⟩ := one F.cyy (fun p => F.σyy p - F.mean p) (fun x y hy hxy => by
    obtain ⟨b1, b2, b3, b4⟩ := h.bound (x, y) hy hxy
    exact ⟨(hc.flow x y hy hxy).2.1, (mises_bounds b1 b2 b4 b3).2.2.1⟩)
    fun y hy hyR => (hc₀ y hy hyR).2.1
  obtain ⟨M₃, hM₃, H₃⟩ := one F.cxy F.σxy (fun x y hy hxy => by
    obtain ⟨b1, b2, b3, b4⟩ := h.bound (x, y) hy hxy
    exact ⟨(hc.flow x y hy hxy).2.2, (mises_bounds b1 b2 b4 b3).2.2.2⟩)
    fun y hy hyR => (hc₀ y hy hyR).2.2
  exact ⟨M₁ + M₂ + M₃, by positivity, fun p hp hpR =>
    ⟨by linarith [H₁ p hp hpR], by linarith [H₂ p hp hpR], by linarith [H₃ p hp hpR]⟩⟩

/-- The part of the flux that contains the rotation differs from an expression in the strains by a
divergence. -/
theorem hasFDerivAt_jacobian {a b c w₁ w₂ ψ S Q u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {a' b' c' w₁' w₂' ψ' S' Q' u₁' u₂' : ℝ × ℝ →L[ℝ] ℝ} (ha : HasFDerivAt a a' p)
    (hb : HasFDerivAt b b' p) (hc : HasFDerivAt c c' p) (hw₁ : HasFDerivAt w₁ w₁' p)
    (hw₂ : HasFDerivAt w₂ w₂' p) (hψ : HasFDerivAt ψ ψ' p) (hS : HasFDerivAt S S' p)
    (hQ : HasFDerivAt Q Q' p) (hu₁ : HasFDerivAt u₁ u₁' p) (hu₂ : HasFDerivAt u₂ u₂' p)
    (hab : a' (0, 1) = b' (1, 0)) (hbc : b' (0, 1) = c' (1, 0)) (h1x : w₁' (1, 0) = a p)
    (h1y : w₁' (0, 1) = b p) (h2x : w₂' (1, 0) = b p) (h2y : w₂' (0, 1) = c p)
    (hψx : ψ' (1, 0) = S p) (hψy : ψ' (0, 1) = -Q p) (heq : Q' (1, 0) + S' (0, 1) = 0) :
    ∃ K' G' : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt
      (fun p => (c p * ψ p - w₂ p * Q p) * u₁ p - (b p * ψ p - w₁ p * Q p) * u₂ p) K' p ∧
      HasFDerivAt
        (fun p => (a p * ψ p + w₁ p * S p) * u₂ p - (b p * ψ p + w₂ p * S p) * u₁ p) G' p ∧
      K' (1, 0) + G' (0, 1) =
        (c p * ψ p - w₂ p * Q p) * u₁' (1, 0) - (b p * ψ p + w₂ p * S p) * u₁' (0, 1)
          - (b p * ψ p - w₁ p * Q p) * u₂' (1, 0) + (a p * ψ p + w₁ p * S p) * u₂' (0, 1) := by
  refine ⟨_, _,
    (((hc.mul hψ).sub (hw₂.mul hQ)).mul hu₁).sub (((hb.mul hψ).sub (hw₁.mul hQ)).mul hu₂),
    (((ha.mul hψ).add (hw₁.mul hS)).mul hu₂).sub (((hb.mul hψ).add (hw₂.mul hS)).mul hu₁), ?_⟩
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hab, hbc, h1x, h1y, h2x, h2y, hψx, hψy,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  linear_combination (w₁ p * u₂ p - w₂ p * u₁ p) * heq

end GrowingCrack
