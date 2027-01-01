module

public import CrackTipEnergy.CutOff
public import CrackTipEnergy.ForceFunction
public import CrackTipEnergy.PlaneProblem

/-!
# The flux in the ring between two circles

`fluxTerm` is the flux of energy at a point of the plane. Times the weight it splits into a part
that contains only strains (`strainPart`) and a part with the rotation (`rotPart`, `flux_split`).
`RingData` collects what the proof uses of the crack, and `strainPart_bound` bounds the first part.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}

/-- The energy flux vector `U·e_x - σ·∂u/∂x`, multiplied by the vector from the tip to the point. -/
noncomputable def fluxTerm (E ν : ℝ) (F : PlaneFields) (p : ℝ × ℝ) : ℝ :=
  p.1 * (F.energy E ν p - F.σxx p * F.uxx p - F.σxy p * F.uyx p)
    - p.2 * (F.σxy p * F.uxx p + F.σyy p * F.uyx p)

theorem hooke_bounds (F : PlaneFields) (hE : 0 < E) (p : ℝ × ℝ) {t : ℝ} (hxx : |F.σxx p| ≤ t)
    (hyy : |F.σyy p| ≤ t) (hxy : |F.σxy p| ≤ t) (hzz : |F.σzz p| ≤ t) :
    |F.exx E ν p| ≤ (1 + 2 * |ν|) / E * t ∧ |F.eyy E ν p| ≤ (1 + 2 * |ν|) / E * t ∧
    |F.exy E ν p| ≤ (1 + 2 * |ν|) / E * t ∧
    |F.energy E ν p| ≤ 5 / 2 * t * ((1 + 2 * |ν|) / E * t) := by
  have ht : 0 ≤ t := (abs_nonneg _).trans hxx
  have normal : ∀ a b c : ℝ, |a| ≤ t → |b| ≤ t → |c| ≤ t →
      |(a - ν * (b + c)) / E| ≤ (1 + 2 * |ν|) / E * t := by
    intro a b c ha hb hc
    rw [abs_div, abs_of_pos hE, div_mul_eq_mul_div]
    gcongr
    calc |a - ν * (b + c)| ≤ |a| + |ν * (b + c)| := abs_sub _ _
      _ ≤ t + |ν| * (t + t) := by
        rw [abs_mul]
        gcongr
        exact (abs_add_le _ _).trans (add_le_add hb hc)
      _ = _ := by ring
  have s1 : |F.exx E ν p| ≤ (1 + 2 * |ν|) / E * t := normal _ _ _ hxx hyy hzz
  have s2 : |F.eyy E ν p| ≤ (1 + 2 * |ν|) / E * t := normal _ _ _ hyy hxx hzz
  have s3 : |F.ezz E ν p| ≤ (1 + 2 * |ν|) / E * t := normal _ _ _ hzz hxx hyy
  have s4 : |F.exy E ν p| ≤ (1 + 2 * |ν|) / E * t := by
    rw [PlaneFields.exy, abs_div, abs_of_pos hE, abs_mul, div_mul_eq_mul_div]
    gcongr
    calc |1 + ν| ≤ |1| + |ν| := abs_add_le _ _
      _ ≤ 1 + 2 * |ν| := by
        rw [abs_one]
        linarith [abs_nonneg ν]
  refine ⟨s1, s2, s4, ?_⟩
  set e := (1 + 2 * |ν|) / E * t
  have m : ∀ a b : ℝ, |a| ≤ t → |b| ≤ e → |a * b| ≤ t * e := fun a b ha hb => by
    rw [abs_mul]
    gcongr
  have m1 := abs_le.1 (m _ _ hxx s1)
  have m2 := abs_le.1 (m _ _ hyy s2)
  have m3 := abs_le.1 (m _ _ hzz s3)
  have m4 := abs_le.1 (m _ _ hxy s4)
  rw [PlaneFields.energy, abs_le]
  constructor <;> nlinarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2]

theorem intervalIntegrable_abs_rpow {a : ℝ} (ha : -1 < a) (x y : ℝ) :
    IntervalIntegrable (fun s : ℝ => |s| ^ a) volume x y := by
  have pos : ∀ b, 0 ≤ b → IntervalIntegrable (fun s : ℝ => |s| ^ a) volume 0 b := fun b hb =>
    (intervalIntegral.intervalIntegrable_rpow' ha).congr fun s hs => by
      rw [uIoc_of_le hb] at hs
      simp only [abs_of_pos hs.1]
  have all : ∀ b, IntervalIntegrable (fun s : ℝ => |s| ^ a) volume 0 b := by
    intro b
    rcases le_total 0 b with hb | hb
    · exact pos b hb
    · simpa using IntervalIntegrable.comp_sub_left (pos (-b) (by linarith)) 0
  exact (all x).symm.trans (all y)

theorem integral_abs_rpow {a : ℝ} (ha : -1 < a) (hr : 0 < r) :
    ∫ y in (-r)..r, |y| ^ a = 2 * (r ^ (a + 1) / (a + 1)) := by
  have half : ∫ y in (0:ℝ)..r, |y| ^ a = r ^ (a + 1) / (a + 1) := by
    rw [intervalIntegral.integral_congr (g := fun y => y ^ a) (fun y hy => by
      rw [uIcc_of_le hr.le] at hy
      simp only [abs_of_nonneg hy.1]), integral_rpow (Or.inl ha),
      zero_rpow (by linarith), sub_zero]
  have other : ∫ y in (-r)..(0:ℝ), |y| ^ a = r ^ (a + 1) / (a + 1) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := r) (fun y : ℝ => |y| ^ a)
    simp only [abs_neg, neg_zero] at this
    rw [← this, half]
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_abs_rpow ha _ 0)
    (intervalIntegrable_abs_rpow ha 0 _), half, other]
  ring

/-- The ring between the circles of radius `r/2` and `r`. -/
def annulus (r : ℝ) : Set (ℝ × ℝ) := {p | r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2}

theorem mem_annulus {p : ℝ × ℝ} :
    p ∈ annulus r ↔ r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2 := by
  simp [annulus]

/-- What the proof uses of a crack in the ring: a force function `ψ`, a bound `t` for the stress,
`b` for the displacement and `C + |y|^a` for the strain. -/
structure RingData (E ν : ℝ) (F : PlaneFields) (R r t b C a : ℝ) (ψ : ℝ × ℝ → ℝ) : Prop where
  /-- The ring has a size. -/
  hr : 0 < r
  /-- The ring lies in the disc of radius `R`. -/
  hrR : r < R
  /-- The bound of the stress is not negative. -/
  ht : 0 ≤ t
  /-- The bound of the displacement is not negative. -/
  hb : 0 ≤ b
  /-- The constant part of the bound of the strain is not negative. -/
  hC : 0 ≤ C
  /-- `ψ` has the gradient `(σ_yy, -σ_xy)`. -/
  deriv : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    HasFDerivAt ψ
      (F.σyy p • ContinuousLinearMap.fst ℝ ℝ ℝ - F.σxy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p
  /-- The bounds of the stresses, of `ψ` and of the displacements in the ring. -/
  size : ∀ p ∈ annulus r, p.2 ≠ 0 →
    |F.σxx p| ≤ t ∧ |F.σyy p| ≤ t ∧ |F.σxy p| ≤ t ∧ |F.σzz p| ≤ t ∧
    |ψ p| ≤ 4 * (r * t) ∧ |F.ux p| ≤ b ∧ |F.uy p| ≤ b
  /-- The bounds of the strains and of the elastic energy in the ring. -/
  strain : ∀ p ∈ annulus r, p.2 ≠ 0 →
    |F.uxx p| ≤ C + |p.2| ^ a ∧ |F.uyy p| ≤ C + |p.2| ^ a ∧
    |F.uxy p + F.uyx p| ≤ 2 * (C + |p.2| ^ a) ∧ |F.energy E ν p| ≤ 5 / 2 * t * C
  /-- `ψ` vanishes on the faces of the crack. -/
  face : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => ψ (x, y)) (𝓝[≠] 0) (𝓝 0)
  /-- `ψ` does not jump over the line ahead of the tip. -/
  ahead : ∀ x ∈ Ioo 0 R, Tendsto (fun y => ψ (x, y) - ψ (x, -y)) (𝓝[>] 0) (𝓝 0)

/-- Every crack of T3 gives this data on each ring with `r < R/2`. -/
theorem exists_ringData (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hE : 0 < E) (hn : 1 < n) (hR : 0 < R) {M a₀ : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 →
      |F.cxx p| ≤ M + |p.2| ^ a₀ ∧ |F.cyy p| ≤ M + |p.2| ^ a₀ ∧ |F.cxy p| ≤ M + |p.2| ^ a₀)
    (hr : 0 < r) (hrR : r < R / 2) :
    ∃ ψ b, RingData E ν F R r (T (r / 4)) b ((1 + 2 * |ν|) / E * T (r / 4) + M) a₀ ψ := by
  set t := T (r / 4) with ht
  have hr4 : r / 4 ∈ Ioc 0 R := ⟨by positivity, by linarith⟩
  have ht0 : 0 ≤ t := h.nonneg hr4
  set ce := (1 + 2 * |ν|) / E with hce
  have hce0 : 0 ≤ ce := by positivity
  have hrR2 : r ^ 2 < R ^ 2 := by nlinarith
  obtain ⟨ψ, dψ, bψ, fψ, aψ⟩ :=
    exists_force (S := F.σyy) (Q := F.σxy) hR hn h.anti (fun r hr => h.nonneg hr) h.finite
      (fun p hp hpR => (hc.smooth p hp hpR).1) (fun p hp hpR => (hc.smooth p hp hpR).2.1)
      hc.equilibrium (fun p hp hpR => (h.bound p hp hpR.le).2.1)
      (fun p hp hpR => (h.bound p hp hpR.le).2.2.1) hc.faces (fun x hx => (hc.ahead x hx).1)
  obtain ⟨b, hb⟩ := hc.bounded (r / 2) ⟨by positivity, by linarith⟩
  have hb0 : 0 ≤ b := by
    have := (hb (0, 3 / 4 * r) (by simp only; positivity) (by simp only; nlinarith)
      (by simp only; nlinarith)).1
    exact (abs_nonneg _).trans this
  have ring_facts : ∀ p ∈ annulus r, p.2 ≠ 0 →
      |F.σxx p| ≤ t ∧ |F.σyy p| ≤ t ∧ |F.σxy p| ≤ t ∧ |F.σzz p| ≤ t ∧
      |ψ p| ≤ 4 * (r * t) ∧ |F.ux p| ≤ b ∧ |F.uy p| ≤ b := by
    intro p hp hp2
    obtain ⟨h1, h2⟩ := mem_annulus.1 hp
    have h3 : p.1 ^ 2 + p.2 ^ 2 < R ^ 2 := h2.trans hrR2
    have h4 : r / 4 ≤ √(p.1 ^ 2 + p.2 ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    have h5 : √(p.1 ^ 2 + p.2 ^ 2) ≤ R := (sqrt_le_sqrt h3.le).trans (sqrt_sq hR.le).le
    have h6 : T (√(p.1 ^ 2 + p.2 ^ 2)) ≤ t := h.anti hr4 ⟨hr4.1.trans_le h4, h5⟩ h4
    obtain ⟨b1, b2, b3, b4⟩ := h.bound p hp2 h3.le
    obtain ⟨b5, b6⟩ := hb p hp2 (by nlinarith) h3
    refine ⟨b1.trans h6, b2.trans h6, b3.trans h6, b4.trans h6, ?_, b5, b6⟩
    set a := max |p.1| |p.2| with ha
    have x1 : p.1 ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs p.1]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have x2 : p.2 ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs p.2]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    have a0 : 0 < a := lt_max_of_lt_right (abs_pos.2 hp2)
    have a1 : a ≤ r := max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hr.le)
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hr.le)
    have a2 : r / 4 ≤ a := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have a3 : T a ≤ t := h.anti hr4 ⟨a0, by linarith⟩ a2
    have := bψ a p.1 p.2 a0 (by nlinarith) hp2 rfl
    refine this.trans ?_
    have : 0 ≤ T a := h.nonneg ⟨a0, by linarith⟩
    gcongr
  have ring_strain : ∀ p ∈ annulus r, p.2 ≠ 0 →
      |F.uxx p| ≤ ce * t + M + |p.2| ^ a₀ ∧ |F.uyy p| ≤ ce * t + M + |p.2| ^ a₀ ∧
      |F.uxy p + F.uyx p| ≤ 2 * (ce * t + M + |p.2| ^ a₀) ∧
      |F.energy E ν p| ≤ 5 / 2 * t * (ce * t + M) := by
    intro p hp hp2
    obtain ⟨b1, b2, b3, b4, -⟩ := ring_facts p hp hp2
    have h3 : p.1 ^ 2 + p.2 ^ 2 < R ^ 2 := (mem_annulus.1 hp).2.trans hrR2
    obtain ⟨e1, e2, e3, e4⟩ := hooke_bounds (ν := ν) F hE p b1 b2 b3 b4
    obtain ⟨c1, c2, c3⟩ := hM p hp2 h3.le
    obtain ⟨s1, s2, s3⟩ := hc.strain p hp2 h3
    refine ⟨?_, ?_, ?_, e4.trans (by gcongr; linarith)⟩
    · rw [s1]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [s2]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [s3, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by norm_num)
  exact ⟨ψ, b, hr, by linarith, ht0, hb0, by positivity, dψ, ring_facts, ring_strain, fψ, aψ⟩

/-- The part of the flux that contains the rotation. It is a divergence. -/
noncomputable def rotPart (κ κ₁ : ℝ → ℝ) (r : ℝ) (F : PlaneFields) (ψ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p) * F.uxx p
    - (w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p) * F.uxy p
    - (w₁₂ κ₁ r p * ψ p - w₁ κ r p * F.σxy p) * F.uyx p
    + (w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p) * F.uyy p

/-- The rest of the flux. It contains strains only. -/
noncomputable def strainPart (κ κ₁ : ℝ → ℝ) (E ν r : ℝ) (F : PlaneFields) (ψ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  w₁ κ r p * F.energy E ν p - (w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p
    - (w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p) * (F.uxy p + F.uyx p)
    + (w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p) * F.uxx p
    + (w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p) * F.uyy p

theorem flux_split (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p =
    strainPart κ κ₁ E ν r F ψ p - rotPart κ κ₁ r F ψ p := by
  simp only [strainPart, rotPart, w₁, w₂, fluxTerm]
  ring

theorem parts_zero (hκ : IsWeight κ κ₁ κ₂ H) (hr : 0 < r) (ψ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∉ annulus r) : strainPart κ κ₁ E ν r F ψ p = 0 ∧ rotPart κ κ₁ r F ψ p = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cutoff_zero hκ hr (fun h => hp (mem_annulus.2 h))
  simp [strainPart, rotPart, h1, h2, h3, h4, h5]

variable {t b C a : ℝ} {ψ : ℝ × ℝ → ℝ}

theorem force_terms (hκ : IsWeight κ κ₁ κ₂ H) (d : RingData E ν F R r t b C a ψ) {p : ℝ × ℝ}
    (hp : p ∈ annulus r) (hp2 : p.2 ≠ 0) :
    |w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p| ≤ 26 * (H * t / r) ∧
    |w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p| ≤ 26 * (H * t / r) ∧
    |w₁₂ κ₁ r p * ψ p - w₁ κ r p * F.σxy p| ≤ 26 * (H * t / r) ∧
    |w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p| ≤ 26 * (H * t / r) := by
  have hr := d.hr
  have ht := d.ht
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  obtain ⟨-, b2, b3, -, b5, -⟩ := d.size p hp hp2
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := cutoff_bound hκ hr p
  have key : ∀ x y z w : ℝ, |x| ≤ 6 * H / r ^ 2 → |y| ≤ 4 * (r * t) → |z| ≤ 2 * H / r → |w| ≤ t →
      |x * y| + |z * w| ≤ 26 * (H * t / r) := by
    intro x y z w hx hy hz hw
    rw [abs_mul, abs_mul]
    calc _ ≤ 6 * H / r ^ 2 * (4 * (r * t)) + 2 * H / r * t := by gcongr
      _ = _ := by
        field_simp
        ring
  exact ⟨(abs_add_le _ _).trans (key _ _ _ _ c3 b5 c1 b2),
    (abs_add_le _ _).trans (key _ _ _ _ c4 b5 c2 b2),
    (abs_sub _ _).trans (key _ _ _ _ c4 b5 c1 b3), (abs_sub _ _).trans (key _ _ _ _ c5 b5 c2 b3)⟩

theorem strainPart_bound (hκ : IsWeight κ κ₁ κ₂ H) (d : RingData E ν F R r t b C a ψ) {p : ℝ × ℝ}
    (hp2 : p.2 ≠ 0) : |strainPart κ κ₁ E ν r F ψ p| ≤ 113 * (H * t / r) * (C + |p.2| ^ a) := by
  have hr := d.hr
  have ht := d.ht
  have hC := d.hC
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  have hHt : 0 ≤ H * t / r := by positivity
  have he : 0 ≤ C + |p.2| ^ a := by positivity
  by_cases hp : p ∈ annulus r
  · obtain ⟨b1, b2, b3, b4, -⟩ := d.size p hp hp2
    obtain ⟨s1, s2, s3, s4⟩ := d.strain p hp hp2
    obtain ⟨g1, g2, g3, g4⟩ := force_terms hκ d hp hp2
    obtain ⟨c1, c2, -⟩ := cutoff_bound hκ hr p
    set e := C + |p.2| ^ a with hedef
    have hcte : C ≤ e := le_add_of_nonneg_right (by positivity)
    have x1 : |w₁ κ r p * F.energy E ν p| ≤ 5 * (H * t / r) * e := by
      rw [abs_mul]
      calc _ ≤ 2 * H / r * (5 / 2 * t * C) := by gcongr
        _ ≤ 2 * H / r * (5 / 2 * t * e) := by gcongr
        _ = _ := by ring
    have x2 : |(w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p| ≤ 4 * (H * t / r) * e := by
      rw [abs_mul]
      have : |w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p| ≤ 4 * (H * t / r) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc _ ≤ 2 * H / r * t + 2 * H / r * t := by gcongr
          _ = _ := by ring
      gcongr
    have x3 : |(w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p) * (F.uxy p + F.uyx p)| ≤
        26 * (H * t / r) * (2 * e) := by
      rw [abs_mul]
      gcongr
    have x4 : |(w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p) * F.uxx p| ≤ 26 * (H * t / r) * e := by
      rw [abs_mul]
      gcongr
    have x5 : |(w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p) * F.uyy p| ≤ 26 * (H * t / r) * e := by
      rw [abs_mul]
      gcongr
    rw [abs_le] at x1 x2 x3 x4 x5 ⊢
    simp only [strainPart]
    constructor <;> linarith [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4.1, x4.2, x5.1, x5.2]
  · rw [(parts_zero hκ hr ψ hp).1, abs_zero]
    positivity

end GrowingCrack
