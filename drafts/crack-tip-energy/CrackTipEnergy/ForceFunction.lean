module

public import CrackTipEnergy.Divergence
public import CrackTipEnergy.Envelope

/-!
# Force function of the vertical forces

If the stresses `σ_yy` and `σ_xy` balance the vertical forces and the faces of the crack carry no
normal traction, the vertical force between a face and a point is a function `ψ` of the point. It is
at most of the order of stress times distance. `exists_force_upper` constructs it in the upper half
of the disc, `exists_force` on both sides of the crack.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {R : ℝ} {T : ℝ → ℝ}

/-- The upper half of the disc of radius `R`, without its edge and without the line `y = 0`. -/
def upper (R : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2}

theorem upper_convex (R : ℝ) : Convex ℝ (upper R) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hq
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · rw [← h]
      simpa using h3
    · nlinarith [mul_pos h h1, mul_nonneg hb h3.le]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have e : (a * p.1 + (1 - a) * q.1) ^ 2 + (a * p.2 + (1 - a) * q.2) ^ 2
        = a * (p.1 ^ 2 + p.2 ^ 2) + (1 - a) * (q.1 ^ 2 + q.2 ^ 2)
          - a * (1 - a) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by ring
    have e1 : 0 ≤ a * (1 - a) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
    rcases ha.eq_or_lt with h | h
    · rw [e, ← h]
      nlinarith
    · nlinarith [mul_lt_mul_of_pos_left h2 h, mul_le_mul_of_nonneg_left h4.le hb]

theorem upper_open (R : ℝ) : IsOpen (upper R) := by
  have : upper R = {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} := by
    ext p
    simp [upper]
  rw [this]
  exact (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (by fun_prop) continuous_const)

/-- A linear function of the plane is fixed by its two values on the axes. -/
theorem linear_eq (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) : L w = w.1 * L (1, 0) + w.2 * L (0, 1) := by
  have : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The upper half of the disc begins at once above every point of its diameter. -/
theorem upper_above {x : ℝ} (hx : x ∈ Ioo (-R) R) : ∀ᶠ y in 𝓝[>] (0 : ℝ), (x, y) ∈ upper R := by
  have h0 : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  filter_upwards [Ioo_mem_nhdsGT (sqrt_pos.2 h0)] with y hy
  have := (lt_sqrt hy.1.le).1 hy.2
  exact ⟨hy.1, by linarith⟩

/-- The envelope at a point is at most its value at a smaller distance `d` from the tip. -/
theorem upper_envelope (hR : 0 < R) (hT : AntitoneOn T (Ioc 0 R)) {p : ℝ × ℝ} (hp : p ∈ upper R)
    {d : ℝ} (hd : 0 < d) (hdp : d ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : T (√(p.1 ^ 2 + p.2 ^ 2)) ≤ T d := by
  have h1 : d ≤ √(p.1 ^ 2 + p.2 ^ 2) := le_sqrt_of_sq_le hdp
  have h2 : √(p.1 ^ 2 + p.2 ^ 2) ≤ R := (sqrt_le_sqrt hp.2.le).trans (sqrt_sq hR.le).le
  exact hT ⟨hd, h1.trans h2⟩ ⟨hd.trans_le h1, h2⟩ h1

/-- Vertical equilibrium: the form `σ_yy dx - σ_xy dy` is closed, so it has a primitive in the upper
half of the disc. -/
theorem exists_primitive_upper {S Q : ℝ × ℝ → ℝ} (hS : ∀ p ∈ upper R, DifferentiableAt ℝ S p)
    (hQ : ∀ p ∈ upper R, DifferentiableAt ℝ Q p)
    (heq : ∀ p ∈ upper R, fderiv ℝ Q p (1, 0) + fderiv ℝ S p (0, 1) = 0) :
    ∃ ψ : ℝ × ℝ → ℝ, ∀ p ∈ upper R,
      HasFDerivAt ψ (S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
      HasDerivAt (fun s => ψ (s, p.2)) (S p) p.1 ∧ HasDerivAt (fun s => ψ (p.1, s)) (-Q p) p.2 := by
  have hω : ∀ p ∈ upper R, DifferentiableAt ℝ
      (fun p => S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p hp => ((hS p hp).smul_const _).sub ((hQ p hp).smul_const _)
  obtain ⟨ψ, hψ⟩ := (upper_convex R).exists_forall_hasFDerivAt_of_fderiv_symmetric (upper_open R)
    (ω := fun p => S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun p hp => (hω p hp).differentiableWithinAt) (by
      intro p hp a b
      have hd : HasFDerivAt
          (fun p => S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((fderiv ℝ S p).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
            - (fderiv ℝ Q p).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        ((hS p hp).hasFDerivAt.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).sub
          ((hQ p hp).hasFDerivAt.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
      rw [hd.fderiv]
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      rw [linear_eq (fderiv ℝ S p) a, linear_eq (fderiv ℝ S p) b, linear_eq (fderiv ℝ Q p) a,
        linear_eq (fderiv ℝ Q p) b]
      linear_combination (a.2 * b.1 - a.1 * b.2) * heq p hp)
  refine ⟨ψ, fun p hp => ⟨hψ p hp, ?_, ?_⟩⟩
  · have := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1 (hψ p hp)
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    simpa [Function.comp_def] using this
  · have := HasFDerivAt.comp_hasDerivAt (f := fun s => (p.1, s)) p.2 (hψ p hp)
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    simpa [Function.comp_def] using this

/-- The primitive has one limit `ℓ` on the whole face, because the face carries no normal
traction. -/
theorem primitive_face {S ψ : ℝ × ℝ → ℝ} {ℓ : ℝ} (hR : 0 < R) (hT : AntitoneOn T (Ioc 0 R))
    (hS : ∀ p ∈ upper R, DifferentiableAt ℝ S p)
    (hx : ∀ p ∈ upper R, HasDerivAt (fun s => ψ (s, p.2)) (S p) p.1)
    (bS : ∀ p ∈ upper R, |S p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (face : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => S (x, y)) (𝓝[>] 0) (𝓝 0))
    (hℓ : Tendsto (fun y => ψ (-(R / 2), y)) (𝓝[>] 0) (𝓝 ℓ)) {x : ℝ} (hx' : x ∈ Ioo (-R) 0) :
    Tendsto (fun y => ψ (x, y) - ℓ) (𝓝[>] 0) (𝓝 0) := by
  set b := min |x| (R / 2) with hb
  have hb0 : 0 < b := lt_min (abs_pos.2 hx'.2.ne) (half_pos hR)
  have hseg : ∀ s ∈ uIcc (-(R / 2)) x, s ≤ -b ∧ -(max |x| (R / 2)) ≤ s := by
    intro s hs
    rw [abs_of_neg hx'.2] at *
    constructor
    · rcases le_max_iff.1 hs.2 with h | h
      · linarith [min_le_right (-x) (R / 2)]
      · linarith [min_le_left (-x) (R / 2)]
    · rcases min_le_iff.1 hs.1 with h | h
      · linarith [le_max_right (-x) (R / 2)]
      · linarith [le_max_left (-x) (R / 2)]
  have hup : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ s ∈ uIcc (-(R / 2)) x, (s, y) ∈ upper R := by
    have hM : -(max |x| (R / 2)) ∈ Ioo (-R) R := by
      rw [abs_of_neg hx'.2]
      have h1 : max (-x) (R / 2) < R := max_lt (by linarith [hx'.1]) (by linarith)
      have h2 : 0 < max (-x) (R / 2) := lt_max_of_lt_right (half_pos hR)
      exact ⟨by linarith, by linarith⟩
    filter_upwards [upper_above hM] with y hy' s hs
    refine ⟨hy'.1, ?_⟩
    have := hseg s hs
    have h2 := hy'.2
    simp only at h2 ⊢
    nlinarith
  have key : Tendsto (fun y => ∫ s in (-(R / 2))..x, S (s, y)) (𝓝[>] 0)
      (𝓝 (∫ _s in (-(R / 2))..x, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => T b) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hup] with y hy'
      have : ContinuousOn (fun s => S (s, y)) (uIcc (-(R / 2)) x) := fun s hs =>
        (continuousAt_line (hS _ (hy' s hs)).continuousAt).continuousWithinAt
      exact (this.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hup] with y hy'
      refine ae_of_all _ fun s hs => ?_
      have hs' := uIoc_subset_uIcc hs
      refine (bS _ (hy' s hs')).trans (upper_envelope hR hT (hy' s hs') hb0 ?_)
      have := (hseg s hs').1
      simp only
      nlinarith [sq_nonneg y]
    · refine ae_of_all _ fun s hs => face s ?_
      have hs' := hseg s (uIoc_subset_uIcc hs)
      rw [abs_of_neg hx'.2] at hs'
      have h1 : max (-x) (R / 2) < R := max_lt (by linarith [hx'.1]) (by linarith)
      exact ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
  rw [intervalIntegral.integral_zero] at key
  have hsum := key.add (hℓ.sub_const ℓ)
  rw [sub_self, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hup] with y hy'
  have hint : IntervalIntegrable (fun s => S (s, y)) volume (-(R / 2)) x := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    exact (continuousAt_line (hS _ (hy' s hs)).continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => ψ (s, y))
    (fun s hs => hx (s, y) (hy' s hs)) hint]
  ring

/-- **Force function in the upper half of the disc.** `S` is the stress `σ_yy`, `Q` the stress
`σ_xy`. If they are in equilibrium and the face carries no normal traction, the vertical force that
is transmitted between the face and a point is a function `ψ` of the point, and it is at most of the
order of stress times distance. -/
theorem exists_force_upper {S Q : ℝ × ℝ → ℝ} (hR : 0 < R) (hT : AntitoneOn T (Ioc 0 R))
    (hS : ∀ p ∈ upper R, DifferentiableAt ℝ S p) (hQ : ∀ p ∈ upper R, DifferentiableAt ℝ Q p)
    (heq : ∀ p ∈ upper R, fderiv ℝ Q p (1, 0) + fderiv ℝ S p (0, 1) = 0)
    (bS : ∀ p ∈ upper R, |S p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (bQ : ∀ p ∈ upper R, |Q p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (face : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => S (x, y)) (𝓝[>] 0) (𝓝 0)) :
    ∃ ψ : ℝ × ℝ → ℝ,
      (∀ p ∈ upper R, HasFDerivAt ψ
        (S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) ∧
      (∀ a x y, 0 < a → 2 * a ^ 2 < R ^ 2 → 0 < y → max |x| y = a → |ψ (x, y)| ≤ 4 * (a * T a)) ∧
      ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => ψ (x, y)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_primitive_upper hS hQ heq
  -- the primitive changes at most by stress times distance
  have vert : ∀ x y₁ y₂, x ≠ 0 → (x, y₁) ∈ upper R → (x, y₂) ∈ upper R →
      |ψ₀ (x, y₂) - ψ₀ (x, y₁)| ≤ T |x| * |y₂ - y₁| := by
    intro x y₁ y₂ hx0 h1 h2
    have hs : ∀ y ∈ uIcc y₁ y₂, (x, y) ∈ upper R := by
      intro y hy
      have hp : 0 < y := (lt_min h1.1 h2.1).trans_le hy.1
      refine ⟨hp, ?_⟩
      have e1 := h1.2
      have e2 := h2.2
      have e3 := h1.1
      have e4 := h2.1
      simp only at e1 e2 e3 e4 ⊢
      rcases le_max_iff.1 hy.2 with h | h <;> nlinarith
    refine (convex_uIcc y₁ y₂).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => ψ₀ (x, s))
      (f' := fun s => -Q (x, s)) (fun y hy' => (hψ₀ (x, y) (hs y hy')).2.2.hasDerivWithinAt)
      (fun y hy' => ?_) left_mem_uIcc right_mem_uIcc
    rw [norm_neg]
    refine (bQ _ (hs y hy')).trans (upper_envelope hR hT (hs y hy') (abs_pos.2 hx0) ?_)
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg y)
  have hori : ∀ x₁ x₂ y, (x₁, y) ∈ upper R → (x₂, y) ∈ upper R →
      |ψ₀ (x₂, y) - ψ₀ (x₁, y)| ≤ T y * |x₂ - x₁| := by
    intro x₁ x₂ y h1 h2
    have hs : ∀ x ∈ uIcc x₁ x₂, (x, y) ∈ upper R := by
      intro x hx'
      refine ⟨h1.1, ?_⟩
      have e1 := h1.2
      have e2 := h2.2
      simp only at e1 e2 ⊢
      rcases le_total 0 x with h | h
      · rcases le_max_iff.1 hx'.2 with h' | h' <;> nlinarith
      · rcases min_le_iff.1 hx'.1 with h' | h' <;> nlinarith
    refine (convex_uIcc x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => ψ₀ (s, y))
      (f' := fun s => S (s, y)) (fun x hx' => (hψ₀ (x, y) (hs x hx')).2.1.hasDerivWithinAt)
      (fun x hx' => ?_) left_mem_uIcc right_mem_uIcc
    exact (bS _ (hs x hx')).trans
      (upper_envelope hR hT (hs x hx') h1.1 (le_add_of_nonneg_left (sq_nonneg x)))
  -- the value on the face
  have hm : -(R / 2) ≠ 0 := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto (fun y => ψ₀ (-(R / 2), y)) (𝓝[>] 0) (𝓝 ℓ) := by
    have hlip : LipschitzOnWith (T |(-(R / 2))|).toNNReal (fun y => ψ₀ (-(R / 2), y))
        (Ioo 0 (R / 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₂ h2 y₁ h1 => ?_
      have hu : ∀ y ∈ Ioo 0 (R / 2), (-(R / 2), y) ∈ upper R := fun y hy' =>
        ⟨hy'.1, by simp only; nlinarith [hy'.1, hy'.2]⟩
      have := vert _ y₁ y₂ hm (hu _ h1) (hu _ h2)
      rw [dist_eq, dist_eq]
      exact this.trans (mul_le_mul_of_nonneg_right (le_coe_toNNReal _) (abs_nonneg _))
    obtain ⟨g, hg, hgeq⟩ := hlip.extend_real
    refine ⟨g 0, ((hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with y hy' using (hgeq hy').symm
  have hface : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => ψ₀ (x, y) - ℓ) (𝓝[>] 0) (𝓝 0) := fun x hx =>
    primitive_face hR hT hS (fun p hp => (hψ₀ p hp).2.1) bS face hℓ hx
  refine ⟨fun p => ψ₀ p - ℓ, fun p hp => (hψ₀ p hp).1.sub_const ℓ, ?_, hface⟩
  intro a x y ha haR hy0 hmax
  have hxa : |x| ≤ a := hmax ▸ le_max_left _ _
  have hya : y ≤ a := hmax ▸ le_max_right _ _
  have hin : ∀ s t, |s| ≤ a → 0 < t → t ≤ a → (s, t) ∈ upper R := fun s t hs ht hta => by
    refine ⟨ht, ?_⟩
    have h1 : s ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
    simp only
    nlinarith
  have haa : |(-a)| = a := by rw [abs_neg, abs_of_pos ha]
  have haR' : a < R := by nlinarith
  have hTa : 0 ≤ T a := by
    have h1 := (abs_nonneg _).trans (bS _ (hin 0 a (by simpa using ha.le) ha le_rfl))
    simpa [sqrt_sq ha.le] using h1
  -- up along the line `x = -a`, and from there along the line `y = a`
  have v1 : ∀ t, 0 < t → t ≤ a → |ψ₀ (-a, t) - ℓ| ≤ T a * a := by
    intro t ht hta
    have hl : Tendsto (fun s => |ψ₀ (-a, t) - ψ₀ (-a, s)|) (𝓝[>] 0) (𝓝 |ψ₀ (-a, t) - ℓ|) := by
      have h1 := hface (-a) ⟨by linarith, by linarith⟩
      have h2 := (h1.const_sub (ψ₀ (-a, t) - ℓ)).abs
      simpa using h2
    refine le_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    refine (vert (-a) s t (neg_ne_zero.2 ha.ne') (hin _ _ haa.le hs.1 (hs.2.le.trans hta))
      (hin _ _ haa.le ht hta)).trans ?_
    rw [haa, abs_of_pos (by linarith [hs.2])]
    exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hTa
  have v2 : ∀ s, |s| ≤ a → |ψ₀ (s, a) - ℓ| ≤ T a * (3 * a) := by
    intro s hs
    have h1 := hori (-a) s a (hin _ _ haa.le ha le_rfl) (hin _ _ hs ha le_rfl)
    have h2 := v1 a ha le_rfl
    have h3 : |s - -a| ≤ 2 * a := by
      rw [abs_le] at hs ⊢
      constructor <;> linarith [hs.1, hs.2]
    have h4 := mul_le_mul_of_nonneg_left h3 hTa
    have h5 := abs_add_le (ψ₀ (s, a) - ψ₀ (-a, a)) (ψ₀ (-a, a) - ℓ)
    rw [sub_add_sub_cancel] at h5
    linarith
  have hTaa : 0 ≤ T a * a := mul_nonneg hTa ha.le
  simp only
  rcases max_choice |x| y with h | h
  · rw [h] at hmax
    rcases abs_choice x with h' | h'
    · have hxa' : x = a := by rw [← h', hmax]
      have hmax' : |a| = a := abs_of_pos ha
      rw [hxa'] at hxa ⊢
      have h1 := vert a a y ha.ne' (hin _ _ hxa ha le_rfl) (hin _ _ hxa hy0 hya)
      have h2 := v2 a hxa
      have h3 : |y - a| ≤ a := by
        rw [abs_le]
        constructor <;> linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hTa
      rw [hmax'] at h1
      have h5 := abs_add_le (ψ₀ (a, y) - ψ₀ (a, a)) (ψ₀ (a, a) - ℓ)
      rw [sub_add_sub_cancel] at h5
      linarith
    · have hxa' : x = -a := by linarith
      rw [hxa']
      linarith [v1 y hy0 hya]
  · rw [h] at hmax
    rw [hmax]
    linarith [v2 x hxa]

/-- **Force function around the tip.** The same on both sides of the crack. It vanishes on both
faces and does not jump ahead of the tip, because the stress there does not jump and no force acts
on the tip itself. -/
theorem exists_force {n : ℝ} {S Q : ℝ × ℝ → ℝ} (hR : 0 < R) (hn : 1 < n)
    (hT : AntitoneOn T (Ioc 0 R)) (hT0 : ∀ r ∈ Ioc 0 R, 0 ≤ T r)
    (hfin : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R)
    (hS : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → DifferentiableAt ℝ S p)
    (hQ : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → DifferentiableAt ℝ Q p)
    (heq : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
      fderiv ℝ Q p (1, 0) + fderiv ℝ S p (0, 1) = 0)
    (bS : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → |S p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (bQ : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → |Q p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (face : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => S (x, y)) (𝓝[≠] 0) (𝓝 0))
    (ahead : ∀ x ∈ Ioo 0 R, Tendsto (fun y => S (x, y) - S (x, -y)) (𝓝[>] 0) (𝓝 0)) :
    ∃ ψ : ℝ × ℝ → ℝ,
      (∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → HasFDerivAt ψ
        (S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) ∧
      (∀ a x y, 0 < a → 2 * a ^ 2 < R ^ 2 → y ≠ 0 → max |x| |y| = a → |ψ (x, y)| ≤ 4 * (a * T a)) ∧
      (∀ x ∈ Ioo (-R) 0, Tendsto (fun y => ψ (x, y)) (𝓝[≠] 0) (𝓝 0)) ∧
      ∀ x ∈ Ioo 0 R, Tendsto (fun y => ψ (x, y) - ψ (x, -y)) (𝓝[>] 0) (𝓝 0) := by
  have hflip : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (q.1, -q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p =>
    (hasFDerivAt_fst).prodMk (hasFDerivAt_snd.neg)
  have hneg : Tendsto (fun y : ℝ => -y) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0:ℝ))
  have hgt : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun y hy => ne_of_gt hy
  have hlt : 𝓝[<] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun y hy => ne_of_lt hy
  obtain ⟨ψ₁, d₁, b₁, f₁⟩ :=
    exists_force_upper (S := S) (Q := Q) hR hT
      (fun p hp => hS p hp.1.ne' hp.2) (fun p hp => hQ p hp.1.ne' hp.2)
      (fun p hp => heq p hp.1.ne' hp.2)
      (fun p hp => bS p hp.1.ne' hp.2) (fun p hp => bQ p hp.1.ne' hp.2)
      (fun x hx => (face x hx).mono_left hgt)
  -- the lower half is the upper half of the mirrored field
  have low : ∀ p ∈ upper R, (p.1, -p.2).2 ≠ 0 ∧ (p.1, -p.2).1 ^ 2 + (p.1, -p.2).2 ^ 2 < R ^ 2 :=
    fun p hp => ⟨by simpa using hp.1.ne', by simpa using hp.2⟩
  have cS : ∀ p ∈ upper R, HasFDerivAt (fun q : ℝ × ℝ => S (q.1, -q.2))
      ((fderiv ℝ S (p.1, -p.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))) p := fun p hp =>
    HasFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, -q.2)) p
      (hS _ (low p hp).1 (low p hp).2).hasFDerivAt (hflip p)
  have cQ : ∀ p ∈ upper R, HasFDerivAt (fun q : ℝ × ℝ => -Q (q.1, -q.2))
      (-(fderiv ℝ Q (p.1, -p.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))) p := fun p hp =>
    (HasFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, -q.2)) p
      (hQ _ (low p hp).1 (low p hp).2).hasFDerivAt (hflip p)).neg
  obtain ⟨ψ₂, d₂, b₂, f₂⟩ :=
    exists_force_upper (S := fun q => S (q.1, -q.2)) (Q := fun q => -Q (q.1, -q.2)) hR hT
      (fun p hp => (cS p hp).differentiableAt) (fun p hp => (cQ p hp).differentiableAt)
      (fun p hp => by
        rw [(cS p hp).fderiv, (cQ p hp).fderiv]
        have h1 := heq _ (low p hp).1 (low p hp).2
        have h2 : fderiv ℝ S (p.1, -p.2) (0, -1) = -fderiv ℝ S (p.1, -p.2) (0, 1) := by
          rw [← map_neg]
          simp
        simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_zero]
        rw [h2]
        linarith)
      (fun p hp => by simpa using bS _ (low p hp).1 (low p hp).2)
      (fun p hp => by simpa using bQ _ (low p hp).1 (low p hp).2)
      (fun x hx => ((face x hx).mono_left hlt).comp hneg)
  refine ⟨fun p => if 0 < p.2 then ψ₁ p else ψ₂ (p.1, -p.2), ?_, ?_, ?_, ?_⟩
  · intro p hp hpR
    rcases lt_or_gt_of_ne hp with h | h
    · have hu : (p.1, -p.2) ∈ upper R := ⟨by simpa using h, by simpa using hpR⟩
      have h1 := HasFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, -q.2)) p (d₂ _ hu) (hflip p)
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => ψ₂ (q.1, -q.2))
          (S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have e : ((S ((p.1, -p.2).1, -(p.1, -p.2).2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            -Q ((p.1, -p.2).1, -(p.1, -p.2).2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)))
            = S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          apply ContinuousLinearMap.ext
          intro q
          simp [sub_eq_add_neg]
        rw [e] at h1
        exact h1
      refine h2.congr_of_eventuallyEq ?_
      have below := (isOpen_lt continuous_snd continuous_const).mem_nhds (x := p) h
      filter_upwards [below] with q hq
      exact ite_eq_right (not_lt.2 (le_of_lt hq))
    · refine (d₁ p ⟨h, hpR⟩).congr_of_eventuallyEq ?_
      have above := (isOpen_lt continuous_const continuous_snd).mem_nhds (x := p) h
      filter_upwards [above] with q hq
      exact ite_eq_left hq
  · intro a x y ha haR hy hmax
    rcases lt_or_gt_of_ne hy with h | h
    · simp only [ite_eq_right (not_lt.2 h.le)]
      exact b₂ a x (-y) ha haR (by linarith) (by rwa [abs_of_neg h] at hmax)
    · simp only [ite_eq_left h]
      exact b₁ a x y ha haR h (by rwa [abs_of_pos h] at hmax)
  · intro x hx
    have hne : 𝓝[≠] (0:ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by rw [← nhdsWithin_union, Iio_union_Ioi]
    rw [hne, tendsto_sup]
    constructor
    · have hneg' : Tendsto (fun y : ℝ => -y) (𝓝[<] 0) (𝓝[>] 0) := by
        simpa using tendsto_neg_nhdsLT (a := (0:ℝ))
      refine ((f₂ x hx).comp hneg').congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y < 0 := hy
      simp [not_lt.2 hy'.le]
    · refine (f₁ x hx).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [ite_eq_left (show 0 < y from hy)]
  · intro x hx
    have e : (fun y => ψ₁ (x, y) - ψ₂ (x, y)) =ᶠ[𝓝[>] 0] fun y : ℝ =>
        (if 0 < (x, y).2 then ψ₁ (x, y) else ψ₂ ((x, y).1, -(x, y).2))
          - (if 0 < (x, -y).2 then ψ₁ (x, -y) else ψ₂ ((x, -y).1, -(x, -y).2)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 0 < y := hy
      simp [hy', hy'.le]
    refine Tendsto.congr' e ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- a point `t` close to the tip, where the force is small
    obtain ⟨δ, hδ, hs⟩ := small_of_finite hT hT0 hfin hn hR (ε := ε / 32) (by positivity)
    set t := min (min δ 1) (min x (R / 2)) with ht
    have ht0 : 0 < t := lt_min (lt_min hδ.1 one_pos) (lt_min hx.1 (half_pos hR))
    have htδ : t ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have htx : t ≤ x := (min_le_right _ _).trans (min_le_left _ _)
    have htR : t ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have htT : t * T t ≤ ε / 32 := by
      have h1 := hs t ⟨ht0, htδ⟩
      have h2 : t * t ^ (-(2 / (n + 1))) ≤ 1 := by
        rw [mul_comm, ← rpow_add_one ht0.ne']
        refine rpow_le_one ht0.le ht1 ?_
        have : 2 / (n + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      calc t * T t ≤ t * (ε / 32 * t ^ (-(2 / (n + 1)))) := by gcongr
        _ = ε / 32 * (t * t ^ (-(2 / (n + 1)))) := by ring
        _ ≤ ε / 32 * 1 := by gcongr
        _ = ε / 32 := mul_one _
    have hup : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ s ∈ uIcc t x, (s, y) ∈ upper R := by
      have h0 : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      filter_upwards [Ioo_mem_nhdsGT (sqrt_pos.2 h0)] with y hy s hs
      rw [uIcc_of_le htx] at hs
      refine ⟨hy.1, ?_⟩
      have := (lt_sqrt hy.1.le).1 hy.2
      simp only
      nlinarith [hs.1, hs.2]
    have hdx : ∀ p ∈ upper R, HasDerivAt (fun s => ψ₁ (s, p.2) - ψ₂ (s, p.2))
        (S p - S (p.1, -p.2)) p.1 := by
      intro p hp
      have g1 := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1 (d₁ p hp)
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      have g2 := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1 (d₂ p hp)
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      have g3 := g1.sub g2
      simpa [Function.comp_def, Pi.sub_def] using g3
    have hcont : ∀ y, (∀ s ∈ uIcc t x, (s, y) ∈ upper R) →
        ContinuousOn (fun s => S (s, y) - S (s, -y)) (uIcc t x) := fun y hy s hs' => by
      have h1 := hy s hs'
      exact ((continuousAt_line (hS _ h1.1.ne' h1.2).continuousAt).sub
        (continuousAt_line (hS _ (low _ h1).1 (low _ h1).2).continuousAt)).continuousWithinAt
    have key : Tendsto (fun y => ∫ s in t..x, (S (s, y) - S (s, -y))) (𝓝[>] 0)
        (𝓝 (∫ _s in t..x, (0:ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * T t)
        ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hup] with y hy
        exact ((hcont y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [hup] with y hy
        refine ae_of_all _ fun s hs' => ?_
        have hs'' := uIoc_subset_uIcc hs'
        have h1 := hy s hs''
        rw [uIcc_of_le htx] at hs''
        have h3 : t ≤ √(s ^ 2 + y ^ 2) := le_sqrt_of_sq_le (by nlinarith [hs''.1, sq_nonneg y])
        have h4 : √(s ^ 2 + y ^ 2) ≤ R := (sqrt_le_sqrt h1.2.le).trans (sqrt_sq hR.le).le
        have h5 := hT ⟨ht0, h3.trans h4⟩ ⟨ht0.trans_le h3, h4⟩ h3
        have a1 := bS _ h1.1.ne' h1.2
        have a2 := bS _ (low _ h1).1 (low _ h1).2
        simp only [neg_sq] at a1 a2
        exact (abs_sub _ _).trans (by linarith)
      · refine ae_of_all _ fun s hs' => ahead s ?_
        have hs'' := uIoc_subset_uIcc hs'
        rw [uIcc_of_le htx] at hs''
        exact ⟨ht0.trans_le hs''.1, hs''.2.trans_lt hx.2⟩
    rw [intervalIntegral.integral_zero, Metric.tendsto_nhds] at key
    filter_upwards [key (ε / 2) (half_pos hε), hup, Ioo_mem_nhdsGT ht0] with y h1 h2 h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => ψ₁ (s, y) - ψ₂ (s, y))
      (fun s hs' => hdx (s, y) (h2 s hs')) (hcont y h2).intervalIntegrable] at h1
    rw [dist_zero_right, norm_eq_abs] at h1 ⊢
    have hmax : max |t| y = t := by rw [abs_of_pos ht0]; exact max_eq_left h3.2.le
    have c1 := b₁ t t y ht0 (by nlinarith) h3.1 hmax
    have c2 := b₂ t t y ht0 (by nlinarith) h3.1 hmax
    rw [abs_lt] at h1 ⊢
    rw [abs_le] at c1 c2
    constructor <;> linarith [h1.1, h1.2, c1.1, c1.2, c2.1, c2.2]

end GrowingCrack
