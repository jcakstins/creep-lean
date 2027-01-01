module

public import CrackTipEnergy.Ring

/-!
# The rotation drops out

The strains do not bound the rotation. The part of the flux that contains it is a divergence. The
vector field behind it vanishes on the faces of the crack (`potential_face`) and does not jump ahead
of the tip (`potential_ahead`), so the integral over the ring is zero (`integral_rotPart`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}
variable {t b C a : ℝ} {ψ : ℝ × ℝ → ℝ}

/-- The `y` component of the vector field of which `rotPart` is the divergence. -/
noncomputable def potential (κ κ₁ : ℝ → ℝ) (r : ℝ) (F : PlaneFields) (ψ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p) * F.uy p
    - (w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p) * F.ux p

/-- It vanishes on the faces of the crack, where the force function and the traction are zero ... -/
theorem potential_face (hκ : IsWeight κ κ₁ κ₂ H) (d : RingData E ν F R r t b C a ψ) {p : ℝ × ℝ}
    (hp2 : p.2 ≠ 0) :
    |potential κ κ₁ r F ψ p| ≤ 2 * b * (6 * H / r ^ 2 * |ψ p| + 2 * H / r * |F.σyy p|) := by
  have hr := d.hr
  have hb := d.hb
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  by_cases hp : p ∈ annulus r
  · obtain ⟨-, -, -, -, -, b6, b7⟩ := d.size p hp hp2
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := cutoff_bound hκ hr p
    have key : ∀ x z u : ℝ, |x| ≤ 6 * H / r ^ 2 → |z| ≤ 2 * H / r → |u| ≤ b →
        |(x * ψ p + z * F.σyy p) * u| ≤ (6 * H / r ^ 2 * |ψ p| + 2 * H / r * |F.σyy p|) * b := by
      intro x z u hx hz hu
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
    refine (abs_sub _ _).trans ?_
    linarith [key _ _ _ c3 c1 b7, key _ _ _ c4 c2 b6]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := cutoff_zero hκ hr (fun h => hp (mem_annulus.2 h))
    rw [potential, h1, h2, h3, h4]
    simp only [zero_mul, add_zero, sub_zero, abs_zero]
    positivity

/-- ... and does not jump ahead of the tip. -/
theorem potential_ahead (hκ : IsWeight κ κ₁ κ₂ H) (d : RingData E ν F R r t b C a ψ) {x y : ℝ}
    (hy : y ≠ 0) :
    |potential κ κ₁ r F ψ (x, y) - potential κ κ₁ r F ψ (x, -y)| ≤
      6 * H / r ^ 2 * (|ψ (x, y) - ψ (x, -y)| * b + 4 * (r * t) * |F.uy (x, y) - F.uy (x, -y)|)
        + 2 * H / r * (|F.σyy (x, y) - F.σyy (x, -y)| * b + t * |F.uy (x, y) - F.uy (x, -y)|)
        + 2 * ((4 * H / r ^ 3 * |y| * (4 * (r * t)) + 2 * H / r ^ 2 * |y| * t) * b) := by
  have hr := d.hr
  have hb := d.hb
  have ht := d.ht
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  have iff : (x, -y) ∈ annulus r ↔ (x, y) ∈ annulus r := by simp [mem_annulus]
  by_cases hp : (x, y) ∈ annulus r
  · obtain ⟨-, s1, -, -, f1, v1, u1⟩ := d.size _ hp hy
    obtain ⟨-, s2, -, -, f2, v2, u2⟩ := d.size _ (iff.2 hp) (by simpa using hy)
    obtain ⟨c1, -, c3, -, -, c6, c7⟩ := cutoff_bound hκ hr (x, y)
    have hs : sq r (x, -y) = sq r (x, y) := by simp [sq]
    have e1 : w₁ κ r (x, -y) = w₁ κ r (x, y) := by simp [w₁, hs]
    have e2 : w₂ κ r (x, -y) = -w₂ κ r (x, y) := by
      simp only [w₂, hs]
      ring
    have e3 : w₁₁ κ κ₁ r (x, -y) = w₁₁ κ κ₁ r (x, y) := by simp [w₁₁, hs]
    have e4 : w₁₂ κ₁ r (x, -y) = -w₁₂ κ₁ r (x, y) := by
      simp only [w₁₂, hs]
      ring
    simp only at c6 c7
    rw [potential, potential, e1, e2, e3, e4]
    set w := w₁ κ r (x, y)
    set z := w₂ κ r (x, y)
    set g := w₁₁ κ κ₁ r (x, y)
    set k := w₁₂ κ₁ r (x, y)
    set ψ₁ := ψ (x, y)
    set ψ₂ := ψ (x, -y)
    set S₁ := F.σyy (x, y)
    set S₂ := F.σyy (x, -y)
    set p₁ := F.uy (x, y)
    set p₂ := F.uy (x, -y)
    set q₁ := F.ux (x, y)
    set q₂ := F.ux (x, -y)
    have m1 : |g * ((ψ₁ - ψ₂) * p₁ + ψ₂ * (p₁ - p₂))| ≤
        6 * H / r ^ 2 * (|ψ₁ - ψ₂| * b + 4 * (r * t) * |p₁ - p₂|) := by
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
    have m2 : |w * ((S₁ - S₂) * p₁ + S₂ * (p₁ - p₂))| ≤
        2 * H / r * (|S₁ - S₂| * b + t * |p₁ - p₂|) := by
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
    have m3 : ∀ f s q : ℝ, |f| ≤ 4 * (r * t) → |s| ≤ t → |q| ≤ b →
        |(k * f + z * s) * q| ≤
          (4 * H / r ^ 3 * |y| * (4 * (r * t)) + 2 * H / r ^ 2 * |y| * t) * b := by
      intro f s q hf hs hq
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
    have m4 := m3 ψ₁ S₁ q₁ f1 s1 v1
    have m5 := m3 ψ₂ S₂ q₂ f2 s2 v2
    have e : (g * ψ₁ + w * S₁) * p₁ - (k * ψ₁ + z * S₁) * q₁
          - ((g * ψ₂ + w * S₂) * p₂ - (-k * ψ₂ + -z * S₂) * q₂)
        = g * ((ψ₁ - ψ₂) * p₁ + ψ₂ * (p₁ - p₂)) + w * ((S₁ - S₂) * p₁ + S₂ * (p₁ - p₂))
          - (k * ψ₁ + z * S₁) * q₁ - (k * ψ₂ + z * S₂) * q₂ := by ring
    rw [e, abs_le]
    rw [abs_le] at m1 m2 m4 m5
    constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m4.1, m4.2, m5.1, m5.2]
  · obtain ⟨h1, h2, h3, h4, -⟩ := cutoff_zero hκ hr (fun h => hp (mem_annulus.2 h))
    obtain ⟨g1, g2, g3, g4, -⟩ := cutoff_zero hκ hr (fun h => hp (iff.1 (mem_annulus.2 h)))
    rw [potential, potential, h1, h2, h3, h4, g1, g2, g3, g4]
    simp only [zero_mul, add_zero, sub_zero, abs_zero]
    positivity

/-- **The rotation drops out.** The integral of the part of the flux with the rotation is zero. -/
theorem integral_rotPart (hκ : IsWeight κ κ₁ κ₂ H) (hc : IsPlaneCrack E ν A v n R F)
    (d : RingData E ν F R r t b C a ψ)
    (hi : IntegrableOn (rotPart κ κ₁ r F ψ) (Icc (-r) r ×ˢ Icc (-r) r)) :
    ∫ p in Icc (-r) r ×ˢ Icc (-r) r, rotPart κ κ₁ r F ψ p = 0 := by
  have hr := d.hr
  have hb := d.hb
  have ht := d.ht
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  set K : ℝ × ℝ → ℝ := fun p => (w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p) * F.ux p
    - (w₁₂ κ₁ r p * ψ p - w₁ κ r p * F.σxy p) * F.uy p with hK
  have out : ∀ p : ℝ × ℝ, r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → K p = 0 ∧ potential κ κ₁ r F ψ p = 0 ∧
      rotPart κ κ₁ r F ψ p = 0 := by
    intro p hp
    have hp' : ¬(r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2) := fun h =>
      absurd h.2 (not_lt.2 hp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := cutoff_zero hκ hr hp'
    refine ⟨?_, ?_, (parts_zero (E := E) (ν := ν) hκ hr ψ (fun h => hp' (mem_annulus.1 h))).2⟩
    · simp [hK, h1, h2, h4, h5]
    · simp [potential, h1, h2, h3, h4]
  have hder : ∀ p : ℝ × ℝ, ∃ K' G' : ℝ × ℝ →L[ℝ] ℝ, p.2 ≠ 0 → HasFDerivAt K K' p ∧
      HasFDerivAt (potential κ κ₁ r F ψ) G' p ∧ K' (1, 0) + G' (0, 1) = rotPart κ κ₁ r F ψ p := by
    intro p
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 < R ^ 2
    · by_cases hp2 : p.2 = 0
      · exact ⟨0, 0, fun h => absurd hp2 h⟩
      obtain ⟨a', b', c', u', v', ha, hb', hc', hu, hv, e1, e2, e3, e4, e5, e6⟩ :=
        cutoff_deriv hκ hr p
      obtain ⟨s1, s2, s3, s4⟩ := hc.smooth p hp2 hp
      obtain ⟨K', G', g1, g2, g3⟩ :=
        hasFDerivAt_jacobian ha hb' hc' hu hv (d.deriv p hp2 hp) s1.hasFDerivAt
          s2.hasFDerivAt s3.hasFDerivAt s4.hasFDerivAt e1 e2 e3 e4 e5 e6 (by simp) (by simp)
            (hc.equilibrium p hp2 hp)
      exact ⟨K', G', fun _ => ⟨g1, g2, g3⟩⟩
    · refine ⟨0, 0, fun _ => ?_⟩
      have hrR : r ^ 2 < R ^ 2 := by nlinarith [d.hrR]
      have hp' : r ^ 2 < p.1 ^ 2 + p.2 ^ 2 := hrR.trans_le (not_lt.1 hp)
      have near : ∀ᶠ q : ℝ × ℝ in 𝓝 p, r ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by
        have : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
        filter_upwards [this.eventually (lt_mem_nhds hp')] with q hq using hq.le
      have zero := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p
      refine ⟨zero.congr_of_eventuallyEq (near.mono fun q hq => (out q hq).1),
        zero.congr_of_eventuallyEq (near.mono fun q hq => (out q hq).2.1), ?_⟩
      rw [(out p hp'.le).2.2]
      simp
  choose K' G' hKG using hder
  refine integral_div_eq_zero (K := K) (G := potential κ κ₁ r F ψ) (K' := K') (G' := G')
    (C := 2 * b * (6 * H / r ^ 2 * (4 * (r * t)) + 2 * H / r * t)) hr (fun p hp => (hKG p hp).1)
    (fun p hp => (hKG p hp).2.1) (fun p hp => (hKG p hp).2.2)
    (fun y => ⟨(out (r, y) (le_add_of_nonneg_right (sq_nonneg y))).1,
      (out (-r, y) (by simpa using sq_nonneg y)).1⟩)
    (fun x => ⟨(out (x, r) (le_add_of_nonneg_left (sq_nonneg x))).2.1,
      (out (x, -r) (by simpa using sq_nonneg x)).2.1⟩) hi ?_ ?_
  · intro p hp2
    by_cases hp : p ∈ annulus r
    · obtain ⟨-, b2, -, -, b5, -⟩ := d.size p hp hp2
      refine (potential_face hκ d hp2).trans ?_
      gcongr
    · obtain ⟨h1, h2, h3, h4, -⟩ := cutoff_zero hκ hr (fun h => hp (mem_annulus.2 h))
      rw [potential, h1, h2, h3, h4]
      simp only [zero_mul, add_zero, sub_zero, abs_zero]
      positivity
  · intro x hx
    rcases le_or_gt r |x| with hxr | hxr
    · refine tendsto_const_nhds.congr fun y => ?_
      have h2 : r ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ hr.le hxr 2
      rw [(out (x, y) (by simp only; nlinarith [sq_nonneg y])).2.1,
        (out (x, -y) (by simp only; nlinarith [sq_nonneg y])).2.1, sub_zero]
    · have hxR := hxr.trans d.hrR
      rw [abs_lt] at hxR
      rcases lt_or_gt_of_ne hx with h | h
      · have f1 := d.face x ⟨hxR.1, h⟩
        have f2 := hc.faces x ⟨hxR.1, h⟩
        have f3 : Tendsto (fun y => potential κ κ₁ r F ψ (x, y)) (𝓝[≠] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_abs_tendsto_zero]
          have lim : Tendsto (fun y => 2 * b * (6 * H / r ^ 2 * |ψ (x, y)|
              + 2 * H / r * |F.σyy (x, y)|)) (𝓝[≠] 0) (𝓝 0) := by
            simpa using ((f1.abs.const_mul (6 * H / r ^ 2)).add
              (f2.abs.const_mul (2 * H / r))).const_mul (2 * b)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
            (Eventually.of_forall fun y => abs_nonneg _) ?_
          filter_upwards [self_mem_nhdsWithin] with y hy using potential_face hκ d (p := (x, y)) hy
        have g1 := f3.mono_left (nhdsGT_le_nhdsNE 0)
        have neg : Tendsto (fun y : ℝ => -y) (𝓝[>] 0) (𝓝[<] 0) := by
          simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
        have g2 := (f3.mono_left (nhdsLT_le_nhdsNE 0)).comp neg
        simpa using g1.sub g2
      · obtain ⟨j1, j3⟩ := hc.ahead x ⟨h, hxR.2⟩
        have j0 := d.ahead x ⟨h, hxR.2⟩
        have hy0 : Tendsto (fun y : ℝ => |y|) (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rw [tendsto_zero_iff_abs_tendsto_zero]
        have lim : Tendsto (fun y =>
          6 * H / r ^ 2 * (|ψ (x, y) - ψ (x, -y)| * b + 4 * (r * t) * |F.uy (x, y) - F.uy (x, -y)|)
            + 2 * H / r * (|F.σyy (x, y) - F.σyy (x, -y)| * b + t * |F.uy (x, y) - F.uy (x, -y)|)
            + 2 * ((4 * H / r ^ 3 * |y| * (4 * (r * t)) + 2 * H / r ^ 2 * |y| * t) * b))
            (𝓝[>] 0) (𝓝 0) := by
          have l1 := ((j0.abs.mul_const b).add (j3.abs.const_mul (4 * (r * t)))).const_mul
            (6 * H / r ^ 2)
          have l2 := ((j1.abs.mul_const b).add (j3.abs.const_mul t)).const_mul (2 * H / r)
          have l3 := ((((hy0.const_mul (4 * H / r ^ 3)).mul_const (4 * (r * t))).add
            ((hy0.const_mul (2 * H / r ^ 2)).mul_const t)).mul_const b).const_mul 2
          simpa using (l1.add l2).add l3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
          (Eventually.of_forall fun y => abs_nonneg _) ?_
        filter_upwards [self_mem_nhdsWithin] with y hy using potential_ahead hκ d (ne_of_gt hy)

end GrowingCrack
