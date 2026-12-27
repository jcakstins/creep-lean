module

public import Part8.GrowingSolid

/-!
# Metal whose yield stress, hardening and creep change while it carries load

Hardening stores energy inside each point, as in Part VII. Its modulus may grow too: the back stress
then follows Prager's law in the rate form, `X' = H(t) p'`, and hardening that forms later starts
without stress, like the stiffness. The yield stress, the creep band and the ductility may change
with time in any way.

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set Filter Topology MeasureTheory Part7
open scoped InnerProductSpace

namespace Part8

variable {ι U V W : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **A structure whose points store energy inside, with a stiffness that grows.** Each point has,
beside its stress, an internal stress in `W` that does no work on any displacement. The internal
stiffness `h i t` never falls. -/
noncomputable def GrowingSolid.withInternal (A : GrowingSolid ι U V) (W : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (h : ι → ℝ → ℝ) (hpos : ∀ i t, 0 < h i t)
    (hmono : ∀ i, Monotone (h i)) : GrowingSolid ι U (WithLp 2 (V × W)) where
  φ := A.φ
  S i t :=
    { toFun := fun x => WithLp.toLp 2 (A.S i t x.fst, (h i t)⁻¹ • x.snd)
      map_add' := fun x y => withLp_prod_ext (by simp) (by simp)
      map_smul' := fun k x => withLp_prod_ext (by simp) (smul_comm (h i t)⁻¹ k x.snd) }
  Y i :=
    { toFun := fun v => WithLp.toLp 2 (A.Y i v, 0)
      map_add' := fun x y => withLp_prod_ext (by simp) (by simp)
      map_smul' := fun k x => withLp_prod_ext (by simp) (by simp) }
  s i t := min (A.s i t) (h i t)⁻¹
  φ_pos := A.φ_pos
  s_pos i t := lt_min (A.s_pos i t) (inv_pos.2 (hpos i t))
  symm i t x y := by
    simp [WithLp.prod_inner_apply, A.symm i t, real_inner_smul_left, real_inner_smul_right]
  coercive i t x := by
    have h1 := A.coercive i t x.fst
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (A.s i t) (h i t)⁻¹) (sq_nonneg ‖x.fst‖)
    have h3 := mul_le_mul_of_nonneg_right (min_le_right (A.s i t) (h i t)⁻¹) (sq_nonneg ‖x.snd‖)
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
    change _ ≤ ⟪A.S i t x.fst, x.fst⟫_ℝ + ⟪(h i t)⁻¹ • x.snd, x.snd⟫_ℝ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  stiffens i x t z htz := by
    change ⟪A.S i z x.fst, x.fst⟫_ℝ + ⟪(h i z)⁻¹ • x.snd, x.snd⟫_ℝ ≤
      ⟪A.S i t x.fst, x.fst⟫_ℝ + ⟪(h i t)⁻¹ • x.snd, x.snd⟫_ℝ
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact add_le_add (A.stiffens i x.fst htz) (mul_le_mul_of_nonneg_right
      (inv_anti₀ (hpos i t) (hmono i htz)) (sq_nonneg _))

variable {A : GrowingSolid ι U V} {h : ι → ℝ → ℝ} {hpos : ∀ i t, 0 < h i t}
  {hmono : ∀ i, Monotone (h i)}

theorem GrowingSolid.withInternal_energy (x : ι → V) (y : ι → W) (t : ℝ) :
    ((A.withInternal W h hpos hmono).now t).energy (fun i => WithLp.toLp 2 (x i, y i)) =
      (A.now t).energy x + ∑ i, A.φ i * (‖y i‖ ^ 2 / h i t) / 2 := by
  have h1 : ∀ i, ⟪((A.withInternal W h hpos hmono).now t).S i (WithLp.toLp 2 (x i, y i)),
      WithLp.toLp 2 (x i, y i)⟫_ℝ = ⟪(A.now t).S i (x i), x i⟫_ℝ + ‖y i‖ ^ 2 / h i t := fun i => by
    rw [WithLp.prod_inner_apply, div_eq_inv_mul, ← real_inner_self_eq_norm_sq,
      ← real_inner_smul_left]
    rfl
  simp only [Solid.energy, h1, mul_add, Finset.sum_add_distrib, add_div, Finset.sum_div]
  rfl

/-- A run of the structure whose points carry the back stress `X`, which grows by `h i t` times the
rate `b` of an internal strain, is a run of the larger structure. -/
theorem GrowingSolid.IsRun.withInternal {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T : ℝ} {u : ℝ → U}
    {σ r : ι → ℝ → V} {X b : ι → ℝ → W} (hrun : A.IsRun Q m T u σ r)
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X i) (h i t • b i t) (Ioi t) t) :
    (A.withInternal W h hpos hmono).IsRun Q (fun i t => WithLp.toLp 2 (m i t, 0)) T u
      (fun i t => WithLp.toLp 2 (σ i t, -X i t)) (fun i t => WithLp.toLp 2 (r i t, b i t)) := by
  have h1 : ∀ t i, (A.withInternal W h hpos hmono).rest (fun i t => WithLp.toLp 2 (m i t, 0)) u
      (fun i t => WithLp.toLp 2 (σ i t, -X i t)) t i =
        fun z => WithLp.toLp 2 (A.rest m u σ t i z, (h i t)⁻¹ • X i z) := fun t i => by
    funext z
    refine withLp_prod_ext rfl ?_
    change (0 : W) - 0 - (h i t)⁻¹ • -X i z = (h i t)⁻¹ • X i z
    simp
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm
  refine ⟨fun t ht v => ?_, fun i t ht => ?_, fun i t ht => ?_⟩
  · simpa [GrowingSolid.withInternal, now, WithLp.prod_inner_apply] using hrun.equil t ht v
  · rw [h1]
    exact L.continuous.continuousAt.comp_continuousWithinAt
      ((hrun.cont i t ht).prodMk ((hX i t ht).const_smul _))
  · rw [h1]
    have h2 := (hb i t ht).const_smul (h i t)⁻¹
    rw [smul_smul, inv_mul_cancel₀ (hpos i t).ne', one_smul] at h2
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      ((hrun.rate i t ht).prodMk h2)

/-- **W4 (one run bounds the harm while the metal changes).** The stiffness of the body and of its
hardening grow with time on any course that truth and trial share. The inelastic rate of the metal
is a creep rate `r` in a band `M` that may change with time, and a plastic rate `a`. `X` is the back
stress, and `b` the internal strain rate that drives it. The state of each does at least as much
work on its own plastic flow as the state of the other would, up to `z` for the trial. Then the harm
is at most the total gap, plus `z`, plus the energy between the two starts, over `k`, as in `P1`.
The growth costs nothing. -/
theorem GrowingSolid.oneRun_damage_of_internal {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ}
    {u u' : ℝ → U}
    {σ r a σ' r' a' : ι → ℝ → V} {X b X' b' : ι → ℝ → W} {M : ι → ℝ → Set (V × V)}
    {g : ι → ℝ → V → V → ℝ} {Φ z : ι → ℝ → ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (hpos : ∀ i t, 0 < h i t) (hmono : ∀ i, Monotone (h i))
    (hrun : A.IsRun Q m T u σ fun i t => r i t + a i t)
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X i) (h i t • b i t) (Ioi t) t)
    (hrun' : A.IsRun Q m T u' σ' fun i t => r' i t + a' i t)
    (hX' : ∀ i, ContinuousOn (X' i) (Icc 0 T))
    (hb' : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X' i) (h i t • b' i t) (Ioi t) t)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ' i t - σ i t, a i t⟫_ℝ - ⟪X' i t - X i t, b i t⟫_ℝ ≤ 0)
    (ha' : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ i t - σ' i t, a' i t⟫_ℝ - ⟪X i t - X' i t, b' i t⟫_ℝ ≤ z i t)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun x y => k * g i t x y) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, A.φ i * (Φ i t + z i t)) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, A.φ i * g i t (σ i t) (r i t)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, A.φ i * g i t (σ i t) (r i t) ≤
      ((∫ t in 0..T, ∑ i, A.φ i * (Φ i t + z i t)) + (((A.now 0).energy fun i => σ' i 0 - σ i 0) +
        ∑ i, A.φ i * (‖X' i 0 - X i 0‖ ^ 2 / h i 0) / 2)) / k := by
  have h1 := hrun.withInternal (hpos := hpos) (hmono := hmono) hX hb
  have h2 := hrun'.withInternal (hpos := hpos) (hmono := hmono) hX' hb'
  have h3 := oneRun_damage
    (M := fun i t => {(WithLp.toLp 2 (σ i t, -X i t), WithLp.toLp 2 (r i t + a i t, b i t))})
    (g := fun i t _ _ => g i t (σ i t) (r i t)) (Φ := fun i t => Φ i t + z i t) hT hk h1
    (fun _ _ _ => rfl) h2 (fun i t ht p hp => ?_) hint hg
  · have h4 : (fun i => WithLp.toLp 2 (σ' i 0, -X' i 0) - WithLp.toLp 2 (σ i 0, -X i 0)) =
        fun i => WithLp.toLp 2 (σ' i 0 - σ i 0, -(X' i 0 - X i 0)) := by
      funext i
      exact withLp_prod_ext rfl (by simp [sub_eq_add_neg, add_comm])
    rw [h4, withInternal_energy] at h3
    simp only [norm_neg] at h3
    exact h3
  · rw [mem_singleton_iff.1 hp]
    exact gap_of_internal (hΦ i t ht _ (hM i t ht)) (ha i t ht) (ha' i t ht)


/-- The bound `W6` of a displacement for a body whose points store energy inside. The trial starts
with the same strain at rest and the same back stress as the truth. -/
theorem GrowingSolid.oneRun_bounds_of_internal {P : U →ₗ[ℝ] ℝ} {Q : ℝ → U →ₗ[ℝ] ℝ}
    {m : ι → ℝ → V} {T k : ℝ} {u u' : ℝ → U} {σ r a σ' r' a' : ι → ℝ → V} {X b X' b' : ι → ℝ → W}
    {M : ι → ℝ → Set (V × V)} {Φ z : ι → ℝ → ℝ} {σ₀ σ₁ : ι → V} {u₀ u₁ : U} (hT : 0 ≤ T)
    (hk : 0 < k) (hpos : ∀ i t, 0 < h i t) (hmono : ∀ i, Monotone (h i))
    (h₀ : (A.now 0).Balances σ₀ P) (hc₀ : ∀ i, A.S i 0 (σ₀ i) = A.Y i u₀)
    (h₁ : (A.now T).Balances σ₁ P) (hc₁ : ∀ i, A.S i T (σ₁ i) = A.Y i u₁)
    (hrun : A.IsRun Q m T u σ fun i t => r i t + a i t)
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X i) (h i t • b i t) (Ioi t) t)
    (hrun' : A.IsRun (fun t => Q t + k • P) m T u' σ' fun i t => r' i t + a' i t)
    (hX' : ∀ i, ContinuousOn (X' i) (Icc 0 T))
    (hb' : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X' i) (h i t • b' i t) (Ioi t) t)
    (hstart : ∀ i, A.rest m u' σ' 0 i 0 = A.rest m u σ 0 i 0) (hstartX : ∀ i, X' i 0 = X i 0)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ' i t - σ i t, a i t⟫_ℝ - ⟪X' i t - X i t, b i t⟫_ℝ ≤ 0)
    (ha' : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ i t - σ' i t, a' i t⟫_ℝ - ⟪X i t - X' i t, b' i t⟫_ℝ ≤ z i t)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T, GapLE (M i t) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, A.φ i * (Φ i t + z i t)) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * ((P u₀ + P u₁) / 2) +
      (∫ t in 0..T, ∑ i, A.φ i * (Φ i t + z i t)) / k := by
  have hbal : ∀ {t : ℝ} {x : ι → V}, (A.now t).Balances x P →
      ((A.withInternal W h hpos hmono).now t).Balances (fun i => WithLp.toLp 2 (x i, 0)) P :=
    fun hx v => by simpa [GrowingSolid.withInternal, now, WithLp.prod_inner_apply] using hx v
  refine oneRun_bounds (A := A.withInternal W h hpos hmono)
    (σ₀ := fun i => WithLp.toLp 2 (σ₀ i, 0)) (σ₁ := fun i => WithLp.toLp 2 (σ₁ i, 0))
    (M := fun i t => {(WithLp.toLp 2 (σ i t, -X i t), WithLp.toLp 2 (r i t + a i t, b i t))})
    (Φ := fun i t => Φ i t + z i t) hT hk (hbal h₀)
    (fun i => withLp_prod_ext (hc₀ i) (smul_zero _)) (hbal h₁)
    (fun i => withLp_prod_ext (hc₁ i) (smul_zero _)) (hrun.withInternal hX hb) (fun _ _ _ => rfl)
    (hrun'.withInternal hX' hb') (fun i => withLp_prod_ext (hstart i) ?_) (fun i t ht p hp => ?_)
    hint
  · change (0 : W) - 0 - (h i 0)⁻¹ • -X' i 0 = 0 - 0 - (h i 0)⁻¹ • -X i 0
    rw [hstartX]
  · rw [mem_singleton_iff.1 hp]
    simpa using gap_of_internal (h := 0) (by simpa using hΦ i t ht _ (hM i t ht)) (ha i t ht)
      (ha' i t ht)

/-- **W7 (stiffness that forms under stress stores nothing).** No load acts, so the stresses balance
themselves. The stiffness and the hardening grow on any course. Whatever the creep law, the work of
the stresses on the creep is at most the energy at the start, as in `Q2`. A body cannot gain energy
by growing stiffer. -/
theorem GrowingSolid.creepWork_le_of_lockedIn {m : ι → V} {T : ℝ} {u : ℝ → U} {σ r a : ι → ℝ → V}
    {X b : ι → ℝ → W} (hT : 0 ≤ T) (hpos : ∀ i t, 0 < h i t) (hmono : ∀ i, Monotone (h i))
    (hrun : A.IsRun (fun _ => 0) (fun i _ => m i) T u σ fun i t => r i t + a i t)
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X i) (h i t • b i t) (Ioi t) t)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪X i t, b i t⟫_ℝ ≤ ⟪σ i t, a i t⟫_ℝ)
    (hg : IntegrableOn (fun t => ∑ i, A.φ i * ⟪σ i t, r i t⟫_ℝ) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, A.φ i * ⟪σ i t, r i t⟫_ℝ ≤
      ((A.now 0).energy fun i => σ i 0) + ∑ i, A.φ i * (‖X i 0‖ ^ 2 / h i 0) / 2 := by
  -- the trial is the body without stress, in the shape that it has at the start
  have hrun' : A.IsRun (fun _ => 0) (fun i _ => m i) T (fun _ => u 0) (fun _ _ => 0)
      fun _ _ => (0 : V) + 0 :=
    ⟨fun t _ v => by simp, fun _ _ _ => continuousWithinAt_const, fun i t _ => by
      rw [add_zero]
      exact hasDerivWithinAt_const t (Ioi t) (A.Y i (u 0) - m i - A.S i t 0)⟩
  have h1 := oneRun_damage_of_internal (M := fun _ _ => univ) (g := fun _ _ x y => ⟪x, y⟫_ℝ)
    (Φ := fun _ _ => 0) (z := fun _ _ => 0) (X' := fun _ _ => 0) (b' := fun _ _ => 0) hT one_pos
    hpos hmono hrun hX hb hrun' (fun _ => continuousOn_const)
    (fun _ t _ => by simpa using hasDerivWithinAt_const t (Ioi t) (0 : W))
    (fun _ _ _ => mem_univ _)
    (fun i t ht => by simpa [inner_neg_left] using ha i t ht) (fun _ _ _ => by simp)
    (fun _ _ _ p _ => by simp) (by simp) hg
  have h2 : (A.now 0).energy (fun i => -σ i 0) = (A.now 0).energy fun i => σ i 0 := by
    simp only [Solid.energy, map_neg, inner_neg_neg]
  simpa [h2] using h1

/-- **W8 (a trial computed with another course of the stiffness).** A finite element run assumes how
the stiffness grows. For a body of the same shape whose stiffness takes another course it is a run
as well, with the creep rate `r' + (S' - S) w`: the difference in compliance at that instant, times
the rate `w` of its stress, counts as creep that the trial has too much. So the bounds hold for
every course between limits, when the gap is taken over those limits too. -/
theorem GrowingSolid.IsRun.of_stiffness [FiniteDimensional ℝ V] {A A' : GrowingSolid ι U V}
    (hφ : A'.φ = A.φ) (hY : A'.Y = A.Y) {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T : ℝ} {u' : ℝ → U}
    {σ' r' w : ι → ℝ → V} (hrun : A'.IsRun Q m T u' σ' r')
    (hc : ∀ i, ContinuousOn (σ' i) (Icc 0 T))
    (hw : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (σ' i) (w i t) (Ioi t) t) :
    A.IsRun Q m T u' σ' fun i t => r' i t + (A'.S i t - A.S i t) (w i t) := by
  have h1 : ∀ t i, A.rest m u' σ' t i =
      fun z => A'.rest m u' σ' t i z + (A'.S i t - A.S i t) (σ' i z) := fun t i => by
    funext z
    simp only [rest, hY, LinearMap.sub_apply]
    abel
  let L := fun i t => LinearMap.toContinuousLinearMap (A'.S i t - A.S i t)
  refine ⟨fun t ht v => ?_, fun i t ht => ?_, fun i t ht => ?_⟩
  · have h2 := hrun.equil t ht v
    simp only [now, hφ, hY] at h2 ⊢
    exact h2
  · rw [h1]
    exact (hrun.cont i t ht).add
      ((L i t).continuous.continuousAt.comp_continuousWithinAt (hc i t ht))
  · rw [h1]
    exact (hrun.rate i t ht).add ((L i t).hasFDerivAt.comp_hasDerivWithinAt t (hw i t ht))

/-- A stress that stays the same, with a creep rate that is the strain rate of the displacements
`w`, is a run under a steady load whatever the course of the stiffness. -/
theorem GrowingSolid.isRun_steady {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {T : ℝ} {σ' : ι → V} {w : U}
    (hσ' : ∀ v, ∑ i, A.φ i * ⟪σ' i, A.Y i v⟫_ℝ = Q v) :
    A.IsRun (fun _ => Q) (fun i _ => m i) T (fun t => t • w) (fun i _ => σ' i)
      fun i _ => A.Y i w := by
  have h1 : ∀ i t, HasDerivAt (fun z : ℝ => A.Y i (z • w) - m i - A.S i t (σ' i)) (A.Y i w) t :=
    fun i t => by
      simp only [map_smul]
      simpa using (((hasDerivAt_id t).smul_const (A.Y i w)).sub_const (m i)).sub_const
        (A.S i t (σ' i))
  exact ⟨fun _ _ => hσ', fun i t _ => (h1 i t).continuousAt.continuousWithinAt,
    fun i t _ => (h1 i t).hasDerivWithinAt⟩

/-- **W9 (one steady state bounds every course of the change).** The load is steady. `σ'` is any
stress that balances it, and `w` any rate of the displacements. Neither knows how the metal changes.
Each point has its band `M`, its harm `g` and its gap `Φ` for all the states that it may reach, and
its plastic flow is one that `σ'` would not drive further. Then for every course of the stiffness,
the hardening, the yield stress, the creep rate and the ductility the harm in the time `T` is at
most `T` times the gap, plus the energy of the stress `σ' - σ 0` at the start and that of the
hardening, over `k`. -/
theorem GrowingSolid.harm_le_of_steady {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {T k : ℝ} {u : ℝ → U}
    {σ r a : ι → ℝ → V} {X b : ι → ℝ → W} {σ' : ι → V} {w : U} {M : ι → Set (V × V)}
    {g : ι → ℝ → V → V → ℝ} {Φ : ι → ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (hpos : ∀ i t, 0 < h i t) (hmono : ∀ i, Monotone (h i))
    (hrun : A.IsRun (fun _ => Q) (fun i _ => m i) T u σ fun i t => r i t + a i t)
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X i) (h i t • b i t) (Ioi t) t)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ' i - σ i t, a i t⟫_ℝ + ⟪X i t, b i t⟫_ℝ ≤ 0)
    (hσ' : ∀ v, ∑ i, A.φ i * ⟪σ' i, A.Y i v⟫_ℝ = Q v)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i) (fun x y => k * g i t x y) (σ' i) (A.Y i w) (Φ i))
    (hg : IntegrableOn (fun t => ∑ i, A.φ i * g i t (σ i t) (r i t)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, A.φ i * g i t (σ i t) (r i t) ≤
      (T * (∑ i, A.φ i * Φ i) + (((A.now 0).energy fun i => σ' i - σ i 0) +
        ∑ i, A.φ i * (‖X i 0‖ ^ 2 / h i 0) / 2)) / k := by
  have hrun' : A.IsRun (fun _ => Q) (fun i _ => m i) T (fun t => t • w) (fun i _ => σ' i)
      fun i _ => A.Y i w + 0 := by
    simpa using isRun_steady (m := m) (T := T) (w := w) hσ'
  have h1 := oneRun_damage_of_internal (M := fun i _ => M i) (g := g) (Φ := fun i _ => Φ i)
    (z := fun _ _ => 0) (X' := fun _ _ => 0) (b' := fun _ _ => 0) hT hk hpos hmono hrun hX hb hrun'
    (fun _ => continuousOn_const)
    (fun _ t _ => by simpa using hasDerivWithinAt_const t (Ioi t) (0 : W)) hM
    (fun i t ht => by simpa [inner_neg_left] using ha i t ht) (fun _ _ _ => by simp) hΦ (by simp) hg
  simpa using h1

/-! ## Metal that yields by von Mises -/

open Classical in
/-- The stiffness of the spring that stands for the hardening: its modulus `H`. A metal that does
not harden gets a spring too, of the stiffness 1, which nothing ever strains. -/
noncomputable def spring (H : ℝ → ℝ) (t : ℝ) : ℝ := if ∀ z, 0 < H z then H t else 1

open Classical in
/-- The rate at which the plastic rate `a` strains that spring. -/
noncomputable def springRate (H : ℝ → ℝ) (a : ℝ → W) (t : ℝ) : W :=
  if ∀ z, 0 < H z then a t else 0

theorem spring_pos (H : ℝ → ℝ) (t : ℝ) : 0 < spring H t := by
  unfold spring
  split_ifs with h1
  exacts [h1 t, one_pos]

theorem spring_mono {H : ℝ → ℝ} (hH : Monotone H) : Monotone (spring H) := fun t z htz => by
  unfold spring
  split_ifs
  exacts [hH htz, le_rfl]

variable {H R : ℝ → ℝ} {T : ℝ}

theorem spring_rate {X a : ℝ → W} {t : ℝ} (hX : (∀ z, 0 < H z) ∨ X = 0)
    (hrate : HasDerivWithinAt X (H t • a t) (Ioi t) t) :
    HasDerivWithinAt X (spring H t • springRate H a t) (Ioi t) t := by
  by_cases h1 : ∀ z, 0 < H z
  · simpa [spring, springRate, h1] using hrate
  · obtain rfl := hX.resolve_left h1
    exact (hasDerivWithinAt_const t (Ioi t) (0 : W)).congr_deriv (by simp [springRate, h1])

theorem inner_springRate {X : W} {a : ℝ → W} (hX : (∀ z, 0 < H z) ∨ X = 0) (t : ℝ) :
    ⟪X, springRate H a t⟫_ℝ = ⟪X, a t⟫_ℝ := by
  by_cases h1 : ∀ z, 0 < H z
  · simp [springRate, h1]
  · simp [hX.resolve_left h1]

omit [InnerProductSpace ℝ W] in
theorem spring_energy {X : W} (hX : (∀ z, 0 < H z) ∨ X = 0) (t : ℝ) :
    ‖X‖ ^ 2 / spring H t = ‖X‖ ^ 2 / H t := by
  by_cases h1 : ∀ z, 0 < H z
  · simp [spring, h1]
  · simp [hX.resolve_left h1]

/-- **Von Mises yield with kinematic hardening that may grow.** The back stress `X` follows the
plastic rate `a` with the modulus `H t` of the instant. The deviator of the stress less the back
stress never passes the size `R t`, which may change with time. The plastic rate is along that
deviator, and is not zero only at the size `R t`, which is `√(2/3)` times the yield stress. The
modulus `H` is positive, or the metal does not harden and has no back stress. With a constant `H`
this is the metal of `P4`. -/
structure IsGrowingFlow (H R : ℝ → ℝ) (T : ℝ) (σ X a : ℝ → Tensor 3) : Prop where
  hardens : (∀ t, 0 < H t) ∨ X = 0
  cont : ContinuousOn X (Icc 0 T)
  rate : ∀ t ∈ Ioo 0 T, HasDerivWithinAt X (H t • a t) (Ioi t) t
  volume : ∀ t ∈ Ioo 0 T, Tensor.trace (a t) = 0
  below : ∀ t ∈ Ioo 0 T, ‖Tensor.dev (σ t - X t)‖ ≤ R t
  along : ∀ t ∈ Ioo 0 T, ‖a t‖ • Tensor.dev (σ t - X t) = ‖Tensor.dev (σ t - X t)‖ • a t
  yields : ∀ t ∈ Ioo 0 T, a t = 0 ∨ R t ≤ ‖Tensor.dev (σ t - X t)‖

omit [InnerProductSpace ℝ W] in
/-- What the back stress `X` of a metal with the modulus `H` always meets, at one time. -/
theorem hardens_at {X : ℝ → W} (hX : (∀ z, 0 < H z) ∨ X = 0) (t : ℝ) :
    (∀ z, 0 < H z) ∨ X t = 0 := hX.imp_right fun h1 => by simp [h1]

/-- No state below yield would drive the flow of the metal further than its own state does. -/
theorem IsGrowingFlow.helps {σ X a : ℝ → Tensor 3} (hp : IsGrowingFlow H R T σ X a) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {x Y : Tensor 3} (hY : (∀ z, 0 < H z) ∨ Y = 0)
    (hx : ‖Tensor.dev (x - Y)‖ ≤ R t) :
    ⟪x - σ t, a t⟫_ℝ - ⟪Y - X t, springRate H a t⟫_ℝ ≤ 0 := by
  have h1 := Tensor.inner_plastic_nonpos (hp.volume t ht) (hp.along t ht) (hp.yields t ht) hx
  rw [inner_sub_left Y, inner_springRate hY, inner_springRate (hardens_at hp.hardens t)]
  simp only [inner_sub_left] at h1 ⊢
  linarith

/-- What the flow `a'` of a trial with the state `x` and the back stress `Y` costs at most. -/
theorem IsGrowingFlow.cost {σ X a a' : ℝ → Tensor 3} (hp : IsGrowingFlow H R T σ X a) {t Rmax : ℝ}
    (ht : t ∈ Ioo 0 T) {x Y : Tensor 3} (hY : (∀ z, 0 < H z) ∨ Y = 0) (hR : R t ≤ Rmax)
    (hvolume : Tensor.trace (a' t) = 0) :
    ⟪σ t - x, a' t⟫_ℝ - ⟪X t - Y, springRate H a' t⟫_ℝ ≤ Rmax * ‖a' t‖ - ⟪x - Y, a' t⟫_ℝ := by
  have h1 := Tensor.inner_plastic_le (x' := x - Y) hvolume ((hp.below t ht).trans hR)
  rw [inner_sub_left (X t), inner_springRate hY, inner_springRate (hardens_at hp.hardens t)]
  simp only [inner_sub_left] at h1 ⊢
  linarith

/-- Two metals without hardening and with one yield stress: more stress never means less flow. So
`W3` holds for a metal that creeps and yields. -/
theorem IsGrowingFlow.inner_nonneg {σ a σ' a' : ℝ → Tensor 3} (hp : IsGrowingFlow H R T σ 0 a)
    (hp' : IsGrowingFlow H R T σ' 0 a') {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 ≤ ⟪σ' t - σ t, a' t - a t⟫_ℝ := by
  have h1 := hp.helps ht (Or.inr rfl) (hp'.below t ht)
  have h2 := hp'.helps ht (Or.inr rfl) (hp.below t ht)
  simp only [Pi.zero_apply, sub_zero, inner_zero_left] at h1 h2
  rw [inner_sub_right]
  simp only [inner_sub_left] at h1 h2 ⊢
  linarith

variable {A : GrowingSolid ι U (Tensor 3)} {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → Tensor 3} {T k s : ℝ}
  {u u' : ℝ → U} {σ q X a σ' q' X' a' : ι → ℝ → Tensor 3}
  {M : ι → ℝ → Set (Tensor 3 × Tensor 3)} {H R Rmin Rmax δ δmin : ι → ℝ → ℝ} {w : ι → ℝ}
  {Φ : ι → ℝ → ℝ}

/-- The harm by ductility exhaustion grows if the least ductility takes the place of the true
one. -/
theorem harmGapLE_of_ductility {M : Set (Tensor 3 × Tensor 3)} {x r : Tensor 3} {k w s δ δmin Φ : ℝ}
    (hk : 0 ≤ k) (hw : 0 ≤ w) (hs : 0 ≤ s) (hδ : 0 < δmin) (hmin : δmin ≤ δ)
    (hΦ : HarmGapLE M (fun _ y => k * (w * (s * ‖y‖ / δmin))) x r Φ) :
    HarmGapLE M (fun _ y => k * (w * (s * ‖y‖ / δ))) x r Φ := fun y hy => by
  have h1 : s * ‖y.2‖ / δ ≤ s * ‖y.2‖ / δmin :=
    div_le_div_of_nonneg_left (mul_nonneg hs (norm_nonneg _)) hδ hmin
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hw) hk) _).trans
    (hΦ y hy)

/-- **W5 (one run bounds the creep damage of a metal that changes under load).** The modulus of
elasticity and of hardening grow on any course, the yield stress stays between `Rmin` and `Rmax`,
the creep rate stays in the band `M` and the ductility does not fall below `δmin`. All of these may
change with place and time. Some points may not harden at all. The trial flows plastically at any
rate that keeps its volume, and its stress less its back stress stays within `Rmin`. The loads and
the thermal strains may cycle. The creep damage by ductility exhaustion, weighted by `w`, is at most
the gap of the creep, plus the cost of the plastic flow, plus the energy between the two starts,
over `k`. -/
theorem ductilityExhaustion_le (hT : 0 ≤ T) (hk : 0 < k) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i)
    (hδ : ∀ i t, 0 < δmin i t) (hmin : ∀ i, ∀ t ∈ Ioo 0 T, δmin i t ≤ δ i t)
    (hmono : ∀ i, Monotone (H i))
    (hR : ∀ i, ∀ t ∈ Ioo 0 T, R i t ∈ Icc (Rmin i t) (Rmax i t))
    (hrun : A.IsRun Q m T u σ fun i t => q i t + a i t)
    (hp : ∀ i, IsGrowingFlow (H i) (R i) T (σ i) (X i) (a i))
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i t)
    (hrun' : A.IsRun Q m T u' σ' fun i t => q' i t + a' i t)
    (hhard' : ∀ i, (∀ t, 0 < H i t) ∨ X' i = 0)
    (hcont' : ∀ i, ContinuousOn (X' i) (Icc 0 T))
    (hrate' : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X' i) (H i t • a' i t) (Ioi t) t)
    (hvolume' : ∀ i, ∀ t ∈ Ioo 0 T, Tensor.trace (a' i t) = 0)
    (hbelow' : ∀ i, ∀ t ∈ Ioo 0 T, ‖Tensor.dev (σ' i t - X' i t)‖ ≤ Rmin i t)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun _ y => k * (w i * (s * ‖y‖ / δmin i t))) (σ' i t) (q' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, A.φ i * (Φ i t +
      (Rmax i t * ‖a' i t‖ - ⟪σ' i t - X' i t, a' i t⟫_ℝ))) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, A.φ i * (w i * (s * ‖q i t‖ / δ i t))) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, A.φ i * (w i * (s * ‖q i t‖ / δ i t)) ≤
      ((∫ t in 0..T, ∑ i, A.φ i * (Φ i t +
        (Rmax i t * ‖a' i t‖ - ⟪σ' i t - X' i t, a' i t⟫_ℝ))) +
        (((A.now 0).energy fun i => σ' i 0 - σ i 0) +
          ∑ i, A.φ i * (‖X' i 0 - X i 0‖ ^ 2 / H i 0) / 2)) / k := by
  have h1 := A.oneRun_damage_of_internal (g := fun i t _ y => w i * (s * ‖y‖ / δ i t)) hT hk
    (fun i => spring_pos (H i)) (fun i => spring_mono (hmono i)) hrun (fun i => (hp i).cont)
    (fun i t ht => spring_rate (hp i).hardens ((hp i).rate t ht)) hrun' hcont'
    (fun i t ht => spring_rate (hhard' i) (hrate' i t ht)) hM
    (fun i t ht => (hp i).helps ht (hardens_at (hhard' i) t) ((hbelow' i t ht).trans (hR i t ht).1))
    (fun i t ht => (hp i).cost ht (hardens_at (hhard' i) t) (hR i t ht).2 (hvolume' i t ht))
    (fun i t ht => harmGapLE_of_ductility hk.le (hw i) hs (hδ i t) (hmin i t ht) (hΦ i t ht))
    hint hg
  have h2 : ∀ i, ‖X' i 0 - X i 0‖ ^ 2 / spring (H i) 0 = ‖X' i 0 - X i 0‖ ^ 2 / H i 0 := fun i =>
    spring_energy ((hardens_at (hp i).hardens 0).elim Or.inl fun h3 =>
      (hardens_at (hhard' i) 0).imp_right fun h4 => by rw [h3, h4, sub_zero]) 0
  simpa only [h2] using h1

/-- **W18 (one run bounds the creep damage of a metal that does not harden).** The metal of `W5`
yields but does not harden, so its stress never passes the yield stress. The gap is needed only for
the stresses below the largest yield stress. -/
theorem ductilityExhaustion_le_of_perfect (hT : 0 ≤ T) (hk : 0 < k) (hs : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i) (hδ : ∀ i t, 0 < δmin i t) (hmin : ∀ i, ∀ t ∈ Ioo 0 T, δmin i t ≤ δ i t)
    (hR : ∀ i, ∀ t ∈ Ioo 0 T, R i t ∈ Icc (Rmin i t) (Rmax i t))
    (hrun : A.IsRun Q m T u σ fun i t => q i t + a i t)
    (hp : ∀ i, IsGrowingFlow 0 (R i) T (σ i) 0 (a i))
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i t)
    (hrun' : A.IsRun Q m T u' σ' fun i t => q' i t + a' i t)
    (hvolume' : ∀ i, ∀ t ∈ Ioo 0 T, Tensor.trace (a' i t) = 0)
    (hbelow' : ∀ i, ∀ t ∈ Ioo 0 T, ‖Tensor.dev (σ' i t)‖ ≤ Rmin i t)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T, HarmGapLE (M i t ∩ {p | ‖Tensor.dev p.1‖ ≤ Rmax i t})
      (fun _ y => k * (w i * (s * ‖y‖ / δmin i t))) (σ' i t) (q' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, A.φ i * (Φ i t +
      (Rmax i t * ‖a' i t‖ - ⟪σ' i t, a' i t⟫_ℝ))) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, A.φ i * (w i * (s * ‖q i t‖ / δ i t))) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, A.φ i * (w i * (s * ‖q i t‖ / δ i t)) ≤
      ((∫ t in 0..T, ∑ i, A.φ i * (Φ i t + (Rmax i t * ‖a' i t‖ - ⟪σ' i t, a' i t⟫_ℝ))) +
        (A.now 0).energy fun i => σ' i 0 - σ i 0) / k := by
  have h1 := ductilityExhaustion_le (H := fun _ => 0) (X := fun _ => 0) (X' := fun _ => 0) hT hk hs
    hw hδ hmin (fun _ => monotone_const) hR hrun hp
    (M := fun i t => M i t ∩ {p | ‖Tensor.dev p.1‖ ≤ Rmax i t})
    (fun i t ht => ⟨hM i t ht, by simpa using ((hp i).below t ht).trans (hR i t ht).2⟩) hrun'
    (fun _ => Or.inr rfl) (fun _ => continuousOn_const)
    (fun _ t _ => (hasDerivWithinAt_const t (Ioi t) (0 : Tensor 3)).congr_deriv (by simp))
    hvolume'
    (fun i t ht => by simpa using hbelow' i t ht) hΦ (by simpa using hint) hg
  simpa using h1

/-- **W19 (one run bounds a displacement of a metal that changes under load).** The metal is that of
`W5`: its modulus, its hardening, its yield stress and its creep rate change with time. The trial
carries the extra load `k • P` and starts with the same strain at rest and the same back stress.
`u₀` and `u₁` are the elastic answers to `P` at the start and at the end, as in `W6`. -/
theorem displacement_le {P : U →ₗ[ℝ] ℝ} {σ₀ σ₁ : ι → Tensor 3} {u₀ u₁ : U} (hT : 0 ≤ T)
    (hk : 0 < k) (hmono : ∀ i, Monotone (H i))
    (hR : ∀ i, ∀ t ∈ Ioo 0 T, R i t ∈ Icc (Rmin i t) (Rmax i t))
    (h₀ : (A.now 0).Balances σ₀ P) (hc₀ : ∀ i, A.S i 0 (σ₀ i) = A.Y i u₀)
    (h₁ : (A.now T).Balances σ₁ P) (hc₁ : ∀ i, A.S i T (σ₁ i) = A.Y i u₁)
    (hrun : A.IsRun Q m T u σ fun i t => q i t + a i t)
    (hp : ∀ i, IsGrowingFlow (H i) (R i) T (σ i) (X i) (a i))
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i t)
    (hrun' : A.IsRun (fun t => Q t + k • P) m T u' σ' fun i t => q' i t + a' i t)
    (hhard' : ∀ i, (∀ t, 0 < H i t) ∨ X' i = 0)
    (hcont' : ∀ i, ContinuousOn (X' i) (Icc 0 T))
    (hrate' : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (X' i) (H i t • a' i t) (Ioi t) t)
    (hvolume' : ∀ i, ∀ t ∈ Ioo 0 T, Tensor.trace (a' i t) = 0)
    (hbelow' : ∀ i, ∀ t ∈ Ioo 0 T, ‖Tensor.dev (σ' i t - X' i t)‖ ≤ Rmin i t)
    (hstart : ∀ i, A.rest m u' σ' 0 i 0 = A.rest m u σ 0 i 0) (hstartX : ∀ i, X' i 0 = X i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T, GapLE (M i t) (σ' i t) (q' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, A.φ i * (Φ i t +
      (Rmax i t * ‖a' i t‖ - ⟪σ' i t - X' i t, a' i t⟫_ℝ))) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * ((P u₀ + P u₁) / 2) + (∫ t in 0..T, ∑ i, A.φ i * (Φ i t +
      (Rmax i t * ‖a' i t‖ - ⟪σ' i t - X' i t, a' i t⟫_ℝ))) / k :=
  A.oneRun_bounds_of_internal hT hk (fun i => spring_pos (H i)) (fun i => spring_mono (hmono i)) h₀
    hc₀ h₁ hc₁ hrun (fun i => (hp i).cont)
    (fun i t ht => spring_rate (hp i).hardens ((hp i).rate t ht)) hrun' hcont'
    (fun i t ht => spring_rate (hhard' i) (hrate' i t ht)) hstart hstartX hM
    (fun i t ht => (hp i).helps ht (hardens_at (hhard' i) t) ((hbelow' i t ht).trans (hR i t ht).1))
    (fun i t ht => (hp i).cost ht (hardens_at (hhard' i) t) (hR i t ht).2 (hvolume' i t ht)) hΦ hint

/-- **W20 (a locked-in stress in a metal that yields).** The metal is that of `W5`. No load acts and
the thermal strains do not change. While it creeps, yields and grows stiffer on any course, the work
of the stress on the creep is at most the elastic energy and that of the hardening at the start. -/
theorem creepWork_le {m : ι → Tensor 3} {u : ℝ → U} (hT : 0 ≤ T) (hmono : ∀ i, Monotone (H i))
    (hrun : A.IsRun (fun _ => 0) (fun i _ => m i) T u σ fun i t => q i t + a i t)
    (hp : ∀ i, IsGrowingFlow (H i) (R i) T (σ i) (X i) (a i))
    (hg : IntegrableOn (fun t => ∑ i, A.φ i * ⟪σ i t, q i t⟫_ℝ) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, A.φ i * ⟪σ i t, q i t⟫_ℝ ≤
      ((A.now 0).energy fun i => σ i 0) + ∑ i, A.φ i * (‖X i 0‖ ^ 2 / H i 0) / 2 := by
  have h1 := A.creepWork_le_of_lockedIn hT (fun i => spring_pos (H i))
    (fun i => spring_mono (hmono i)) hrun (fun i => (hp i).cont)
    (fun i t ht => spring_rate (hp i).hardens ((hp i).rate t ht)) (fun i t ht => by
      have h2 := (hp i).helps ht (x := 0) (Y := 0) (Or.inr rfl)
        (by simpa [Tensor.dev] using (norm_nonneg _).trans ((hp i).below t ht))
      simp only [zero_sub, inner_neg_left] at h2
      linarith) hg
  simpa only [spring_energy (hardens_at (hp _).hardens 0)] using h1

/-- **W21 (one steady state bounds the creep damage for every course of the change).** The metal is
that of `W5`, the load is steady and the thermal strains do not change. `σ'` is any stress that
balances the load and stays within the yield surface before the metal hardens, and `v` any rate of
the displacements. The band `M` of each point holds all the states that it may reach at any time.
The creep damage in the time `T` is at most `T` times the gap, plus the energy of `σ' - σ 0` and
that of the hardening at the start, over `k`. -/
theorem ductilityExhaustion_le_of_steady {Q : U →ₗ[ℝ] ℝ} {m : ι → Tensor 3} {σ' : ι → Tensor 3}
    {v : U} {M : ι → Set (Tensor 3 × Tensor 3)} {δmin Φ : ι → ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i) (hδ : ∀ i, 0 < δmin i)
    (hmin : ∀ i, ∀ t ∈ Ioo 0 T, δmin i ≤ δ i t) (hmono : ∀ i, Monotone (H i))
    (hrun : A.IsRun (fun _ => Q) (fun i _ => m i) T u σ fun i t => q i t + a i t)
    (hp : ∀ i, IsGrowingFlow (H i) (R i) T (σ i) (X i) (a i))
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i)
    (hσ' : ∀ v, ∑ i, A.φ i * ⟪σ' i, A.Y i v⟫_ℝ = Q v)
    (hbelow' : ∀ i, ∀ t ∈ Ioo 0 T, ‖Tensor.dev (σ' i)‖ ≤ R i t)
    (hΦ : ∀ i, HarmGapLE (M i) (fun _ y => k * (w i * (s * ‖y‖ / δmin i))) (σ' i) (A.Y i v) (Φ i))
    (hg : IntegrableOn (fun t => ∑ i, A.φ i * (w i * (s * ‖q i t‖ / δ i t))) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, A.φ i * (w i * (s * ‖q i t‖ / δ i t)) ≤
      (T * (∑ i, A.φ i * Φ i) + (((A.now 0).energy fun i => σ' i - σ i 0) +
        ∑ i, A.φ i * (‖X i 0‖ ^ 2 / H i 0) / 2)) / k := by
  have h1 := A.harm_le_of_steady (g := fun i t _ y => w i * (s * ‖y‖ / δ i t)) hT hk
    (fun i => spring_pos (H i)) (fun i => spring_mono (hmono i)) hrun (fun i => (hp i).cont)
    (fun i t ht => spring_rate (hp i).hardens ((hp i).rate t ht)) hM (fun i t ht => by
      have h2 := (hp i).helps ht (x := σ' i) (Y := 0) (Or.inr rfl) (by simpa using hbelow' i t ht)
      simpa [inner_neg_left] using h2) hσ'
    (fun i t ht => harmGapLE_of_ductility hk.le (hw i) hs (hδ i) (hmin i t ht) (hΦ i)) hg
  simpa only [spring_energy (hardens_at (hp _).hardens 0)] using h1

/-! ## The steady bound for a bar -/

/-- For `x ≥ 0` and `p ≥ 1` the curve `x^p ((p + 1) - p x)` is largest at `x = 1`. -/
theorem rpow_mul_le_one {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) : x ^ p * (p + 1 - p * x) ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have h1 := one_add_mul_self_le_rpow_one_add (s := x⁻¹ - 1) (p := p + 1)
      (by linarith [inv_pos.2 hx]) (by linarith)
    rw [add_sub_cancel, Real.inv_rpow hx.le, Real.rpow_add_one hx.ne', mul_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos (Real.rpow_pos_of_pos hx p) hx).le
    have h3 : x ^ p * x * ((x ^ p)⁻¹ * x⁻¹) = 1 := by
      field_simp
    rw [h3] at h2
    calc _ = x ^ p * x * (1 + (p + 1) * (x⁻¹ - 1)) := by
          field_simp
          ring
      _ ≤ 1 := h2

/-- **W23 (the steady bound is exact for a bar).** A bar under a dead load has the stress `P`,
whatever its modulus. At each stress its metal creeps along the stress at any rate up to `A |x|^n`,
and at `P` it may creep that fast. The trial has the stress `P` and does not creep, and `k = P δ /
n`. Then the least gap is `k A P^n / δ`. So the bound of `W9` for the time `T`, `T` times the gap
over `k`, is `T A P^n / δ`, the damage of the fastest metal itself. -/
theorem steady_bar {A P n δ : ℝ} (hA : 0 ≤ A) (hP : 0 < P) (hn : 1 ≤ n) (hδ : 0 < δ)
    {M : Set (ℝ × ℝ)} (hM : ∀ p ∈ M, 0 ≤ p.1 * p.2 ∧ |p.2| ≤ A * |p.1| ^ n)
    (hfast : (P, A * P ^ n) ∈ M) :
    IsLeast {Φ | HarmGapLE M (fun _ y => P * δ / n * (‖y‖ / δ)) P 0 Φ}
      (P * δ / n * (A * P ^ n / δ)) := by
  have hn0 : 0 < n := by linarith
  have hpow : 0 < P ^ n := Real.rpow_pos_of_pos hP n
  have hk : ∀ y : ℝ, P * δ / n * (y / δ) = P / n * y := fun y => by field_simp
  constructor
  · rintro ⟨x, y⟩ hp
    obtain ⟨h1, h2⟩ := hM _ hp
    simp only at h1 h2
    simp only [hk, Real.norm_eq_abs, sub_zero, RCLike.inner_apply, conj_trivial]
    have h3 : x * y = |x| * |y| := by rw [← abs_mul, abs_of_nonneg h1]
    have h5 : y * (P - x) + P / n * |y| ≤ |y| * (P / n + P - |x|) := by
      linarith [mul_le_mul_of_nonneg_left (le_abs_self y) hP.le, mul_comm |x| |y|]
    have h6 : 0 ≤ P / n * (A * P ^ n) := by positivity
    refine (by linarith : _ ≤ |y| * (P / n + P - |x|)).trans ?_
    rcases le_total (P / n + P - |x|) 0 with h7 | h7
    · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg y) h7).trans h6
    · refine (mul_le_mul_of_nonneg_right h2 h7).trans ?_
      have h8 := rpow_mul_le_one hn (div_nonneg (abs_nonneg x) hP.le)
      rw [Real.div_rpow (abs_nonneg x) hP.le] at h8
      have h9 := mul_le_mul_of_nonneg_left h8 h6
      calc _ = P / n * (A * P ^ n) * (|x| ^ n / P ^ n * (n + 1 - n * (|x| / P))) := by
            field_simp
            ring
        _ ≤ _ := by linarith
  · intro Φ hΦ
    have h1 := hΦ _ hfast
    simp only [sub_self, inner_zero_left, zero_add, Real.norm_of_nonneg (mul_nonneg hA hpow.le)]
      at h1
    exact h1

end Part8
