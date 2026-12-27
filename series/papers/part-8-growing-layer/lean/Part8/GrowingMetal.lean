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

/-- **Von Mises yield with kinematic hardening that may grow.** The back stress `X` follows the
plastic rate `a` with the modulus `H t` of the instant. The deviator of the stress less the back
stress never passes the size `R t`, which may change with time. The plastic rate is along that
deviator, and is not zero only at the size `R t`, which is `√(2/3)` times the yield stress. With a
constant `H` this is the metal of `P4`. -/
structure IsGrowingFlow (H R : ℝ → ℝ) (T : ℝ) (σ X a : ℝ → Tensor 3) : Prop where
  cont : ContinuousOn X (Icc 0 T)
  rate : ∀ t ∈ Ioo 0 T, HasDerivWithinAt X (H t • a t) (Ioi t) t
  volume : ∀ t ∈ Ioo 0 T, Tensor.trace (a t) = 0
  below : ∀ t ∈ Ioo 0 T, ‖Tensor.dev (σ t - X t)‖ ≤ R t
  along : ∀ t ∈ Ioo 0 T, ‖a t‖ • Tensor.dev (σ t - X t) = ‖Tensor.dev (σ t - X t)‖ • a t
  yields : ∀ t ∈ Ioo 0 T, a t = 0 ∨ R t ≤ ‖Tensor.dev (σ t - X t)‖

/-- **W5 (one run bounds the creep damage of a metal that changes under load).** The modulus of
elasticity and of hardening grow on any course, the yield stress stays between `Rmin` and `Rmax`,
the creep rate stays in the band `M` and the ductility does not fall below `δmin`. All of these may
change with place and time. The trial flows plastically at any rate that keeps its stress less its
back stress within `Rmin`. The loads and the thermal strains may cycle. The creep damage by
ductility exhaustion, weighted by `w`, is at most the gap of the creep, plus the cost of the plastic
flow, plus the energy between the two starts, over `k`. -/
theorem ductilityExhaustion_le {A : GrowingSolid ι U (Tensor 3)} {Q : ℝ → U →ₗ[ℝ] ℝ}
    {m : ι → ℝ → Tensor 3} {T k s : ℝ} {u u' : ℝ → U} {σ q X a σ' q' X' a' : ι → ℝ → Tensor 3}
    {M : ι → ℝ → Set (Tensor 3 × Tensor 3)} {H R Rmin Rmax δ δmin : ι → ℝ → ℝ} {w : ι → ℝ}
    {Φ : ι → ℝ → ℝ} (hT : 0 ≤ T) (hk : 0 < k) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i)
    (hδ : ∀ i t, 0 < δmin i t) (hmin : ∀ i, ∀ t ∈ Ioo 0 T, δmin i t ≤ δ i t)
    (hpos : ∀ i t, 0 < H i t) (hmono : ∀ i, Monotone (H i))
    (hR : ∀ i, ∀ t ∈ Ioo 0 T, R i t ∈ Icc (Rmin i t) (Rmax i t))
    (hrun : A.IsRun Q m T u σ fun i t => q i t + a i t)
    (hp : ∀ i, IsGrowingFlow (H i) (R i) T (σ i) (X i) (a i))
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i t)
    (hrun' : A.IsRun Q m T u' σ' fun i t => q' i t + a' i t)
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
  refine A.oneRun_damage_of_internal (g := fun i t _ y => w i * (s * ‖y‖ / δ i t)) hT hk hpos hmono
    hrun (fun i => (hp i).cont) (fun i => (hp i).rate) hrun' hcont' hrate' hM (fun i t ht => ?_)
    (fun i t ht => ?_) (fun i t ht y hy => ?_) hint hg
  · have h1 := Tensor.inner_plastic_nonpos ((hp i).volume t ht) ((hp i).along t ht)
      ((hp i).yields t ht) ((hbelow' i t ht).trans (hR i t ht).1)
    simp only [inner_sub_left] at h1 ⊢
    linarith
  · have h1 := Tensor.inner_plastic_le (x' := σ' i t - X' i t) (hvolume' i t ht)
      (((hp i).below t ht).trans (hR i t ht).2)
    simp only [inner_sub_left] at h1 ⊢
    linarith
  · have h1 : s * ‖y.2‖ / δ i t ≤ s * ‖y.2‖ / δmin i t :=
      div_le_div_of_nonneg_left (mul_nonneg hs (norm_nonneg _)) (hδ i t) (hmin i t ht)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hw i)) hk.le
    exact (add_le_add_right h2 _).trans (hΦ i t ht y hy)

end Part8
