module

public import Part7.Damage
public import Part7.WeakForm
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Metal that yields and hardens, under any loads, from any residual stress

Both the metal and the trial may yield. Plastic flow does at least as much work under the stress
that causes it as it would under any other stress inside the yield surface. So it only takes energy
out of the difference between truth and trial. Hardening is one more spring inside each point: it
stores energy, like the elastic strain. A structure of such points is a structure of `J` in a larger
space of stresses, so `J1` and `J4` apply to it as they stand. The loads and the thermal strain may
cycle, and the true material may start with a residual stress.

| Part | Content |
|---|---|
| P | one run bounds the harm in a metal that creeps, yields and hardens |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace Part7

variable {ι U V W : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Two pairs of a stress and an internal stress are the same if their parts are. -/
theorem withLp_prod_ext {V W : Type*} {x y : WithLp 2 (V × W)} (h₁ : x.fst = y.fst)
    (h₂ : x.snd = y.snd) : x = y := WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

/-- **A structure whose points store energy inside.** Each point has, beside its stress, an internal
stress in `W` that does no work on any displacement. -/
noncomputable def Solid.withInternal (B : Solid ι U V) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] : Solid ι U (WithLp 2 (V × W)) where
  φ := B.φ
  S i :=
    { toFun := fun x => WithLp.toLp 2 (B.S i x.fst, x.snd)
      map_add' := fun x y => withLp_prod_ext (by simp) (by simp)
      map_smul' := fun k x => withLp_prod_ext (by simp) (by simp) }
  Y i :=
    { toFun := fun v => WithLp.toLp 2 (B.Y i v, 0)
      map_add' := fun x y => withLp_prod_ext (by simp) (by simp)
      map_smul' := fun k x => withLp_prod_ext (by simp) (by simp) }
  s i := min (B.s i) 1
  φ_pos := B.φ_pos
  s_pos i := lt_min (B.s_pos i) one_pos
  symm i x y := by simp [WithLp.prod_inner_apply, B.symm i]
  coercive i x := by
    have h1 := B.coercive i x.fst
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (B.s i) 1) (sq_nonneg ‖x.fst‖)
    have h3 := mul_le_mul_of_nonneg_right (min_le_right (B.s i) 1) (sq_nonneg ‖x.snd‖)
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
    change _ ≤ ⟪B.S i x.fst, x.fst⟫_ℝ + ⟪x.snd, x.snd⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    linarith

variable {B : Solid ι U V}

theorem Solid.withInternal_energy (x : ι → V) (y : ι → W) :
    (B.withInternal W).energy (fun i => WithLp.toLp 2 (x i, y i)) =
      B.energy x + ∑ i, B.φ i * ‖y i‖ ^ 2 / 2 := by
  have h1 : ∀ i, ⟪(B.withInternal W).S i (WithLp.toLp 2 (x i, y i)), WithLp.toLp 2 (x i, y i)⟫_ℝ =
      ⟪B.S i (x i), x i⟫_ℝ + ‖y i‖ ^ 2 := fun i => by
    rw [WithLp.prod_inner_apply, ← real_inner_self_eq_norm_sq]
    rfl
  simp only [Solid.energy, h1, mul_add, Finset.sum_add_distrib, add_div, Finset.sum_div]
  rfl

theorem Solid.withInternal_balances {x : ι → V} {Q : U →ₗ[ℝ] ℝ} (y : ι → W)
    (h : B.Balances x Q) : (B.withInternal W).Balances (fun i => WithLp.toLp 2 (x i, y i)) Q := by
  intro v
  simpa [withInternal, WithLp.prod_inner_apply] using h v

/-- A run of the structure, with the internal strain `α` of its points and the start `c₀`, `α₀` of
another run taken as a mismatch, is a run of the larger structure. -/
theorem Solid.IsRun.withInternal {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T : ℝ} {u : ℝ → U}
    {σ c r : ι → ℝ → V} {α b : ι → ℝ → W} (h : B.IsRun Q m T u σ c r)
    (hα : ∀ i, ContinuousOn (α i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (α i) (b i t) (Ioi t) t) (c₀ : ι → V) (α₀ : ι → W) :
    (B.withInternal W).IsRun Q (fun i t => WithLp.toLp 2 (m i t + c₀ i, α₀ i)) T u
      (fun i t => WithLp.toLp 2 (σ i t, -α i t))
      (fun i t => WithLp.toLp 2 (c i t - c₀ i, α i t - α₀ i))
      (fun i t => WithLp.toLp 2 (r i t, b i t)) where
  equil t ht := Solid.withInternal_balances _ (h.equil t ht)
  compat i t ht := by
    have h1 := h.compat i t ht
    refine withLp_prod_ext ?_ ?_
    · change B.S i (σ i t) + (c i t - c₀ i) + (m i t + c₀ i) = B.Y i (u t)
      rw [← h1]
      abel
    · change -α i t + (α i t - α₀ i) + α₀ i = 0
      abel
  cont i := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.continuous.comp_continuousOn
    (((h.cont i).sub continuousOn_const).prodMk ((hα i).sub continuousOn_const))
  rate i t ht :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivWithinAt t
        (((h.rate i t ht).sub_const _).prodMk ((hb i t ht).sub_const _))

/-- The residual stress between two starts, with the internal stress between them. -/
theorem Solid.IsResidual.withInternal {ρ e : ι → V} (h : B.IsResidual ρ e) (α : ι → W) :
    (B.withInternal W).IsResidual (fun i => WithLp.toLp 2 (ρ i, -α i))
      fun i => WithLp.toLp 2 (e i, α i) := by
  obtain ⟨h1, w, hw⟩ := h
  refine ⟨Solid.withInternal_balances _ h1, w, fun i => withLp_prod_ext ?_ ?_⟩
  · simpa [Solid.withInternal] using hw i
  · simp [Solid.withInternal]

/-- The two flow conditions of `P1` add their cost to the gap of the creep. -/
theorem gap_of_internal {σ σ' r a r' a' : V} {α α' b b' : W} {Φ z h : ℝ}
    (hΦ : ⟪σ' - σ, r - r'⟫_ℝ + h ≤ Φ) (ha : ⟪σ' - σ, a⟫_ℝ - ⟪α' - α, b⟫_ℝ ≤ 0)
    (ha' : ⟪σ - σ', a'⟫_ℝ - ⟪α - α', b'⟫_ℝ ≤ z) :
    ⟪WithLp.toLp 2 (σ', -α') - WithLp.toLp 2 (σ, -α),
      WithLp.toLp 2 (r + a, b) - WithLp.toLp 2 (r' + a', b')⟫_ℝ + h ≤ Φ + z := by
  simp only [WithLp.prod_inner_apply, inner_sub_left, inner_sub_right, inner_add_right,
    inner_neg_left] at hΦ ha ha' ⊢
  linarith

/-- **P1 (one run bounds the harm in a metal that creeps, yields and hardens).** The inelastic rate
of the true material is a creep rate `r` in the band and a plastic rate `a`. Hardening stores the
energy `‖α‖² / 2` in each unit of volume, with an internal strain `α` of any kind. The trial has the
same loads and thermal strains, which may cycle, and may creep, yield and harden too. The state of
each does at least as much work on its own plastic flow as the state of the other would (`P3`), up
to `z` for the trial (`P3a`). Then for every material in the band and **any** residual stress at the
start, the harm is at most the total gap, plus `z`, plus the energy between the two starts, over
`k`. -/
theorem oneRun_damage_of_internal {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ} {u u' : ℝ → U}
    {σ c r a σ' c' r' a' : ι → ℝ → V} {α b α' b' : ι → ℝ → W} {M : ι → ℝ → Set (V × V)}
    {g : ι → ℝ → V → V → ℝ} {Φ z : ι → ℝ → ℝ} {ρ : ι → V} (hT : 0 ≤ T) (hk : 0 < k)
    (h : B.IsRun Q m T u σ c fun i t => r i t + a i t)
    (hα : ∀ i, ContinuousOn (α i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (α i) (b i t) (Ioi t) t)
    (h' : B.IsRun Q m T u' σ' c' fun i t => r' i t + a' i t)
    (hα' : ∀ i, ContinuousOn (α' i) (Icc 0 T))
    (hb' : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (α' i) (b' i t) (Ioi t) t)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ' i t - σ i t, a i t⟫_ℝ - ⟪α' i t - α i t, b i t⟫_ℝ ≤ 0)
    (ha' : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ i t - σ' i t, a' i t⟫_ℝ - ⟪α i t - α' i t, b' i t⟫_ℝ ≤ z i t)
    (hρ : B.IsResidual ρ fun i => c' i 0 - c i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun x y => k * g i t x y) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * (Φ i t + z i t)) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * g i t (σ i t) (r i t)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * g i t (σ i t) (r i t) ≤
      ((∫ t in 0..T, ∑ i, B.φ i * (Φ i t + z i t)) +
        (B.energy ρ + ∑ i, B.φ i * ‖α' i 0 - α i 0‖ ^ 2 / 2)) / k := by
  have h1 := h.withInternal hα hb (fun i => c i 0) fun i => α i 0
  have h2 := h'.withInternal hα' hb' (fun i => c i 0) fun i => α i 0
  have h3 := hρ.withInternal fun i => α' i 0 - α i 0
  have h5 := oneRun_damage (B := B.withInternal W)
    (M := fun i t => {(WithLp.toLp 2 (σ i t, -α i t), WithLp.toLp 2 (r i t + a i t, b i t))})
    (g := fun i t _ _ => g i t (σ i t) (r i t)) (Φ := fun i t => Φ i t + z i t) hT hk
    { h1 with start := fun i => withLp_prod_ext (by simp) (by simp) } (fun _ _ _ => rfl) h2 h3
    (fun i t ht p hp => ?_) (by simpa [Solid.withInternal] using hint)
    (by simpa [Solid.withInternal] using hg)
  · rw [Solid.withInternal_energy] at h5
    simpa [norm_sub_rev, Solid.withInternal] using h5
  · rw [mem_singleton_iff.1 hp]
    exact gap_of_internal (hΦ i t ht _ (hM i t ht)) (ha i t ht) (ha' i t ht)

/-- **P2 (the same for a displacement).** The statement of `J1` for a metal that creeps, yields and
hardens, under any loads and from any residual stress. The trial carries the extra load `k • P`. -/
theorem oneRun_bounds_of_internal {P : U →ₗ[ℝ] ℝ} {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ}
    {u u' : ℝ → U} {σ c r a σ' c' r' a' : ι → ℝ → V} {α b α' b' : ι → ℝ → W}
    {M : ι → ℝ → Set (V × V)} {Φ z : ι → ℝ → ℝ} {σP ρ : ι → V} {uP : U} (hT : 0 ≤ T) (hk : 0 < k)
    (hP : B.Balances σP P) (hPc : ∀ i, B.S i (σP i) = B.Y i uP)
    (h : B.IsRun Q m T u σ c fun i t => r i t + a i t)
    (hα : ∀ i, ContinuousOn (α i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (α i) (b i t) (Ioi t) t)
    (h' : B.IsRun (fun t => Q t + k • P) m T u' σ' c' fun i t => r' i t + a' i t)
    (hα' : ∀ i, ContinuousOn (α' i) (Icc 0 T))
    (hb' : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (α' i) (b' i t) (Ioi t) t)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ' i t - σ i t, a i t⟫_ℝ - ⟪α' i t - α i t, b i t⟫_ℝ ≤ 0)
    (ha' : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ i t - σ' i t, a' i t⟫_ℝ - ⟪α i t - α' i t, b' i t⟫_ℝ ≤ z i t)
    (hρ : B.IsResidual ρ fun i => c' i 0 - c i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T, GapLE (M i t) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * (Φ i t + z i t)) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * P uP + (∫ t in 0..T, ∑ i, B.φ i * (Φ i t + z i t)) / k +
      ((B.energy ρ + ∑ i, B.φ i * ‖α' i 0 - α i 0‖ ^ 2 / 2) / k -
        ∑ i, B.φ i * ⟪σP i, c' i 0 - c i 0⟫_ℝ) := by
  have h1 := h.withInternal hα hb (fun i => c i 0) fun i => α i 0
  have h2 := h'.withInternal hα' hb' (fun i => c i 0) fun i => α i 0
  have h5 := oneRun_bounds (B := B.withInternal W) (P := P) (uP := uP)
    (σP := fun i => WithLp.toLp 2 (σP i, 0))
    (M := fun i t => {(WithLp.toLp 2 (σ i t, -α i t), WithLp.toLp 2 (r i t + a i t, b i t))})
    (Φ := fun i t => Φ i t + z i t) hT hk (Solid.withInternal_balances _ hP)
    (fun i => withLp_prod_ext (hPc i) rfl)
    { h1 with start := fun i => withLp_prod_ext (by simp) (by simp) } (fun _ _ _ => rfl) h2
    (hρ.withInternal fun i => α' i 0 - α i 0)
    (fun i t ht p hp => ?_) (by simpa [Solid.withInternal] using hint)
  · rw [Solid.withInternal_energy] at h5
    simpa [norm_sub_rev, Solid.withInternal, WithLp.prod_inner_apply] using h5
  · rw [mem_singleton_iff.1 hp]
    simpa using gap_of_internal (h := 0) (by simpa using hΦ i t ht _ (hM i t ht)) (ha i t ht)
      (ha' i t ht)

/-- **P3 (plastic flow only helps).** Let the metal at `x` flow plastically at the rate `a`, without
a change of volume and in the direction of the deviator of `x`, and only if the size of that
deviator has reached the yield value `R`. A stress `σ` below yield does no more work on this flow
than `x` does. `R` is `√(2/3)` times the yield stress. -/
theorem Tensor.inner_plastic_nonpos {σ x a : Tensor 3} {R : ℝ} (ha : trace a = 0)
    (hdir : ‖a‖ • dev x = ‖dev x‖ • a) (hyield : a = 0 ∨ R ≤ ‖dev x‖) (hσ : ‖dev σ‖ ≤ R) :
    ⟪σ - x, a⟫_ℝ ≤ 0 := by
  rcases hyield with rfl | h
  · simp
  · have h1 : ⟪dev x, a⟫_ℝ = ‖dev x‖ * ‖a‖ := inner_eq_norm_mul_iff_real.2 hdir
    rw [inner_sub_left, ← inner_dev (a := σ) ha, ← inner_dev (a := x) ha, h1]
    have h2 := real_inner_le_norm (dev σ) a
    nlinarith [norm_nonneg a, mul_le_mul_of_nonneg_right (hσ.trans h) (norm_nonneg a)]

/-- **P3a (what plastic flow of the trial costs).** The trial flows plastically at any rate `a'`
without change of volume, under the stress `x'`. The stress `x` of the true metal is no higher than
its yield value `R`. It does more work on this flow than `x'` does by at most `R ‖a'‖ - ⟪x', a'⟫`.
This is zero for a trial that yields at `R` as a metal does. With hardening `x` and `x'` are the
stresses less the back stresses. -/
theorem Tensor.inner_plastic_le {x x' a' : Tensor 3} {R : ℝ} (ha : trace a' = 0)
    (hx : ‖dev x‖ ≤ R) : ⟪x - x', a'⟫_ℝ ≤ R * ‖a'‖ - ⟪x', a'⟫_ℝ := by
  rw [inner_sub_left, ← inner_dev (a := x) ha]
  linarith [(real_inner_le_norm (dev x) a').trans (mul_le_mul_of_nonneg_right hx (norm_nonneg a'))]

/-- A trial that yields at `R'` as a metal does pays only for the scatter in yield stress. -/
theorem Tensor.plastic_cost_eq {x' a' : Tensor 3} {R R' : ℝ} (ha : trace a' = 0)
    (hdir : ‖a'‖ • dev x' = ‖dev x'‖ • a') (hyield : ‖dev x'‖ = R') :
    R * ‖a'‖ - ⟪x', a'⟫_ℝ = (R - R') * ‖a'‖ := by
  rw [← inner_dev (a := x') ha, inner_eq_norm_mul_iff_real.2 hdir, hyield]
  ring

/-- **Von Mises yield with linear kinematic hardening.** The plastic strain `p` moves the yield
surface by the back stress `H • p`. The deviator of the stress less the back stress never passes the
size `R`, which may change with time, as it does with the temperature. The plastic rate `a` is along
that deviator, and is not zero only at the size `R`. `R` is `√(2/3)` times the yield stress. With
`H = 0` the metal does not harden. -/
structure Tensor.IsPlasticFlow (H : ℝ) (R : ℝ → ℝ) (T : ℝ) (σ p a : ℝ → Tensor 3) : Prop where
  cont : ContinuousOn p (Icc 0 T)
  rate : ∀ t ∈ Ioo 0 T, HasDerivWithinAt p (a t) (Ioi t) t
  volume : ∀ t ∈ Ioo 0 T, trace (a t) = 0
  below : ∀ t ∈ Ioo 0 T, ‖dev (σ t - H • p t)‖ ≤ R t
  along : ∀ t ∈ Ioo 0 T, ‖a t‖ • dev (σ t - H • p t) = ‖dev (σ t - H • p t)‖ • a t
  yields : ∀ t ∈ Ioo 0 T, a t = 0 ∨ R t ≤ ‖dev (σ t - H • p t)‖

/-- **P4 (one run bounds the creep damage under any loads, with yield and hardening).** The metal
creeps in the band `M` and yields at a stress between `Rmin` and `Rmax`, with the hardening modulus
`H`. The trial has a plastic strain of its own, of any rate, that keeps its stress less its back
stress within `Rmin`. The loads and the thermal strains may cycle, and the metal may start with any
creep strain, plastic strain and residual stress. The creep damage is at most the gap of the creep,
plus the cost of the plastic flow (`P3a`), plus the energy between the two starts, over `k`. -/
theorem ductilityExhaustion_le_of_yielding {B : Solid ι U (Tensor 3)} {Q : ℝ → U →ₗ[ℝ] ℝ}
    {m : ι → ℝ → Tensor 3} {T k s : ℝ} {u u' : ℝ → U} {σ c q p a σ' c' q' p' a' : ι → ℝ → Tensor 3}
    {M : ι → ℝ → Set (Tensor 3 × Tensor 3)} {H : ι → ℝ} {R Rmin Rmax δ : ι → ℝ → ℝ}
    {δmin w : ι → ℝ} {Φ : ι → ℝ → ℝ} {ρ : ι → Tensor 3} (hT : 0 ≤ T) (hk : 0 < k) (hs : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i) (hδ : ∀ i, 0 < δmin i) (hmin : ∀ i, ∀ t ∈ Ioo 0 T, δmin i ≤ δ i t)
    (hH : ∀ i, 0 ≤ H i) (hR : ∀ i, ∀ t ∈ Ioo 0 T, R i t ∈ Icc (Rmin i t) (Rmax i t))
    (h : B.IsRun Q m T u σ c fun i t => q i t + a i t)
    (hp : ∀ i, Tensor.IsPlasticFlow (H i) (R i) T (σ i) (p i) (a i))
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i t)
    (h' : B.IsRun Q m T u' σ' c' fun i t => q' i t + a' i t)
    (hcont' : ∀ i, ContinuousOn (p' i) (Icc 0 T))
    (hrate' : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (p' i) (a' i t) (Ioi t) t)
    (hvolume' : ∀ i, ∀ t ∈ Ioo 0 T, Tensor.trace (a' i t) = 0)
    (hbelow' : ∀ i, ∀ t ∈ Ioo 0 T, ‖Tensor.dev (σ' i t - H i • p' i t)‖ ≤ Rmin i t)
    (hρ : B.IsResidual ρ fun i => c' i 0 - c i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun _ y => k * (w i * (s * ‖y‖ / δmin i))) (σ' i t) (q' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * (Φ i t +
      (Rmax i t * ‖a' i t‖ - ⟪σ' i t - H i • p' i t, a' i t⟫_ℝ))) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * (w i * (s * ‖q i t‖ / δ i t))) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * (w i * (s * ‖q i t‖ / δ i t)) ≤
      ((∫ t in 0..T, ∑ i, B.φ i * (Φ i t +
        (Rmax i t * ‖a' i t‖ - ⟪σ' i t - H i • p' i t, a' i t⟫_ℝ))) +
        (B.energy ρ + ∑ i, B.φ i * (H i * ‖p' i 0 - p i 0‖ ^ 2) / 2)) / k := by
  have hroot : ∀ i, √(H i) * √(H i) = H i := fun i => Real.mul_self_sqrt (hH i)
  have h1 := oneRun_damage_of_internal (g := fun i t _ y => w i * (s * ‖y‖ / δ i t))
    (α := fun i t => √(H i) • p i t) (b := fun i t => √(H i) • a i t)
    (α' := fun i t => √(H i) • p' i t) (b' := fun i t => √(H i) • a' i t)
    (z := fun i t => Rmax i t * ‖a' i t‖ - ⟪σ' i t - H i • p' i t, a' i t⟫_ℝ) hT hk h
    (fun i => (hp i).cont.fun_const_smul _)
    (fun i t ht => ((hp i).rate t ht).fun_const_smul _) h'
    (fun i => (hcont' i).fun_const_smul _)
    (fun i t ht => (hrate' i t ht).fun_const_smul _) hM
    (fun i t ht => ?_) (fun i t ht => ?_) hρ (fun i t ht y hy => ?_) hint hg
  · have h2 : ∀ i, ‖√(H i) • p' i 0 - √(H i) • p i 0‖ ^ 2 =
        H i * ‖p' i 0 - p i 0‖ ^ 2 := fun i => by
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hH i)]
    simpa only [h2] using h1
  · have h2 := Tensor.inner_plastic_nonpos ((hp i).volume t ht) ((hp i).along t ht)
      ((hp i).yields t ht) ((hbelow' i t ht).trans (hR i t ht).1)
    simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      hroot] at h2 ⊢
    linarith
  · have h2 := Tensor.inner_plastic_le (x' := σ' i t - H i • p' i t) (hvolume' i t ht)
      (((hp i).below t ht).trans (hR i t ht).2)
    simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      hroot] at h2 ⊢
    linarith
  · have h2 : s * ‖y.2‖ / δ i t ≤ s * ‖y.2‖ / δmin i :=
      div_le_div_of_nonneg_left (mul_nonneg hs (norm_nonneg _)) (hδ i) (hmin i t ht)
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hw i)) hk.le
    exact (add_le_add_right h3 _).trans (hΦ i t ht y hy)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Body X U V μ}

/-- The integral of a power over a body is at most the integral of a bound on it. -/
theorem inner_sub_inner_le {x a : Lp V 2 μ} {y b : Lp W 2 μ} {z : X → ℝ} (hz : Integrable z μ)
    (h : ∀ᵐ p ∂μ, ⟪x p, a p⟫_ℝ - ⟪y p, b p⟫_ℝ ≤ z p) : ⟪x, a⟫_ℝ - ⟪y, b⟫_ℝ ≤ ∫ p, z p ∂μ := by
  rw [L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner x a) (L2.integrable_inner y b)]
  exact integral_mono_ae ((L2.integrable_inner x a).sub (L2.integrable_inner y b)) hz h

/-- **P5 (the same without a mesh).** The statement of `P1` for a body, in the weak form: integrals
over the body take the place of the sums. -/
theorem Body.oneRun_damage_of_internal {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ℝ → Lp V 2 μ} {T k : ℝ}
    {u u' : ℝ → U} {σ c r a σ' c' r' a' : ℝ → Lp V 2 μ} {α b α' b' : ℝ → Lp W 2 μ}
    {M : X → ℝ → Set (V × V)} {g : X → ℝ → V → V → ℝ} {Φ z : ℝ → X → ℝ} {ρ : Lp V 2 μ} (hT : 0 ≤ T)
    (hk : 0 < k) (h : A.IsRun Q m T u σ c fun t => r t + a t) (hα : ContinuousOn α (Icc 0 T))
    (hb : ∀ t ∈ Ioo 0 T, HasDerivWithinAt α (b t) (Ioi t) t)
    (h' : A.IsRun Q m T u' σ' c' fun t => r' t + a' t) (hα' : ContinuousOn α' (Icc 0 T))
    (hb' : ∀ t ∈ Ioo 0 T, HasDerivWithinAt α' (b' t) (Ioi t) t)
    (hM : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (σ t x, r t x) ∈ M x t)
    (ha : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ,
      ⟪(σ' t - σ t) x, a t x⟫_ℝ - ⟪(α' t - α t) x, b t x⟫_ℝ ≤ 0)
    (ha' : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ,
      ⟪(σ t - σ' t) x, a' t x⟫_ℝ - ⟪(α t - α' t) x, b' t x⟫_ℝ ≤ z t x)
    (hρ : A.IsResidual ρ (c' 0 - c 0))
    (hΦ : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ,
      HarmGapLE (M x t) (fun x' y => k * g x t x' y) (σ' t x) (r' t x) (Φ t x))
    (hint : ∀ t ∈ Ioo 0 T, Integrable (Φ t) μ) (hz : ∀ t ∈ Ioo 0 T, Integrable (z t) μ)
    (hint' : IntegrableOn (fun t => ∫ x, Φ t x ∂μ + ∫ x, z t x ∂μ) (Icc 0 T))
    (hg : ∀ t ∈ Ioo 0 T, Integrable (fun x => g x t (σ t x) (r t x)) μ)
    (hg' : IntegrableOn (fun t => ∫ x, g x t (σ t x) (r t x) ∂μ) (Icc 0 T)) :
    ∫ t in 0..T, ∫ x, g x t (σ t x) (r t x) ∂μ ≤
      ((∫ t in 0..T, (∫ x, Φ t x ∂μ + ∫ x, z t x ∂μ)) +
        (A.energy ρ + ‖α' 0 - α 0‖ ^ 2 / 2)) / k := by
  have h1 := Part7.oneRun_damage_of_internal (B := A.toSolid) (M := fun _ t => {(σ t, r t)})
    (g := fun _ t _ _ => ∫ x, g x t (σ t x) (r t x) ∂μ) (Φ := fun _ t => ∫ x, Φ t x ∂μ)
    (z := fun _ t => ∫ x, z t x ∂μ) (α := fun _ => α) (b := fun _ => b) (α' := fun _ => α')
    (b' := fun _ => b') hT hk h.toSolid (fun _ => hα) (fun _ => hb) h'.toSolid (fun _ => hα')
    (fun _ => hb') (fun _ _ _ => rfl)
    (fun _ t ht => by
      simpa using inner_sub_inner_le (integrable_zero X ℝ μ) (ha t ht))
    (fun _ t ht => inner_sub_inner_le (hz t ht) (ha' t ht)) hρ.toSolid
    (fun _ t ht p hp => by
      rw [mem_singleton_iff.1 hp, ← integral_const_mul]
      refine inner_add_le ((hg t ht).const_mul k) (hint t ht) ?_
      filter_upwards [hM t ht, hΦ t ht] with x h3 h4 using h4 _ h3)
    (by simpa [toSolid] using hint') (by simpa [toSolid] using hg')
  rw [energy_eq] at h1
  simpa [toSolid] using h1

end Part7
