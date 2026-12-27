module

public import Part7.LockedIn
public import Part7.Existence

/-!
# Metal that creeps, yields and hardens: the bounds in full

The theorems of `Hardening` and `LockedIn` ask of the plastic flow only what their proofs need. Here
they are stated for a metal that yields when the size of a part `D` of its stress reaches a value
`R`, and whose hardening moves the yield surface in proportion to the plastic strain (Prager). With
`D` the deviator this is the metal of von Mises, and with `D` the stress itself it is a bar. Each
bound is given for a finite element model and for a body without a mesh.

| Part | Content |
|---|---|
| P | one run bounds the damage and the displacements of a metal that creeps and yields |
| Q | the same for steady loads, locked-in stresses and faster creep |
| R | a metal that creeps and yields has no more than one history |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Part7

/-! ## One point at one instant -/

section point
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : V → V}
  {H R Rmin Rmax : ℝ} {x p a x' p' a' : V}

/-- **Plastic flow at one point and instant**, under the stress `x` with the plastic strain `p` and
the plastic rate `a`. `D` is the part of a stress that works on plastic flow. The size of that part
of the stress less the back stress `H • p` never passes `R`. The flow is along it, and is not zero
only where that size is `R`. -/
structure FlowsAt (D : V → V) (H R : ℝ) (x p a : V) : Prop where
  works : ∀ y, ⟪D y, a⟫_ℝ = ⟪y, a⟫_ℝ
  below : ‖D (x - H • p)‖ ≤ R
  along : ‖a‖ • D (x - H • p) = ‖D (x - H • p)‖ • a
  yields : a = 0 ∨ R ≤ ‖D (x - H • p)‖

/-- **Plastic flow of a trial at one point and instant.** It may have any rate and any direction in
which `D` works, but the stress less the back stress stays within `R`. -/
structure TrialFlowsAt (D : V → V) (H R : ℝ) (x p a : V) : Prop where
  works : ∀ y, ⟪D y, a⟫_ℝ = ⟪y, a⟫_ℝ
  below : ‖D (x - H • p)‖ ≤ R

/-- The metal of von Mises and Prager, in tensors, is of this kind. -/
theorem Tensor.IsPlasticFlow.flowsAt {H T t : ℝ} {R : ℝ → ℝ} {σ p a : ℝ → Tensor 3}
    (h : IsPlasticFlow H R T σ p a) (ht : t ∈ Ioo 0 T) :
    FlowsAt dev H (R t) (σ t) (p t) (a t) :=
  ⟨fun _ => inner_dev (h.volume t ht), h.below t ht, h.along t ht, h.yields t ht⟩

/-- A bar is of this kind: its stress less the back stress never passes `R` in size, and it flows in
the direction of that stress. -/
theorem flowsAt_bar {H R x p a : ℝ} (hbelow : |x - H * p| ≤ R) (halong : 0 ≤ a * (x - H * p))
    (hyields : a = 0 ∨ R ≤ |x - H * p|) : FlowsAt id H R x p a where
  works _ := rfl
  below := hbelow
  along := by
    simp only [id, smul_eq_mul, Real.norm_eq_abs]
    rcases mul_nonneg_iff.1 halong with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg h2, mul_comm]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]
      ring
  yields := hyields

theorem FlowsAt.power_eq (h : FlowsAt D H R x p a) :
    ⟪x - H • p, a⟫_ℝ = ‖D (x - H • p)‖ * ‖a‖ := by
  rw [← h.works, inner_eq_norm_mul_iff_real.2 h.along]

/-- A stress inside the yield surface does no more work on the flow than the stress that causes it
(Hill). The back stresses enter through the energy of hardening. -/
theorem FlowsAt.work_le (h : FlowsAt D H R x p a) (hH : 0 ≤ H) (hx' : ‖D (x' - H • p')‖ ≤ R) :
    ⟪x' - x, a⟫_ℝ - ⟪√H • p' - √H • p, √H • a⟫_ℝ ≤ 0 := by
  have hroot : √H * √H = H := Real.mul_self_sqrt hH
  have h1 : ⟪x' - H • p', a⟫_ℝ ≤ ⟪x - H • p, a⟫_ℝ := by
    rw [h.power_eq, ← h.works]
    refine (real_inner_le_norm _ _).trans ?_
    rcases h.yields with h2 | h2
    · simp [h2]
    · exact mul_le_mul_of_nonneg_right (hx'.trans h2) (norm_nonneg _)
  simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hroot]
    at h1 ⊢
  linarith

/-- The stress works on the flow no less than the hardening takes up. -/
theorem FlowsAt.stored_le (h : FlowsAt D H R x p a) (hH : 0 ≤ H) :
    ⟪√H • p, √H • a⟫_ℝ ≤ ⟪x, a⟫_ℝ := by
  have hroot : √H * √H = H := Real.mul_self_sqrt hH
  have h1 : 0 ≤ ⟪x - H • p, a⟫_ℝ := by rw [h.power_eq]; positivity
  simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hroot]
    at h1 ⊢
  linarith

/-- What the plastic flow of the trial costs at one point: nothing if the trial yields as the metal
does, and the scatter of the yield stress times the plastic rate if it yields at `Rmin`. -/
noncomputable def flowCost (H Rmax : ℝ) (x p a : V) : ℝ := Rmax * ‖a‖ - ⟪x - H • p, a⟫_ℝ

/-- What the plastic flow of the trial costs, against a metal that yields at `Rmax` or below. -/
theorem TrialFlowsAt.work_le (h : TrialFlowsAt D H Rmin x' p' a') (hH : 0 ≤ H)
    (hx : ‖D (x - H • p)‖ ≤ Rmax) : ⟪x - x', a'⟫_ℝ - ⟪√H • p - √H • p', √H • a'⟫_ℝ ≤
      flowCost H Rmax x' p' a' := by
  have hroot : √H * √H = H := Real.mul_self_sqrt hH
  have h1 : ⟪x - H • p, a'⟫_ℝ ≤ Rmax * ‖a'‖ := by
    rw [← h.works]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  simp only [flowCost, inner_sub_left, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    hroot] at h1 ⊢
  linarith

/-- The energy that hardening stores between two plastic strains. -/
theorem norm_sq_root_smul (hH : 0 ≤ H) (p p' : V) :
    ‖√H • p' - √H • p‖ ^ 2 = H * ‖p' - p‖ ^ 2 := by
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hH]

/-- Flow at `l` times the rate is again plastic flow. -/
theorem FlowsAt.smul {l : ℝ} (h : FlowsAt D H R x p a) (hl : 0 < l) :
    FlowsAt D H R x p (l • a) where
  works y := by rw [inner_smul_right, inner_smul_right, h.works]
  below := h.below
  along := by
    rw [norm_smul, Real.norm_of_nonneg hl.le, mul_smul, h.along, smul_comm]
  yields := h.yields.imp (fun h1 => by rw [h1, smul_zero]) id

end point

/-- A creep rate in a von Mises band does work as the sizes of the deviator and of the rate say, and
it is no faster than the upper curve. `s = √(2/3)` turns the sizes into those of von Mises. -/
theorem Tensor.work_of_mem_misesBand {lo hi : ℝ → ℝ} {s : ℝ} {σ q : Tensor 3} (hs : 0 < s)
    (h : (σ, q) ∈ misesBand lo hi) : ⟪σ, q⟫_ℝ = ‖dev σ‖ * ‖q‖ ∧
      s * ‖q‖ ≤ (fun y => s * hi (s * y)) (‖dev σ‖ / s) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← inner_dev h1]; exact inner_eq_norm_mul_iff_real.2 h3, ?_⟩
  beta_reduce
  rw [mul_div_cancel₀ _ hs.ne']
  exact mul_le_mul_of_nonneg_left h2.2 hs.le

/-! ## Finite element models -/

section finite
variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {B : Solid ι U V} {D : V → V} {H : ι → ℝ} {R Rmin Rmax : ι → ℝ → ℝ}

/-- **A run of a metal that creeps at the rate `q` and flows plastically at the rate `a`.** The
inelastic strain `c` holds both, and `p` is the plastic part. -/
structure Solid.IsMetalRun (B : Solid ι U V) (D : V → V) (H : ι → ℝ) (R : ι → ℝ → ℝ)
    (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ι → ℝ → V) (T : ℝ) (u : ℝ → U) (σ c q p a : ι → ℝ → V) : Prop
    extends B.IsRun Q m T u σ c fun i t => q i t + a i t where
  contp : ∀ i, ContinuousOn (p i) (Icc 0 T)
  ratep : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (p i) (a i t) (Ioi t) t
  flows : ∀ i, ∀ t ∈ Ioo 0 T, FlowsAt D (H i) (R i t) (σ i t) (p i t) (a i t)

/-- **A trial run** with creep at any rate `q` and plastic flow at any rate `a` that keeps the
stress less the back stress within `R`. -/
structure Solid.IsTrialRun (B : Solid ι U V) (D : V → V) (H : ι → ℝ) (R : ι → ℝ → ℝ)
    (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ι → ℝ → V) (T : ℝ) (u : ℝ → U) (σ c q p a : ι → ℝ → V) : Prop
    extends B.IsRun Q m T u σ c fun i t => q i t + a i t where
  contp : ∀ i, ContinuousOn (p i) (Icc 0 T)
  ratep : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (p i) (a i t) (Ioi t) t
  flows : ∀ i, ∀ t ∈ Ioo 0 T, TrialFlowsAt D (H i) (R i t) (σ i t) (p i t) (a i t)

variable {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ} {u u' : ℝ → U}
  {σ c q p a σ' c' q' p' a' : ι → ℝ → V} {M : ι → ℝ → Set (V × V)} {Φ : ι → ℝ → ℝ} {ρ : ι → V}

/-- **P6 (one run bounds the harm of a metal that creeps and yields, in any model).** The metal
creeps in the band `M` and yields at a value `R` between `Rmin` and `Rmax`, with the hardening
moduli `H`. Loads and thermal strains may change in any way, and the metal may start with any
strains and any residual stress. The trial keeps its stress less its back stress within `Rmin`.
Then the harm is at most the gap of the creep, plus what the plastic flow of the trial costs, plus
the energy between the two starts, over `k`. -/
theorem oneRun_damage_of_yielding {g : ι → ℝ → V → V → ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (hH : ∀ i, 0 ≤ H i) (hR : ∀ i, ∀ t ∈ Ioo 0 T, R i t ∈ Icc (Rmin i t) (Rmax i t))
    (h : B.IsMetalRun D H R Q m T u σ c q p a) (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i t)
    (h' : B.IsTrialRun D H Rmin Q m T u' σ' c' q' p' a')
    (hρ : B.IsResidual ρ fun i => c' i 0 - c i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun x y => k * g i t x y) (σ' i t) (q' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i *
      (Φ i t + flowCost (H i) (Rmax i t) (σ' i t) (p' i t) (a' i t))) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * g i t (σ i t) (q i t)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * g i t (σ i t) (q i t) ≤
      ((∫ t in 0..T, ∑ i, B.φ i *
        (Φ i t + flowCost (H i) (Rmax i t) (σ' i t) (p' i t) (a' i t))) +
        (B.energy ρ + ∑ i, B.φ i * (H i * ‖p' i 0 - p i 0‖ ^ 2) / 2)) / k := by
  simpa only [norm_sq_root_smul (hH _)] using
    oneRun_damage_of_internal (α := fun i t => √(H i) • p i t) (b := fun i t => √(H i) • a i t)
      (α' := fun i t => √(H i) • p' i t) (b' := fun i t => √(H i) • a' i t) hT hk h.toIsRun
      (fun i => (h.contp i).fun_const_smul _) (fun i t ht => (h.ratep i t ht).fun_const_smul _)
      h'.toIsRun (fun i => (h'.contp i).fun_const_smul _)
      (fun i t ht => (h'.ratep i t ht).fun_const_smul _) hM
      (fun i t ht => (h.flows i t ht).work_le (hH i) ((h'.flows i t ht).below.trans (hR i t ht).1))
      (fun i t ht => (h'.flows i t ht).work_le (hH i) ((h.flows i t ht).below.trans (hR i t ht).2))
      hρ hΦ hint hg

/-- **P7 (the same for a displacement).** The trial of `P6` carries the extra load `k • P`. The
displacement `P` of the metal at the end is at most that of the trial, less the elastic part of the
extra load, plus the gap and the cost of the flow over `k`, plus what the two starts cost. -/
theorem oneRun_bounds_of_yielding {P : U →ₗ[ℝ] ℝ} {σP : ι → V} {uP : U} (hT : 0 ≤ T) (hk : 0 < k)
    (hP : B.Balances σP P) (hPc : ∀ i, B.S i (σP i) = B.Y i uP)
    (hH : ∀ i, 0 ≤ H i) (hR : ∀ i, ∀ t ∈ Ioo 0 T, R i t ∈ Icc (Rmin i t) (Rmax i t))
    (h : B.IsMetalRun D H R Q m T u σ c q p a) (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i t)
    (h' : B.IsTrialRun D H Rmin (fun t => Q t + k • P) m T u' σ' c' q' p' a')
    (hρ : B.IsResidual ρ fun i => c' i 0 - c i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T, GapLE (M i t) (σ' i t) (q' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i *
      (Φ i t + flowCost (H i) (Rmax i t) (σ' i t) (p' i t) (a' i t))) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * P uP + (∫ t in 0..T, ∑ i, B.φ i *
        (Φ i t + flowCost (H i) (Rmax i t) (σ' i t) (p' i t) (a' i t))) / k +
      ((B.energy ρ + ∑ i, B.φ i * (H i * ‖p' i 0 - p i 0‖ ^ 2) / 2) / k -
        ∑ i, B.φ i * ⟪σP i, c' i 0 - c i 0⟫_ℝ) := by
  simpa only [norm_sq_root_smul (hH _)] using
    oneRun_bounds_of_internal (α := fun i t => √(H i) • p i t) (b := fun i t => √(H i) • a i t)
      (α' := fun i t => √(H i) • p' i t) (b' := fun i t => √(H i) • a' i t) hT hk hP hPc h.toIsRun
      (fun i => (h.contp i).fun_const_smul _) (fun i t ht => (h.ratep i t ht).fun_const_smul _)
      h'.toIsRun (fun i => (h'.contp i).fun_const_smul _)
      (fun i t ht => (h'.ratep i t ht).fun_const_smul _) hM
      (fun i t ht => (h.flows i t ht).work_le (hH i) ((h'.flows i t ht).below.trans (hR i t ht).1))
      (fun i t ht => (h'.flows i t ht).work_le (hH i) ((h.flows i t ht).below.trans (hR i t ht).2))
      hρ hΦ hint

/-- **Q5 (any balanced stress bounds the harm of a metal that creeps and yields).** The load `P` and
the temperatures are steady. The metal creeps in the band `N`, which does not change with time, and
yields and hardens. `σ₀` is any stress that balances the load and stays within the yield surface of
the metal before it hardened. `Γ` bounds its gap at the creep rate zero, with the harm. Then the
harm is at most `T` times the sum of `Γ`, plus the energy of the stress `σ 0 - σ₀` and that of the
hardening at the start, over `k`. -/
theorem Solid.IsMetalRun.harm_le_of_balanced {P : U →ₗ[ℝ] ℝ} {e σ₀ : ι → V} {N : ι → Set (V × V)}
    {g : ι → V → V → ℝ} {Γ : ι → ℝ} (hT : 0 < T) (hk : 0 < k) (hH : ∀ i, 0 ≤ H i)
    (h : B.IsMetalRun D H R (fun _ => P) (fun i _ => e i) T u σ c q p a) (hσ₀ : B.Balances σ₀ P)
    (hbelow : ∀ i, ∀ t ∈ Ioo 0 T, ‖D (σ₀ i)‖ ≤ R i t)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ N i)
    (hΦ : ∀ i, HarmGapLE (N i) (fun x y => k * g i x y) (σ₀ i) 0 (Γ i))
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * g i (σ i t) (q i t)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * g i (σ i t) (q i t) ≤ (T * (∑ i, B.φ i * Γ i) +
      ((B.energy fun i => σ i 0 - σ₀ i) + ∑ i, B.φ i * (H i * ‖p i 0‖ ^ 2) / 2)) / k := by
  have hn : ∀ i, ‖√(H i) • p i 0‖ ^ 2 = H i * ‖p i 0‖ ^ 2 := fun i => by
    simpa using norm_sq_root_smul (hH i) 0 (p i 0)
  simpa only [hn] using Part7.harm_le_of_balanced (α := fun i t => √(H i) • p i t)
    (b := fun i t => √(H i) • a i t) hT hk h.toIsRun (fun i => (h.contp i).fun_const_smul _)
    (fun i t ht => (h.ratep i t ht).fun_const_smul _) hM
    (fun i t ht => by
      simpa [inner_neg_left] using
        (h.flows i t ht).work_le (hH i) (p' := 0) (by simpa using hbelow i t ht)) hσ₀ hΦ hg

/-- **Q9 (a metal that creeps faster).** Under a steady load and steady temperatures, the history of
a metal that creeps and yields, read at the time `l t`, is a history of the metal that creeps `l`
times as fast at every stress and yields in the same way. -/
theorem Solid.IsMetalRun.faster {P : U →ₗ[ℝ] ℝ} {e : ι → V} {r₀ : ι → ℝ} {l : ℝ} (hl : 0 < l)
    (h : B.IsMetalRun D H (fun i _ => r₀ i) (fun _ => P) (fun i _ => e i) (l * T) u σ c q p a) :
    B.IsMetalRun D H (fun i _ => r₀ i) (fun _ => P) (fun i _ => e i) T (fun t => u (l * t))
      (fun i t => σ i (l * t)) (fun i t => c i (l * t)) (fun i t => l • q i (l * t))
      (fun i t => p i (l * t)) fun i t => l • a i (l * t) := by
  have h1 := h.toIsRun.faster hl
  simp only [smul_add] at h1
  have hI : ∀ t ∈ Icc 0 T, l * t ∈ Icc 0 (l * T) := fun t ht =>
    ⟨mul_nonneg hl.le ht.1, mul_le_mul_of_nonneg_left ht.2 hl.le⟩
  have hO : ∀ t ∈ Ioo 0 T, l * t ∈ Ioo 0 (l * T) := fun t ht =>
    ⟨mul_pos hl ht.1, mul_lt_mul_of_pos_left ht.2 hl⟩
  refine { h1 with
    contp := fun i => (h.contp i).comp (by fun_prop) hI
    ratep := fun i t ht => ?_
    flows := fun i t ht => (h.flows i _ (hO t ht)).smul hl }
  have h2 : HasDerivWithinAt (fun z => l * z) l (Ioi t) t := by
    simpa using ((hasDerivAt_id t).const_mul l).hasDerivWithinAt
  exact (h.ratep i _ (hO t ht)).scomp t h2 fun z hz => mul_lt_mul_of_pos_left hz hl

/-- **R4 (a metal that creeps and yields has no more than one history).** Two histories of one
structure under the same loads and temperatures and from the same start have the same stress at
every instant, if the metal has the same creep law, in which more stress never means less creep, and
the same yield stress and hardening. Where it hardens they also have the same strains. -/
theorem Solid.IsMetalRun.unique [CompleteSpace V] {f : ι → ℝ → V → V}
    (hf : ∀ i, ∀ t ∈ Ioo 0 T, ∀ x y, 0 ≤ ⟪f i t x - f i t y, x - y⟫_ℝ) (hH : ∀ i, 0 ≤ H i)
    (h : B.IsMetalRun D H R Q m T u σ c (fun i t => f i t (σ i t)) p a)
    (h' : B.IsMetalRun D H R Q m T u' σ' c' (fun i t => f i t (σ' i t)) p' a')
    (hc : ∀ i, c' i 0 = c i 0) (hp : ∀ i, p' i 0 = p i 0) :
    ∀ t ∈ Icc 0 T, ∀ i, σ' i t = σ i t ∧ (0 < H i → p' i t = p i t ∧ c' i t = c i t) := by
  have h1 := h.toIsRun.withInternal (α := fun i t => √(H i) • p i t)
    (b := fun i t => √(H i) • a i t) (fun i => (h.contp i).fun_const_smul _)
    (fun i t ht => (h.ratep i t ht).fun_const_smul _) 0 0
  have h2 := h'.toIsRun.withInternal (α := fun i t => √(H i) • p' i t)
    (b := fun i t => √(H i) • a' i t) (fun i => (h'.contp i).fun_const_smul _)
    (fun i t ht => (h'.ratep i t ht).fun_const_smul _) 0 0
  have h3 := h1.stress_unique h2 (fun i => by simp only [hc, hp]) fun i t ht => by
    have h4 := (h.flows i t ht).work_le (hH i) (h'.flows i t ht).below
    have h5 := (h'.flows i t ht).work_le (hH i) (h.flows i t ht).below
    have h6 := hf i t ht (σ' i t) (σ i t)
    have h7 := gap_of_internal (Φ := 0) (h := 0) (r := f i t (σ i t)) (r' := f i t (σ' i t)) (by
      rw [real_inner_comm, ← neg_sub (f i t (σ i t)), inner_neg_right] at h6
      linarith) h4 h5
    simpa using h7
  have h4 : ∀ t ∈ Icc 0 T, ∀ i, σ' i t = σ i t := fun t ht i =>
    congrArg WithLp.fst (h3 t ht i)
  have h5 : ∀ i, 0 < H i → ∀ t ∈ Icc 0 T, p' i t = p i t := fun i hi t ht => by
    have h6 : -(√(H i) • p' i t) = -(√(H i) • p i t) := congrArg WithLp.snd (h3 t ht i)
    exact smul_right_injective V (Real.sqrt_pos.2 hi).ne' (neg_injective h6)
  refine fun t ht i => ⟨h4 t ht i, fun hi => ⟨h5 i hi t ht, ?_⟩⟩
  have h6 := eq_of_same_rate (r := fun t => f i t (σ i t)) ((h.cont i).sub (h.contp i))
    ((h'.cont i).sub (h'.contp i))
    (fun t ht => ((h.rate i t ht).sub (h.ratep i t ht)).congr_deriv (add_sub_cancel_right _ _))
    (fun t ht => ((h'.rate i t ht).sub (h'.ratep i t ht)).congr_deriv (by
      rw [h4 t (Ioo_subset_Icc_self ht) i, add_sub_cancel_right])) (by simp [hc, hp]) t ht
  simpa [h5 i hi t ht] using h6

end finite

/-! ## A body without a mesh -/

section body
variable {X U V : Type*} [MeasurableSpace X] {μ : Measure X} [AddCommGroup U] [Module ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : Body X U V μ} {D : V → V}

/-- A field of hardening moduli: it can be measured, and no modulus is negative or above `Hmax`. -/
structure IsModulus (μ : Measure X) (H : X → ℝ) (Hmax : ℝ) : Prop where
  meas : AEStronglyMeasurable H μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ H x
  le : ∀ᵐ x ∂μ, H x ≤ Hmax

variable {H : X → ℝ} {Hmax : ℝ}

theorem IsModulus.memLp (h : IsModulus μ H Hmax) : MemLp (fun x => √(H x)) ∞ μ := by
  refine memLp_top_of_bound (Real.continuous_sqrt.comp_aestronglyMeasurable h.meas) (√Hmax) ?_
  filter_upwards [h.le] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hx

/-- The field `x ↦ √(H x) • f x`, whose square is twice the energy of hardening. -/
noncomputable def IsModulus.root (h : IsModulus μ H Hmax) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).holderL μ ∞ 2 2 h.memLp.toLp

theorem IsModulus.coeFn_root (h : IsModulus μ H Hmax) (f : Lp V 2 μ) :
    h.root f =ᵐ[μ] fun x => √(H x) • f x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).coeFn_holder (r := 2)
    h.memLp.toLp f, h.memLp.coeFn_toLp] with x h1 h2
  change ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).holder 2 h.memLp.toLp f) x = _
  rw [h1, h2]
  rfl

theorem IsModulus.norm_sq_root (h : IsModulus μ H Hmax) (f : Lp V 2 μ) :
    ‖h.root f‖ ^ 2 = ∫ x, H x * ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_root f, h.nonneg] with x h1 h2
  rw [h1, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h2]

/-- **A run of a body whose metal creeps at the rate `q` and flows plastically at the rate `a`.**
The conditions on the flow hold at almost every point. -/
structure Body.IsMetalRun (A : Body X U V μ) (D : V → V) (H : X → ℝ) (R : X → ℝ → ℝ)
    (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ℝ → Lp V 2 μ) (T : ℝ) (u : ℝ → U) (σ c q p a : ℝ → Lp V 2 μ) : Prop
    extends A.IsRun Q m T u σ c fun t => q t + a t where
  contp : ContinuousOn p (Icc 0 T)
  ratep : ∀ t ∈ Ioo 0 T, HasDerivWithinAt p (a t) (Ioi t) t
  flows : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, FlowsAt D (H x) (R x t) (σ t x) (p t x) (a t x)

/-- **A trial run of a body** with creep at any rate `q` and plastic flow at any rate `a` that keeps
the stress less the back stress within `R`. -/
structure Body.IsTrialRun (A : Body X U V μ) (D : V → V) (H : X → ℝ) (R : X → ℝ → ℝ)
    (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ℝ → Lp V 2 μ) (T : ℝ) (u : ℝ → U) (σ c q p a : ℝ → Lp V 2 μ) : Prop
    extends A.IsRun Q m T u σ c fun t => q t + a t where
  contp : ContinuousOn p (Icc 0 T)
  ratep : ∀ t ∈ Ioo 0 T, HasDerivWithinAt p (a t) (Ioi t) t
  flows : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, TrialFlowsAt D (H x) (R x t) (σ t x) (p t x) (a t x)

variable {R Rmin Rmax : X → ℝ → ℝ} {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ℝ → Lp V 2 μ} {T k : ℝ} {u u' : ℝ → U}
  {σ c q p a σ' c' q' p' a' : ℝ → Lp V 2 μ} {M : X → ℝ → Set (V × V)} {Φ : ℝ → X → ℝ}
  {ρ : Lp V 2 μ}

/-- The flow of the metal, as `P1` and `P5` ask for it. -/
theorem Body.IsMetalRun.work_le (h : A.IsMetalRun D H R Q m T u σ c q p a)
    (hH : IsModulus μ H Hmax) {x' y' : Lp V 2 μ} {t : ℝ} (ht : t ∈ Ioo 0 T)
    (h' : ∀ᵐ x ∂μ, ‖D (x' x - H x • y' x)‖ ≤ R x t) :
    ∀ᵐ x ∂μ, ⟪(x' - σ t) x, a t x⟫_ℝ - ⟪(hH.root y' - hH.root (p t)) x, hH.root (a t) x⟫_ℝ ≤ 0 := by
  filter_upwards [h.flows t ht, h', hH.nonneg, Lp.coeFn_sub x' (σ t),
    Lp.coeFn_sub (hH.root y') (hH.root (p t)), hH.coeFn_root y', hH.coeFn_root (p t),
    hH.coeFn_root (a t)] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h4, h5, Pi.sub_apply, Pi.sub_apply, h6, h7, h8]
  exact h1.work_le h3 h2

/-- The flow of the trial, as `P1` and `P5` ask for it. -/
theorem Body.IsTrialRun.work_le (h : A.IsTrialRun D H Rmin Q m T u σ' c' q' p' a')
    (hH : IsModulus μ H Hmax) {x' y' : Lp V 2 μ} {t : ℝ} (ht : t ∈ Ioo 0 T)
    (h' : ∀ᵐ x ∂μ, ‖D (x' x - H x • y' x)‖ ≤ Rmax x t) :
    ∀ᵐ x ∂μ, ⟪(x' - σ' t) x, a' t x⟫_ℝ - ⟪(hH.root y' - hH.root (p' t)) x, hH.root (a' t) x⟫_ℝ ≤
      flowCost (H x) (Rmax x t) (σ' t x) (p' t x) (a' t x) := by
  filter_upwards [h.flows t ht, h', hH.nonneg, Lp.coeFn_sub x' (σ' t),
    Lp.coeFn_sub (hH.root y') (hH.root (p' t)), hH.coeFn_root y', hH.coeFn_root (p' t),
    hH.coeFn_root (a' t)] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h4, h5, Pi.sub_apply, Pi.sub_apply, h6, h7, h8]
  exact h1.work_le h3 h2

theorem IsModulus.contRoot (hH : IsModulus μ H Hmax) (h : ContinuousOn p (Icc 0 T)) :
    ContinuousOn (fun t => hH.root (p t)) (Icc 0 T) := hH.root.continuous.comp_continuousOn h

theorem IsModulus.rateRoot (hH : IsModulus μ H Hmax) {t : ℝ}
    (h : HasDerivWithinAt p (a t) (Ioi t) t) :
    HasDerivWithinAt (fun t => hH.root (p t)) (hH.root (a t)) (Ioi t) t :=
  hH.root.hasFDerivAt.comp_hasDerivWithinAt t h

theorem IsModulus.energy_eq (hH : IsModulus μ H Hmax) (y y' : Lp V 2 μ) :
    ‖hH.root y' - hH.root y‖ ^ 2 = ∫ x, H x * ‖(y' - y) x‖ ^ 2 ∂μ := by
  rw [← map_sub, hH.norm_sq_root]

/-- **P8 (one run bounds the displacements of a body that creeps and yields).** The statement of
`P7` without a mesh: integrals over the body take the place of the sums. -/
theorem Body.oneRun_bounds_of_yielding {P : U →ₗ[ℝ] ℝ} {σP : Lp V 2 μ} {uP : U} (hT : 0 ≤ T)
    (hk : 0 < k) (hP : A.Balances σP P) (hPc : ∀ᵐ x ∂μ, A.S x (σP x) = A.strain uP x)
    (hH : IsModulus μ H Hmax)
    (hR : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, R x t ∈ Icc (Rmin x t) (Rmax x t))
    (h : A.IsMetalRun D H R Q m T u σ c q p a)
    (hM : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (σ t x, q t x) ∈ M x t)
    (h' : A.IsTrialRun D H Rmin (fun t => Q t + k • P) m T u' σ' c' q' p' a')
    (hρ : A.IsResidual ρ (c' 0 - c 0))
    (hΦ : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, GapLE (M x t) (σ' t x) (q' t x) (Φ t x))
    (hint : ∀ t ∈ Ioo 0 T, Integrable (Φ t) μ)
    (hz : ∀ t ∈ Ioo 0 T,
      Integrable (fun x => flowCost (H x) (Rmax x t) (σ' t x) (p' t x) (a' t x)) μ)
    (hint' : IntegrableOn (fun t => ∫ x, Φ t x ∂μ +
      ∫ x, flowCost (H x) (Rmax x t) (σ' t x) (p' t x) (a' t x) ∂μ) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * P uP + (∫ t in 0..T, (∫ x, Φ t x ∂μ +
        ∫ x, flowCost (H x) (Rmax x t) (σ' t x) (p' t x) (a' t x) ∂μ)) / k +
      ((A.energy ρ + (∫ x, H x * ‖(p' 0 - p 0) x‖ ^ 2 ∂μ) / 2) / k -
        ∫ x, ⟪σP x, (c' 0 - c 0) x⟫_ℝ ∂μ) := by
  have hPc' : A.compliance σP = A.strain uP := by
    refine Lp.ext ?_
    filter_upwards [hPc, A.coeFn_compliance σP] with x h1 h2
    rw [h2, h1]
  have h1 := Part7.oneRun_bounds_of_internal (B := A.toSolid) (M := fun _ t => {(σ t, q t)})
    (Φ := fun _ t => ∫ x, Φ t x ∂μ)
    (z := fun _ t => ∫ x, flowCost (H x) (Rmax x t) (σ' t x) (p' t x) (a' t x) ∂μ)
    (α := fun _ t => hH.root (p t)) (b := fun _ t => hH.root (a t))
    (α' := fun _ t => hH.root (p' t)) (b' := fun _ t => hH.root (a' t)) hT hk
    (balances_iff.2 hP) (fun _ => hPc') h.toIsRun.toSolid (fun _ => hH.contRoot h.contp)
    (fun _ t ht => hH.rateRoot (h.ratep t ht)) h'.toIsRun.toSolid
    (fun _ => hH.contRoot h'.contp) (fun _ t ht => hH.rateRoot (h'.ratep t ht))
    (fun _ _ _ => rfl)
    (fun _ t ht => by
      simpa using inner_sub_inner_le (integrable_zero X ℝ μ) (h.work_le hH ht (by
        filter_upwards [h'.flows t ht, hR t ht] with x h2 h3 using h2.below.trans h3.1)))
    (fun _ t ht => inner_sub_inner_le (hz t ht) (h'.work_le hH ht (by
        filter_upwards [h.flows t ht, hR t ht] with x h2 h3 using h2.below.trans h3.2)))
    hρ.toSolid
    (fun _ t ht y hy => by
      rw [mem_singleton_iff.1 hy]
      have h2 := inner_add_le (integrable_zero X ℝ μ) (hint t ht) (σ := σ t) (σ' := σ' t)
        (r := q t) (r' := q' t) (by
          filter_upwards [hM t ht, hΦ t ht] with x h3 h4
          simpa using h4 _ h3)
      simpa using h2) (by simpa [toSolid] using hint')
  simp only [hH.energy_eq] at h1
  rw [energy_eq] at h1
  simpa [toSolid, L2.inner_def] using h1

/-- The order of the two integrals of a damage may be changed. -/
theorem integral_weight_mul [SFinite μ] {w : X → ℝ} {f : X → ℝ → ℝ} (hT : 0 ≤ T)
    (hf : Integrable (Function.uncurry fun t x => w x * f x t)
      ((volume.restrict (Ioc 0 T)).prod μ)) :
    ∫ x, w x * (∫ t in 0..T, f x t) ∂μ = ∫ t in 0..T, ∫ x, w x * f x t ∂μ := by
  simp only [intervalIntegral.integral_of_le hT, ← integral_const_mul]
  exact (integral_integral_swap hf).symm

/-- **P9 (one run bounds the weak form of the damage of a body that creeps and yields).** At the
point `x` the creep damage by ductility exhaustion is `ω x = ∫ s ‖q‖ / δ dt`. Its integral with any
weight `w ≥ 0` is at most the integral of the gap and of what the plastic flow of the trial costs,
plus the energy between the two starts, over `k`. The metal creeps in the band `M`, yields at a
value between `Rmin` and `Rmax` with the hardening moduli `H`, and has a ductility nowhere below
`δmin`. Loads and thermal strains may change in any way, and the metal may start with any strains
and any residual stress. -/
theorem Body.weakDamage_le_of_yielding [SFinite μ] {s : ℝ} {δ : X → ℝ → ℝ} {δmin w : X → ℝ}
    (hT : 0 ≤ T) (hk : 0 < k) (hs : 0 ≤ s) (hw : ∀ x, 0 ≤ w x) (hδ : ∀ x, 0 < δmin x)
    (hmin : ∀ x, ∀ t ∈ Ioo 0 T, δmin x ≤ δ x t) (hH : IsModulus μ H Hmax)
    (hR : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, R x t ∈ Icc (Rmin x t) (Rmax x t))
    (h : A.IsMetalRun D H R Q m T u σ c q p a)
    (hM : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (σ t x, q t x) ∈ M x t)
    (h' : A.IsTrialRun D H Rmin Q m T u' σ' c' q' p' a') (hρ : A.IsResidual ρ (c' 0 - c 0))
    (hΦ : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, HarmGapLE (M x t)
      (fun _ y => k * (w x * (s * ‖y‖ / δmin x))) (σ' t x) (q' t x) (Φ t x))
    (hint : ∀ t ∈ Ioo 0 T, Integrable (Φ t) μ)
    (hz : ∀ t ∈ Ioo 0 T,
      Integrable (fun x => flowCost (H x) (Rmax x t) (σ' t x) (p' t x) (a' t x)) μ)
    (hint' : IntegrableOn (fun t => ∫ x, Φ t x ∂μ +
      ∫ x, flowCost (H x) (Rmax x t) (σ' t x) (p' t x) (a' t x) ∂μ) (Icc 0 T))
    (hg : ∀ t ∈ Ioo 0 T, Integrable (fun x => w x * (s * ‖q t x‖ / δ x t)) μ)
    (hg' : Integrable (Function.uncurry fun t x => w x * (s * ‖q t x‖ / δ x t))
      ((volume.restrict (Ioc 0 T)).prod μ)) :
    ∫ x, w x * (∫ t in 0..T, s * ‖q t x‖ / δ x t) ∂μ ≤
      ((∫ t in 0..T, (∫ x, Φ t x ∂μ +
        ∫ x, flowCost (H x) (Rmax x t) (σ' t x) (p' t x) (a' t x) ∂μ)) +
        (A.energy ρ + (∫ x, H x * ‖(p' 0 - p 0) x‖ ^ 2 ∂μ) / 2)) / k := by
  rw [integral_weight_mul hT hg', ← hH.energy_eq]
  refine Body.oneRun_damage_of_internal (g := fun x t _ y => w x * (s * ‖y‖ / δ x t))
    (α := fun t => hH.root (p t)) (b := fun t => hH.root (a t))
    (α' := fun t => hH.root (p' t)) (b' := fun t => hH.root (a' t)) hT hk h.toIsRun
    (hH.contRoot h.contp) (fun t ht => hH.rateRoot (h.ratep t ht)) h'.toIsRun
    (hH.contRoot h'.contp) (fun t ht => hH.rateRoot (h'.ratep t ht)) hM
    (fun t ht => h.work_le hH ht (by
      filter_upwards [h'.flows t ht, hR t ht] with x h2 h3 using h2.below.trans h3.1))
    (fun t ht => h'.work_le hH ht (by
      filter_upwards [h.flows t ht, hR t ht] with x h2 h3 using h2.below.trans h3.2))
    hρ (fun t ht => ?_) hint hz hint' hg ?_
  · filter_upwards [hΦ t ht] with x hx y hy
    have h2 : s * ‖y.2‖ / δ x t ≤ s * ‖y.2‖ / δmin x :=
      div_le_div_of_nonneg_left (mul_nonneg hs (norm_nonneg _)) (hδ x) (hmin x t ht)
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hw x)) hk.le
    exact (add_le_add_right h3 _).trans (hx y hy)
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg'.integral_prod_left

/-! ## Steady loads and locked-in stresses -/

/-- **The harm under a steady load, in a body.** `Q1` for a body whose metal creeps and yields. -/
theorem Body.harm_le_of_balanced {P : U →ₗ[ℝ] ℝ} {e σ₀ : Lp V 2 μ} {N : X → Set (V × V)}
    {g : X → V → V → ℝ} {Γ : X → ℝ} (hT : 0 < T) (hk : 0 < k) (hH : IsModulus μ H Hmax)
    (h : A.IsMetalRun D H R (fun _ => P) (fun _ => e) T u σ c q p a) (hσ₀ : A.Balances σ₀ P)
    (hbelow : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, ‖D (σ₀ x)‖ ≤ R x t)
    (hM : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (σ t x, q t x) ∈ N x)
    (hΦ : ∀ᵐ x ∂μ, HarmGapLE (N x) (fun y z => k * g x y z) (σ₀ x) 0 (Γ x)) (hint : Integrable Γ μ)
    (hg : ∀ t ∈ Ioo 0 T, Integrable (fun x => g x (σ t x) (q t x)) μ)
    (hg' : IntegrableOn (fun t => ∫ x, g x (σ t x) (q t x) ∂μ) (Icc 0 T)) :
    ∫ t in 0..T, ∫ x, g x (σ t x) (q t x) ∂μ ≤ (T * (∫ x, Γ x ∂μ) +
      (A.energy (σ 0 - σ₀) + (∫ x, H x * ‖p 0 x‖ ^ 2 ∂μ) / 2)) / k := by
  have h1 := Part7.harm_le_of_balanced (B := A.toSolid)
    (M := fun _ => {y | ∃ t ∈ Ioo 0 T, y = (σ t, q t)})
    (g := fun _ y z => ∫ x, g x (y x) (z x) ∂μ) (Φ := fun _ => ∫ x, Γ x ∂μ)
    (α := fun _ t => hH.root (p t)) (b := fun _ t => hH.root (a t)) (σ' := fun _ => σ₀) hT hk
    h.toIsRun.toSolid (fun _ => hH.contRoot h.contp) (fun _ t ht => hH.rateRoot (h.ratep t ht))
    (fun _ t ht => ⟨t, ht, rfl⟩) (fun _ t ht => ?_) (balances_iff.2 hσ₀) (fun _ y hy => ?_)
    (by simpa [toSolid] using hg')
  · rw [← hH.norm_sq_root, ← energy_eq]
    simpa [toSolid] using h1
  · have h2 := inner_sub_inner_le (integrable_zero X ℝ μ)
      (h.work_le hH ht (x' := σ₀) (y' := 0) (by
        filter_upwards [hbelow t ht, Lp.coeFn_zero V 2 μ] with x h3 h4
        rwa [h4, Pi.zero_apply, smul_zero, sub_zero]))
    simpa [inner_neg_left] using h2
  · obtain ⟨t, ht, rfl⟩ := hy
    beta_reduce
    rw [← integral_const_mul]
    refine inner_add_le ((hg t ht).const_mul k) hint ?_
    filter_upwards [hM t ht, hΦ, Lp.coeFn_zero V 2 μ] with x h3 h4 h5
    rw [h5]
    exact h4 _ h3

/-- **Q6 (any balanced stress bounds the damage under a steady load, in a body).** The load `P` and
the temperatures are steady. The metal creeps in the band `N`, which does not change with time, and
yields and hardens. `σ₀` is any stress that balances the load and stays within the yield surface of
the metal before it hardened. `Γ` bounds its gap at the creep rate zero, with the harm. Then the
creep damage with the weight `w` is at most `T` times the integral of `Γ`, plus the energy of the
stress `σ 0 - σ₀` and that of the hardening at the start, over `k`. -/
theorem Body.weakDamage_le_of_balanced [SFinite μ] {P : U →ₗ[ℝ] ℝ} {e σ₀ : Lp V 2 μ}
    {N : X → Set (V × V)} {Γ : X → ℝ} {s : ℝ} {δmin w : X → ℝ} (hT : 0 < T) (hk : 0 < k)
    (hH : IsModulus μ H Hmax) (h : A.IsMetalRun D H R (fun _ => P) (fun _ => e) T u σ c q p a)
    (hσ₀ : A.Balances σ₀ P) (hbelow : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, ‖D (σ₀ x)‖ ≤ R x t)
    (hM : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, (σ t x, q t x) ∈ N x)
    (hΦ : ∀ᵐ x ∂μ, HarmGapLE (N x) (fun _ y => k * (w x * (s * ‖y‖ / δmin x))) (σ₀ x) 0 (Γ x))
    (hint : Integrable Γ μ)
    (hg : ∀ t ∈ Ioo 0 T, Integrable (fun x => w x * (s * ‖q t x‖ / δmin x)) μ)
    (hg' : Integrable (Function.uncurry fun t x => w x * (s * ‖q t x‖ / δmin x))
      ((volume.restrict (Ioc 0 T)).prod μ)) :
    ∫ x, w x * (∫ t in 0..T, s * ‖q t x‖ / δmin x) ∂μ ≤ (T * (∫ x, Γ x ∂μ) +
      (A.energy (σ 0 - σ₀) + (∫ x, H x * ‖p 0 x‖ ^ 2 ∂μ) / 2)) / k := by
  rw [integral_weight_mul hT.le hg']
  refine Body.harm_le_of_balanced (g := fun x _ y => w x * (s * ‖y‖ / δmin x)) hT hk hH h hσ₀
    hbelow hM hΦ hint hg ?_
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact hg'.integral_prod_left

/-- **Q7 (a locked-in stress does no more creep work than it stores, in a body).** No load acts and
the temperatures are steady. Whatever the creep law is, from point to point and in time, the work
of the stress on the creep is at most the elastic energy at the start and that of the hardening. -/
theorem Body.creepWork_le_of_lockedIn {e : Lp V 2 μ} (hT : 0 < T) (hH : IsModulus μ H Hmax)
    (h : A.IsMetalRun D H R (fun _ => 0) (fun _ => e) T u σ c q p a)
    (hg' : IntegrableOn (fun t => ∫ x, ⟪σ t x, q t x⟫_ℝ ∂μ) (Icc 0 T)) :
    ∫ t in 0..T, ∫ x, ⟪σ t x, q t x⟫_ℝ ∂μ ≤
      A.energy (σ 0) + (∫ x, H x * ‖p 0 x‖ ^ 2 ∂μ) / 2 := by
  have h1 := Part7.creepWork_le_of_lockedIn (B := A.toSolid) (α := fun _ t => hH.root (p t))
    (b := fun _ t => hH.root (a t)) hT h.toIsRun.toSolid (fun _ => hH.contRoot h.contp)
    (fun _ t ht => hH.rateRoot (h.ratep t ht)) (fun _ t ht => ?_)
    (by simpa [toSolid, L2.inner_def] using hg')
  · rw [← hH.norm_sq_root, ← energy_eq]
    simpa [toSolid, L2.inner_def] using h1
  · rw [L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [h.flows t ht, hH.nonneg, hH.coeFn_root (p t), hH.coeFn_root (a t)]
      with x h2 h3 h4 h5
    rw [h4, h5]
    exact h2.stored_le h3

/-- **Q8 (the creep strain that a locked-in stress can do, in a body).** As in `Q7`. The creep rate
has the direction of the part `D` of the stress. Its size is at most `f` of the size of that part,
where `f` does not decrease. The sizes `s ‖q‖` and `‖D σ‖ / s` are those of von Mises if `s` is
`√(2/3)`, and those of a bar if `s` is 1. Then for every stress `S > 0` the mean creep strain of a
region `Z` is at most the energy at the start over `S` and the volume of the region, plus the creep
in the time `T` at the stress `S`. -/
theorem Body.creepStrain_le_of_lockedIn [SFinite μ] {e : Lp V 2 μ} {f : ℝ → ℝ} {s S : ℝ}
    {Z : Set X} (hT : 0 < T) (hs : 0 < s) (hS : 0 < S) (hf : MonotoneOn f (Ici 0))
    (hf0 : 0 ≤ f S) (hH : IsModulus μ H Hmax) (hZ0 : 0 < μ.real Z) (hZ1 : μ Z ≠ ∞)
    (h : A.IsMetalRun D H R (fun _ => 0) (fun _ => e) T u σ c q p a)
    (hq : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ,
      ⟪σ t x, q t x⟫_ℝ = ‖D (σ t x)‖ * ‖q t x‖ ∧ s * ‖q t x‖ ≤ f (‖D (σ t x)‖ / s))
    (hg : ∀ t ∈ Ioo 0 T, Integrable (fun x => s * ‖q t x‖) (μ.restrict Z))
    (hg' : Integrable (Function.uncurry fun t x => s * ‖q t x‖)
      ((volume.restrict (Ioc 0 T)).prod (μ.restrict Z)))
    (hw : IntegrableOn (fun t => ∫ x, ⟪σ t x, q t x⟫_ℝ ∂μ) (Icc 0 T)) :
    (∫ x in Z, (∫ t in 0..T, s * ‖q t x‖) ∂μ) / μ.real Z ≤
      (A.energy (σ 0) + (∫ x, H x * ‖p 0 x‖ ^ 2 ∂μ) / 2) / (S * μ.real Z) + T * f S := by
  have h1 := Body.creepWork_le_of_lockedIn hT hH h hw
  have h2 : ∀ t ∈ Ioo 0 T, S * ∫ x in Z, s * ‖q t x‖ ∂μ ≤
      ∫ x, ⟪σ t x, q t x⟫_ℝ ∂μ + S * f S * μ.real Z := fun t ht => by
    have h3 : ∀ᵐ x ∂μ, 0 ≤ ⟪σ t x, q t x⟫_ℝ := by
      filter_upwards [hq t ht] with x h4
      rw [h4.1]
      positivity
    have h5 := setIntegral_le_integral (s := Z) (L2.integrable_inner (σ t) (q t)) h3
    have h6 : ∫ x in Z, S * (s * ‖q t x‖) ∂μ ≤ ∫ x in Z, (⟪σ t x, q t x⟫_ℝ + S * f S) ∂μ := by
      refine integral_mono_ae ((hg t ht).const_mul S)
        ((L2.integrable_inner (σ t) (q t)).integrableOn.add (integrableOn_const hZ1)) ?_
      filter_upwards [ae_restrict_of_ae (hq t ht)] with x h7
      change S * (s * ‖q t x‖) ≤ ⟪σ t x, q t x⟫_ℝ + S * f S
      have h10 : 0 ≤ ‖D (σ t x)‖ / s := by positivity
      rcases le_total S (‖D (σ t x)‖ / s) with h8 | h8
      · have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ s * ‖q t x‖)
        have h11 : ‖D (σ t x)‖ / s * (s * ‖q t x‖) = ⟪σ t x, q t x⟫_ℝ := by
          rw [h7.1]
          field_simp
        linarith [mul_nonneg hS.le hf0]
      · have h9 := h7.2.trans (hf h10 hS.le h8)
        have h11 := mul_le_mul_of_nonneg_left h9 hS.le
        have h12 : 0 ≤ ⟪σ t x, q t x⟫_ℝ := by rw [h7.1]; positivity
        linarith
    rw [integral_const_mul, integral_add (L2.integrable_inner (σ t) (q t)).restrict
      (integrableOn_const hZ1)] at h6
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h6
    linarith
  have h3 : ∫ x in Z, (∫ t in 0..T, s * ‖q t x‖) ∂μ =
      ∫ t in 0..T, ∫ x in Z, s * ‖q t x‖ ∂μ := by
    simp only [intervalIntegral.integral_of_le hT.le]
    exact (integral_integral_swap hg').symm
  have h4 : S * ∫ x in Z, (∫ t in 0..T, s * ‖q t x‖) ∂μ ≤
      (∫ t in 0..T, ∫ x, ⟪σ t x, q t x⟫_ℝ ∂μ) + T * (S * f S * μ.real Z) := by
    have h5 : IntervalIntegrable (fun t => ∫ x in Z, s * ‖q t x‖ ∂μ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hg'.integral_prod_left
    have h6 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hw
    have h7 := intervalIntegral.integral_mono_on_of_le_Ioo hT.le (h5.const_mul S)
      (h6.add intervalIntegrable_const) h2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h6
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h7
    rwa [h3]
  rw [div_add' _ _ _ (mul_pos hS hZ0).ne', div_le_div_iff₀ hZ0 (mul_pos hS hZ0)]
  have h5 := mul_le_mul_of_nonneg_right (h4.trans (add_le_add_left h1 _)) hZ0.le
  linarith

end body

end Part7
