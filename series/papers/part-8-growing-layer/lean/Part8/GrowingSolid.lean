module

public import Part7
public import Part8.Instant

/-!
# A body whose stiffness grows while it carries load

The body is a structure of points as in Part VII, but the stiffness of each point grows with time,
on any course and at any place. Stiffness that forms at some instant is free of stress when it
forms. So at each instant a change of stress strains the body elastically with the stiffness of that
instant, and the strain that is there already stays.

| Part | Content |
|---|---|
| W | what growth of the stiffness, the yield stress and the hardening does to the bounds of
Part VII, and to the creep of a layer |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set Filter Topology MeasureTheory Part7
open scoped InnerProductSpace

namespace Part8

variable {ι U V W : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **A structure whose stiffness grows.** Point `i` has the share `φ i` of the volume, the strain
`Y i u` under the displacements `u`, and at the time `t` the elastic compliance `S i t`. The energy
that a given stress stores never increases with time. Nothing else is asked of the course: it may
differ from point to point, and it may jump. -/
structure GrowingSolid (ι U V : Type*) [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  /-- The share of a point in the volume. -/
  φ : ι → ℝ
  /-- The elastic compliance of a point at a time. -/
  S : ι → ℝ → V →ₗ[ℝ] V
  /-- The strain of a point under given displacements. -/
  Y : ι → U →ₗ[ℝ] V
  /-- A positive lower bound of the compliance at a time. -/
  s : ι → ℝ → ℝ
  φ_pos : ∀ i, 0 < φ i
  s_pos : ∀ i t, 0 < s i t
  symm : ∀ i t x y, ⟪S i t x, y⟫_ℝ = ⟪x, S i t y⟫_ℝ
  coercive : ∀ i t x, s i t * ‖x‖ ^ 2 ≤ ⟪S i t x, x⟫_ℝ
  stiffens : ∀ i x, Antitone fun t => ⟪S i t x, x⟫_ℝ

/-- The structure of Part VII that has the stiffness of the instant `t` for all time. -/
def GrowingSolid.now (A : GrowingSolid ι U V) (t : ℝ) : Solid ι U V where
  φ := A.φ
  S i := A.S i t
  Y := A.Y
  s i := A.s i t
  φ_pos := A.φ_pos
  s_pos i := A.s_pos i t
  symm i := A.symm i t
  coercive i := A.coercive i t

/-- A structure of Part VII is one whose stiffness does not change. -/
def GrowingSolid.ofSolid (B : Solid ι U V) : GrowingSolid ι U V where
  φ := B.φ
  S i _ := B.S i
  Y := B.Y
  s i _ := B.s i
  φ_pos := B.φ_pos
  s_pos i _ := B.s_pos i
  symm i _ := B.symm i
  coercive i _ := B.coercive i
  stiffens _ _ := antitone_const

/-- **W22 (Hooke's law with a modulus that grows).** The modulus of elasticity grows with time and
Poisson's ratio stays the same. Then the elastic energy of a given stress never increases, in a bar,
in plane stress and in a solid. -/
theorem hooke_antitone {d : ℕ} {E : ℝ → ℝ} {ν : ℝ} (hE : ∀ t, 0 < E t) (hmono : Monotone E)
    (hν : -1 < ν) (hd : (d - 1 : ℝ) * ν < 1) (a : Tensor d) :
    Antitone fun t => ⟪Tensor.hooke (E t) ν a, a⟫_ℝ := fun t z htz => by
  have h1 : ∀ t, ⟪Tensor.hooke (E t) ν a, a⟫_ℝ = (E t)⁻¹ * ⟪Tensor.hooke 1 ν a, a⟫_ℝ := fun t => by
    simp only [Tensor.hooke_apply, inner_sub_left, real_inner_smul_left]
    ring
  obtain ⟨-, h2, h3⟩ := Tensor.hooke_symm_coercive (d := d) one_pos hν hd
  simp only [h1]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (hE t) (hmono htz))
    ((mul_nonneg h2.le (sq_nonneg _)).trans (h3 a))

/-- **A finite element model whose modulus grows.** It is the model `mesh` of Part VII with a
modulus `E i` of each integration point that grows on any course, and Poisson's ratio `ν i` that
stays. Every theorem on a `GrowingSolid` holds for it. -/
noncomputable def growingMesh {d : ℕ} (φ : ι → ℝ) (E : ι → ℝ → ℝ) (ν : ι → ℝ)
    (Y : ι → U →ₗ[ℝ] Tensor d) (hφ : ∀ i, 0 < φ i) (hE : ∀ i t, 0 < E i t)
    (hmono : ∀ i, Monotone (E i)) (hν : ∀ i, -1 < ν i) (hd : ∀ i, (d - 1 : ℝ) * ν i < 1) :
    GrowingSolid ι U (Tensor d) where
  φ := φ
  S i t := Tensor.hooke (E i t) (ν i)
  Y := Y
  s i t := min (1 + ν i) (1 - (d - 1) * ν i) / E i t
  φ_pos := hφ
  s_pos i t := (Tensor.hooke_symm_coercive (hE i t) (hν i) (hd i)).2.1
  symm i t := (Tensor.hooke_symm_coercive (hE i t) (hν i) (hd i)).1
  coercive i t := (Tensor.hooke_symm_coercive (hE i t) (hν i) (hd i)).2.2
  stiffens i := hooke_antitone (hE i) (hmono i) (hν i) (hd i)

omit [Fintype ι] in
/-- At each instant it is the finite element model of Part VII with the moduli of that instant. -/
theorem growingMesh_now {d : ℕ} {φ : ι → ℝ} {E : ι → ℝ → ℝ} {ν : ι → ℝ} {Y : ι → U →ₗ[ℝ] Tensor d}
    (hφ : ∀ i, 0 < φ i) (hE : ∀ i t, 0 < E i t) (hmono : ∀ i, Monotone (E i)) (hν : ∀ i, -1 < ν i)
    (hd : ∀ i, (d - 1 : ℝ) * ν i < 1) (t : ℝ) :
    (growingMesh φ E ν Y hφ hE hmono hν hd).now t =
      mesh φ (fun i => E i t) ν Y hφ (fun i => hE i t) hν hd := rfl

/-- The strain at the time `z` that is not the elastic strain of the stiffness at `t`. The strain
that is seen is `Y i (u z)`, and the mismatch strain `m` is the thermal one, for example. -/
def GrowingSolid.rest (A : GrowingSolid ι U V) (m : ι → ℝ → V) (u : ℝ → U) (σ : ι → ℝ → V)
    (t : ℝ) (i : ι) (z : ℝ) : V := A.Y i (u z) - m i z - A.S i t (σ i z)

/-- **A run** of the structure under the load `Q` and the mismatch strain `m`. At each instant `t`
the strain that is not elastic with the present stiffness has the rate `r i t`, the creep rate. So
new stiffness changes neither the stress nor the strain when it forms. The loads may jump: a jump of
load goes with an elastic jump of strain. -/
structure GrowingSolid.IsRun (A : GrowingSolid ι U V) (Q : ℝ → U →ₗ[ℝ] ℝ) (m : ι → ℝ → V)
    (T : ℝ) (u : ℝ → U) (σ r : ι → ℝ → V) : Prop where
  equil : ∀ t ∈ Icc 0 T, (A.now t).Balances (fun i => σ i t) (Q t)
  cont : ∀ i, ∀ t ∈ Icc 0 T, ContinuousWithinAt (A.rest m u σ t i) (Icc 0 T) t
  rate : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (A.rest m u σ t i) (r i t) (Ioi t) t

variable {A : GrowingSolid ι U V} {P : U →ₗ[ℝ] ℝ}

/-- A run of Part VII is a run here: with a constant stiffness the two notions agree. -/
theorem GrowingSolid.IsRun.of_solid {B : Solid ι U V} {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V}
    {T : ℝ} {u : ℝ → U} {σ c r : ι → ℝ → V} (h : B.IsRun Q m T u σ c r) :
    (ofSolid B).IsRun Q m T u σ r := by
  have h1 : ∀ t i, ∀ z ∈ Icc 0 T, (ofSolid B).rest m u σ t i z = c i z := fun t i z hz => by
    simp only [rest, ofSolid, ← h.compat i z hz]
    abel
  refine ⟨h.equil, fun i t ht => (h.cont i t ht).congr (h1 t i) (h1 t i t ht), fun i t ht => ?_⟩
  refine (h.rate i t ht).congr_of_eventuallyEq ?_ (h1 t i t (Ioo_subset_Icc_self ht))
  filter_upwards [Ioo_mem_nhdsGT ht.2] with z hz using h1 t i z ⟨ht.1.le.trans hz.1.le, hz.2.le⟩

/-- Growth of the stiffness takes energy out of the difference of two runs, or leaves it. -/
theorem GrowingSolid.energy_antitone (A : GrowingSolid ι U V) (x : ι → V) :
    Antitone fun t => (A.now t).energy x := fun t z htz =>
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (A.stiffens i (x i) htz) (A.φ_pos i).le) (by norm_num)

/-- **W2 (growth adds nothing to the difference of two runs).** Two runs of one body whose stiffness
grows differ by the stresses `x`, which balance `k` times the load `P`, the displacements `v` and
the creep rates `d`. The elastic energy of the difference, with the stiffness of the instant, less
the work of the extra load, grows by no more than the difference in creep puts in. The growth of the
stiffness itself can only lower it. -/
theorem GrowingSolid.energy_growth_le {x d : ι → ℝ → V} {v : ℝ → U} {k T : ℝ} {G : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hx : ∀ t ∈ Icc 0 T, (A.now t).Balances (fun i => x i t) (k • P))
    (hc : ∀ i, ∀ t ∈ Icc 0 T, ContinuousWithinAt (A.rest 0 v x t i) (Icc 0 T) t)
    (hd : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (A.rest 0 v x t i) (d i t) (Ioi t) t)
    (hG : ∀ t ∈ Ioo 0 T, ∑ i, A.φ i * ⟪x i t, -d i t⟫_ℝ ≤ G t) (hint : IntegrableOn G (Icc 0 T)) :
    ((A.now T).energy (fun i => x i T) - k * P (v T)) -
      ((A.now 0).energy (fun i => x i 0) - k * P (v 0)) ≤ ∫ t in 0..T, G t := by
  have hv : ∀ t i, ∀ z ∈ Icc 0 T,
      (A.now t).S i (x i z) + A.rest 0 v x t i z = (A.now t).Y i (v z) :=
    fun t i z _ => by simp [rest, now]
  refine sub_le_integral_of_companion
    (f := fun t => (A.now t).energy (fun i => x i t) - k * P (v t))
    (G := fun t z => (A.now t).energy (fun i => x i z) - k * P (v z)) hT (fun _ _ => rfl)
    (fun t ht => (A.now t).continuousWithinAt_energy ht hx (hv t) fun i => hc i t ht)
    (fun t _ z _ htz => sub_le_sub_right (A.energy_antitone _ htz) _)
    (fun t _ z _ hzt => sub_le_sub_right (A.energy_antitone _ hzt) _)
    (fun t ht => (A.now t).hasDerivWithinAt_energy ht hx (hv t)
      (fun i => hc i t (Ioo_subset_Icc_self ht)) fun i => hd i t ht) hint hG

/-- The difference of two runs that have the same mismatch strain. -/
theorem GrowingSolid.IsRun.sub {Q Q' : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T : ℝ} {u u' : ℝ → U}
    {σ r σ' r' : ι → ℝ → V} (h' : A.IsRun Q' m T u' σ' r') (h : A.IsRun Q m T u σ r) :
    A.IsRun (fun t => Q' t - Q t) 0 T (fun t => u' t - u t) (fun i t => σ' i t - σ i t)
      fun i t => r' i t - r i t := by
  have h1 : ∀ t i, A.rest 0 (fun t => u' t - u t) (fun i t => σ' i t - σ i t) t i =
      fun z => A.rest m u' σ' t i z - A.rest m u σ t i z := fun t i => by
    funext z
    simp only [rest, map_sub, Pi.zero_apply]
    abel
  refine ⟨fun t ht w => ?_, fun i t ht => ?_, fun i t ht => ?_⟩
  · have h2 := h.equil t ht w
    have h3 := h'.equil t ht w
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib, h2, h3, LinearMap.sub_apply]
  · rw [h1]
    exact (h'.cont i t ht).sub (h.cont i t ht)
  · rw [h1]
    exact (h'.rate i t ht).sub (h.rate i t ht)

/-- One run bounds the harm in every material, as in `J4`, while the stiffness grows. The energy at
the start is that of the difference of the two starts, with the stiffness at the start. -/
theorem GrowingSolid.oneRun_damage {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ} {u u' : ℝ → U}
    {σ r σ' r' : ι → ℝ → V} {M : ι → ℝ → Set (V × V)} {g : ι → ℝ → V → V → ℝ} {Φ : ι → ℝ → ℝ}
    (hT : 0 ≤ T) (hk : 0 < k) (h : A.IsRun Q m T u σ r)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t) (h' : A.IsRun Q m T u' σ' r')
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun x y => k * g i t x y) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, A.φ i * Φ i t) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, A.φ i * g i t (σ i t) (r i t)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, A.φ i * g i t (σ i t) (r i t) ≤
      ((∫ t in 0..T, ∑ i, A.φ i * Φ i t) + (A.now 0).energy fun i => σ' i 0 - σ i 0) / k := by
  have hdiff := h'.sub h
  have hle := energy_growth_le (P := 0) (k := 0) hT
    (fun t ht => by simpa using hdiff.equil t ht) hdiff.cont hdiff.rate
    (G := fun t => ∑ i, A.φ i * Φ i t - k * ∑ i, A.φ i * g i t (σ i t) (r i t)) (fun t ht => by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hΦ i t ht (σ i t, r i t) (hM i t ht)) (A.φ_pos i).le
      rw [neg_sub]
      simp only [mul_add] at h1
      linarith [mul_left_comm k (A.φ i) (g i t (σ i t) (r i t))]) (hint.sub (hg.const_mul k))
  have hend := (A.now T).energy_nonneg fun i => σ' i T - σ i T
  have h0 : ∀ {f : ℝ → ℝ}, IntegrableOn f (Icc 0 T) → IntervalIntegrable f volume 0 T :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hf
  rw [intervalIntegral.integral_sub (h0 hint) ((h0 hg).const_mul k),
    intervalIntegral.integral_const_mul] at hle
  simp only [zero_mul, sub_zero] at hle
  rw [le_div_iff₀ hk]
  linarith

/-- **W3 (the energy between two histories never grows).** Two runs of one body under the same loads
follow the same creep law, in which more stress never means less creep. They start from any two
states, for example a body that was carburised before it was loaded and one that was carburised
under load. From the time when their properties are the same, the elastic energy of the difference
of their stresses never grows. -/
theorem GrowingSolid.IsRun.energy_le {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T : ℝ} {u u' : ℝ → U}
    {σ r σ' r' : ι → ℝ → V} (hT : 0 ≤ T) (h : A.IsRun Q m T u σ r) (h' : A.IsRun Q m T u' σ' r')
    (hlaw : ∀ i, ∀ t ∈ Ioo 0 T, 0 ≤ ⟪σ' i t - σ i t, r' i t - r i t⟫_ℝ) :
    ((A.now T).energy fun i => σ' i T - σ i T) ≤ (A.now 0).energy fun i => σ' i 0 - σ i 0 := by
  have hdiff := h'.sub h
  have h1 := energy_growth_le (P := 0) (k := 0) (G := fun _ => 0) hT
    (fun t ht => by simpa using hdiff.equil t ht) hdiff.cont hdiff.rate (fun t ht => by
      simp only [inner_neg_right, mul_neg, Finset.sum_neg_distrib, neg_nonpos]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (A.φ_pos i).le (hlaw i t ht)) integrableOn_zero
  simpa using h1

/-- **W6 (one run bounds a displacement while the stiffness grows).** The statement of `J1`. The
trial carries the extra load `k • P` and starts with the same strain at rest as the truth. `u₀` and
`u₁` are the elastic answers to the load `P` with the stiffness at the start and at the end. Their
mean takes the place of the one elastic answer of `J1`. -/
theorem GrowingSolid.oneRun_bounds {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k : ℝ} {u u' : ℝ → U}
    {σ r σ' r' : ι → ℝ → V} {M : ι → ℝ → Set (V × V)} {Φ : ι → ℝ → ℝ} {σ₀ σ₁ : ι → V} {u₀ u₁ : U}
    (hT : 0 ≤ T) (hk : 0 < k) (h₀ : (A.now 0).Balances σ₀ P) (hc₀ : ∀ i, A.S i 0 (σ₀ i) = A.Y i u₀)
    (h₁ : (A.now T).Balances σ₁ P) (hc₁ : ∀ i, A.S i T (σ₁ i) = A.Y i u₁)
    (h : A.IsRun Q m T u σ r) (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (h' : A.IsRun (fun t => Q t + k • P) m T u' σ' r')
    (hstart : ∀ i, A.rest m u' σ' 0 i 0 = A.rest m u σ 0 i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T, GapLE (M i t) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, A.φ i * Φ i t) (Icc 0 T)) :
    P (u T) ≤ P (u' T) - k * ((P u₀ + P u₁) / 2) + (∫ t in 0..T, ∑ i, A.φ i * Φ i t) / k := by
  have hdiff := h'.sub h
  have hbal : ∀ t ∈ Icc 0 T, (A.now t).Balances (fun i => σ' i t - σ i t) (k • P) := fun t ht => by
    simpa using hdiff.equil t ht
  have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hle := energy_growth_le hT hbal hdiff.cont hdiff.rate (fun t ht =>
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by rw [neg_sub]; exact hΦ i t ht (σ i t, r i t) (hM i t ht)) (A.φ_pos i).le) hint
  have hend := (A.now T).energy_ge (hbal T ⟨hT, le_rfl⟩) h₁ hc₁
  have hbegin := (A.now 0).energy_start (e := fun _ => 0) (ρ := fun _ => 0) (v := u' 0 - u 0)
    (hbal 0 h0I) (fun i => by
      have h1 := hstart i
      simp only [rest] at h1
      change A.S i 0 (σ' i 0 - σ i 0) + 0 = A.Y i (u' 0 - u 0)
      rw [map_sub, map_sub, add_zero, ← sub_eq_zero]
      rw [← sub_eq_zero] at h1
      rw [← neg_eq_zero, ← h1]
      abel) ⟨fun v => by simp, 0, fun i => by simp⟩ h₀ hc₀
  have h2 : (A.now 0).energy (fun _ => (0 : V)) = 0 := by simp [Solid.energy]
  rw [h2] at hbegin
  simp only [inner_zero_right, mul_zero, Finset.sum_const_zero, sub_zero, map_sub] at hbegin hle
  have h3 : P (u T) - P (u' T) + k * ((P u₀ + P u₁) / 2) ≤
      (∫ t in 0..T, ∑ i, A.φ i * Φ i t) / k := by
    rw [le_div_iff₀ hk]
    linarith
  linarith

end Part8
